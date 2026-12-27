"""Project checks on Linux, including the static checks distributed by Palomar.

The only reused objects belong to the pinned toolchain and dependencies. A new
output tree is selected before scheduling. The problem module never sees this
tree and its object is never made available to any of the proof modules.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from time import monotonic
from graphlib import TopologicalSorter

sys.path.insert(0, "/opt/palomar/PalomarSubmission")
from scripts.source_requirements import inspect_lean_sources, physical_lines
from scripts.submission_contract import load_formalization_metadata
from scripts import verify_submission as pal

ROOT = Path(__file__).resolve().parents[1]
LAKE = ROOT / ".lake"
RECORD = LAKE / "mirror-verified.json"
KERNEL = Path("/opt/palomar/bin/con-ron")
KERNEL_SHA = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
LICENSE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGET = "Mirror.mirror_lattice"
CONFIG = dict(challenge_module="Challenge", solution_module="Solution",
              theorem_names=[TARGET], permitted_axioms=AXIOMS)
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|sorryAx|native_decide|implemented_by|extern|"
                 r"unsafe|run_cmd|elab|elab_rules|macro|macro_rules|initialize|partial)\b"
                 r"|^\s*(?:public\s+)?(?:constant|opaque)\s", re.M)
IMPORT = re.compile(r"^(?:public )?import (\S+)$", re.M)
DECL = re.compile(r"^(?:@\[(?:simp|fun_prop)\] )?"
                  r"(theorem|def|structure|inductive|abbrev|instance) ([^\s({\[]+)")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def output(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT).strip()


def digest(path):
    h = sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(2**20), b""):
            h.update(chunk)
    return h.hexdigest()


def fingerprint(root, files):
    h = sha256()
    for p in sorted(files):
        h.update(f"{digest(p)}  {p.relative_to(root).as_posix()}\n".encode())
    return h.hexdigest()


def checkout(root):
    files = []
    for folder, dirs, names in os.walk(root):
        dirs[:] = sorted(set(dirs) - {".lake", ".git"})
        for name in [*dirs, *names]:
            p = Path(folder) / name
            require(not p.is_symlink(), f"Unexpected symlink {p}")
        files.extend(Path(folder) / n for n in names)
    return files


def inputs(root):
    # Documentation, run logs and README are counted for the checkout cap but
    # do not enter the build. Keep the digest stable when recording the run.
    return fingerprint(root, [p for p in checkout(root)
                              if p.suffix == ".lean" or p.name in {
                                  "lakefile.toml", "lean-toolchain", "lake-manifest.json",
                                  "comparator.json", "formalization.yaml", "LICENSE"
                              } or p.parent == root / "scripts"])


def code_text(source):
    """The local Lean subset contains no string literals. Preserve newlines."""
    require('"' not in source, "Review scanner before allowing quoted strings")
    depth, start, i, out = 0, 0, 0, []
    while i < len(source):
        if source.startswith("/-", i):
            if not depth:
                out.append(source[start:i])
                start = i
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
            if not depth:
                out.append(" " + "\n" * source.count("\n", start, i))
                start = i
        elif not depth and source.startswith("--", i):
            out.append(source[start:i])
            i = source.find("\n", i)
            if i < 0:
                return "".join(out)
            start = i
        else:
            i += 1
    require(depth == 0, "Unclosed block comment")
    return "".join(out) + source[start:]


def declarations(code):
    ns, sections = [], []
    for line in code.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("section "):
            sections.append(line.split()[1])
        elif line.startswith("end "):
            name = line.split()[1]
            if sections and sections[-1] == name:
                sections.pop()
            else:
                require(ns and ns.pop() == name, f"Unbalanced namespace {line}")
        elif match := DECL.match(line):
            yield ".".join(ns + [match[2]]), match[1]
    require(not ns and not sections, f"Unclosed namespaces or sections {ns} {sections}")


def static_checks(root):
    files = checkout(root)
    total = sum(f.stat().st_size for f in files)
    require(total <= pal.MAX_SOURCE_BYTES, "Checkout too large")
    info, issues = inspect_lean_sources(root)
    require(not issues, "\n".join(map(str, issues)))
    metadata = load_formalization_metadata(root / "formalization.yaml")
    require(metadata["status"]["axioms"] == AXIOMS and metadata["status"]["sorry_count"] == 0
            and metadata["alignment"]["targets"] == [TARGET], "Mismatch in project metadata")
    cfg = pal.load_comparator_config(root / "comparator.json")
    require(cfg == CONFIG, "Unexpected comparator config")
    require(digest(root / "LICENSE") == LICENSE_SHA, "Apache-2.0 license mismatch")
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "Unexpected Lean toolchain")
    pkgs = {pkg["name"]: pkg["revision"] for pkg in pal.manifest_packages(root)}
    require(pkgs["mathlib"] == MATHLIB, "Unexpected Mathlib revision")
    paths = {".".join(p.relative_to(root).with_suffix("").parts): p.relative_to(root)
             for p in sorted(files) if p.suffix == ".lean"}
    require(info["files_checked"] == len(paths), "Source inventory mismatch")
    sources = {m: (root / p).read_text() for m, p in paths.items()}
    c = sources["Challenge"]
    # Keep elaboration of nested numeral proofs identical across modules.
    # This is a byte check in addition to the kernel-level declaration comparison.
    prefix = c.split("/-- Fixed periodic Euclidean crystals", 1)[0].rstrip()
    require(sources["Mirror.Specification"] == prefix + "\n\nend Mirror\n",
            "Statement definitions differ from the independent comparison input")
    nlines = {m: physical_lines(text) for m, text in sources.items()}
    nbytes = len(c.encode())
    require(nlines["Challenge"] <= pal.MAX_CHALLENGE_LINES and nbytes <= pal.MAX_CHALLENGE_BYTES,
            "Challenge exceeds the hard cap")
    hole = ":= by\n  sorry\n\nend Mirror\n"
    require(c.endswith(hole), "Expected exactly one independent problem slot")
    sig = lambda s: s.split("\ntheorem mirror_lattice :", 1)[1].split(" :=", 1)[0]
    require(sig(c) == sig(sources["Solution"]), "Changed target signature")
    deps, inventory, imports = {}, {}, set()
    for m, src in sources.items():
        code = src.removesuffix(hole) if m == "Challenge" else src
        if m == "Axioms":
            code = re.sub("^#print axioms ", "", src, flags=re.M)
        code = code_text(code)
        bad = BAN.search(code)
        require(bad is None, f"Review forbidden token in {m}: {bad}")
        deps[m] = set()
        for i in IMPORT.findall(code):
            if i.startswith("Mathlib."):
                imports.add(i)
            else:
                require(i in paths and m != "Challenge" and i != "Challenge",
                        f"Invalid local import {m} -> {i}")
                deps[m].add(i)
        if m not in ("Axioms", "Challenge"):
            for name, kind in declarations(code):
                require(name not in inventory, f"Duplicate declaration {name}")
                inventory[name] = kind
    for m in imports:
        require(re.fullmatch(r"Mathlib\.[A-Za-z0-9_.]+", m), f"Invalid import {m}")
    tuple(TopologicalSorter(deps).static_order())

    @cache
    def closure(m):
        return {m}.union(*(closure(d) for d in deps[m]))

    rest = set(paths) - closure("Solution")
    require(rest == {"Axioms", "Challenge"}, f"Unexpected modules outside proof {sorted(rest)}")
    anchors = re.findall(r"^#print axioms (\S+)$", sources["Axioms"], re.M)
    require(TARGET in anchors and len(set(anchors)) == len(anchors)
            and set(anchors) <= inventory.keys(), "Invalid axiom inventory")
    print(f"Palomar source + metadata + config OK  files={len(files)} bytes={total}/{pal.MAX_SOURCE_BYTES}")
    print(f"Lean modules={len(paths)} lines={sum(nlines.values())} max_lines={max(nlines.values())}"
          f"/{info['maximum_lines']}  Challenge lines={nlines['Challenge']}/1000 bytes={nbytes}/102400")
    print(f"Proof closure modules={len(closure('Solution'))} named_declarations={len(inventory)} "
          "public_theorems="
          f"{sum(k == 'theorem' for k in inventory.values())} sorry=0 native_decide=0"
          "  independent Challenge problem slots=1")
    print("build inputs sha256", inputs(root))
    return paths, deps, sorted(inventory), anchors, pkgs, sorted(imports)


def environment(pkgs):
    version = output("lean", "--version")
    require(REVISION in version and "version 4.36.0," in version, version)
    prefix = Path(output("lean", "--print-prefix")).resolve()
    packages = LAKE / "packages"
    for name, rev in sorted(pkgs.items()):
        actual = output("git", "--no-optional-locks", "-C", packages / name, "rev-parse", "HEAD")
        require(actual == rev, f"Revision drift in {name}")
        dirty = output("git", "--no-optional-locks", "-C", packages / name,
                       "status", "--short", "--untracked-files=normal")
        require(not dirty, f"Local source changes in {name}")
    expected = {(packages / name / ".lake/build/lib/lean").resolve() for name in pkgs}
    expected.add(prefix / "lib/lean")
    trusted = []
    for entry in output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep):
        p = Path(entry).resolve()
        if p == (LAKE / "build/lib/lean").resolve():
            continue
        require(p in expected and not any((p / f).exists() for f in
                ["Mirror", "Plaquette", "Challenge.olean", "Solution.olean", "Axioms.olean"]),
                f"Untrusted search path {p}")
        trusted.append(str(p))
    require(set(map(Path, trusted)) == expected, "Missing package directories")
    require(digest(KERNEL) == KERNEL_SHA, "con-ron binary mismatch")
    require(os.access(os.environ["COMPARATOR_BWRAP"], os.X_OK), "Missing bwrap")
    return prefix, trusted, version


def check_imports():
    """Use the Palomar preinstalled on this VM, without any network lookup."""
    palomar = Path("/opt/palomar/PalomarSubmission")
    pins = json.loads((palomar / "checker-revisions.json").read_text())
    key = (ROOT / "lean-toolchain").read_text().strip()
    pin = pins["checkers"][key]
    require(digest(KERNEL) == pin["binary_sha256"]["con-ron"], "Checker release pin")
    print("con-ron release", pin["release_tag"], "sha256", digest(KERNEL))
    print("Palomar preflight files sha256", fingerprint(palomar, [
        palomar / f for f in ("scripts/source_requirements.py", "scripts/submission_contract.py",
            "scripts/verify_submission.py", "checker-revisions.json",
            "allowed-challenge-repositories.json")]))
    mathlib = LAKE / "packages/mathlib"
    require(output("git", "--no-optional-locks", "-C", mathlib, "rev-parse",
                   "refs/tags/v4.36.0^{commit}") == MATHLIB, "Local Mathlib release tag")
    expected = pal.manifest_packages(mathlib)
    submitted = {p["name"]: p for p in pal.manifest_packages(ROOT)}
    require(submitted["mathlib"]["revision"] == MATHLIB, "Mathlib manifest")
    roots, _ = pal.allowed_roots()
    root = next(r for r in roots if r["repository"] == submitted["mathlib"]["repository"])
    require(root["include_pinned_manifest_closure"] and root["include_semver_release_tags"],
            "Review Palomar allowlist")
    for entry in expected:
        for attr in ["revision", "repository"]:
            require(submitted[entry["name"]][attr] == entry[attr], "Nested manifest mismatch")
    allowed = {"mathlib", *(p["name"] for p in expected)}
    require(allowed == submitted.keys(), "Additional dependency")
    for name in sorted(allowed):
        print("dependency", name, submitted[name]["revision"])
    deps = [Path(p).resolve() for p in
            output("lake", "env", "lean", "--src-deps", "Challenge.lean").splitlines() if p.strip()]
    require(deps and all(p.suffix == ".lean" and p.is_file() for p in deps), "Bad source paths")
    audit = pal.audit_challenge_sources(
        ROOT, checkout=ROOT, dependency_sources=deps, lean_prefix=Path(output("lean", "--print-prefix")),
        allowlist={p: (root["repository"], root["trust_level"]) for p in allowed},
        writable_directories=[LAKE / "build"])
    print(json.dumps(audit, sort_keys=True))
    require(not audit["untrusted_sources"] and audit["trust_level"] == "high", "Untrusted source")
    print("PASS  challenge imports against the local release tag and pinned manifest closure")


def verify_axioms(report, names):
    checked = {}
    for line in report.splitlines():
        if m := re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", line):
            name, used = m[1], set(m[2].split(", "))
        elif m := re.fullmatch(r"'(.+)' does not depend on any axioms", line):
            name, used = m[1], set()
        else:
            raise SystemExit(f"Unexpected #print axioms output {line!r}")
        require(used <= set(AXIOMS), f"Unexpected axiom in {name}: {used}")
        require(name not in checked, f"Duplicate output {name}")
        checked[name] = used
    require(set(checked) == set(names), f"Axiom report mismatch {set(checked) ^ set(names)}")
    if TARGET in checked:
        require(checked[TARGET] == set(AXIOMS), "Axiom annotation has changed")


def schedule(deps, jobs, run):
    """Topological list scheduling. Prefer the longest remaining chain."""
    children = {name: set() for name in deps}
    for name, parents in deps.items():
        for p in parents:
            children[p].add(name)

    @cache
    def tail(name):
        return 1 + max((tail(i) for i in children[name]), default=0)

    plan = TopologicalSorter(deps)
    plan.prepare()
    waiting, active, count = [], {}, 0
    start = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while plan.is_active():
            waiting.extend(plan.get_ready())
            waiting.sort(key=lambda i: (-tail(i), i))
            while waiting and len(active) < jobs:
                name = waiting.pop(0)
                active[pool.submit(run, name)] = name
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in sorted(finished, key=lambda f: active[f]):
                task.result()
                name = active.pop(task)
                plan.done(name)
                count += 1
                if count % 10 == 0 or count == len(deps):
                    print(f"compiled {count}/{len(deps)}  elapsed_s={monotonic()-start:.1f}")


def artifacts(work):
    return fingerprint(work, [p for folder in ("lib", "statement")
                              for p in (work / folder).rglob("*") if p.is_file()])


def build(jobs):
    paths, deps, inventory, anchors, pkgs, imports = static_checks(ROOT)
    before = inputs(ROOT)
    prefix, trusted, version = environment(pkgs)
    print(version)
    check_imports()
    print(f"mathlib {MATHLIB}  pinned packages={len(pkgs)} imports={len(imports)}")
    print(f"workers={jobs} " + " ".join(f"{k}={os.environ[k]}" for k in
          ["LEAN_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "PYTHONHASHSEED"]))
    # Only a stopped, still incomplete pass can be continued. A correction
    # may affect an unbuilt file. All built source bytes must be identical.
    resume = os.environ.get("VERIFY_CONTINUE", "")
    if resume:
        require(re.fullmatch("verify-[a-z0-9_]+", resume), "Bad run identifier")
        work = LAKE / resume
        require(work.resolve().parent == LAKE and not (work / "complete").exists(),
                "Expected an incomplete verification directory")
    else:
        work = Path(tempfile.mkdtemp(prefix="verify-", dir=LAKE))
    lib, statement, logs = work / "lib", work / "statement", work / "logs"
    alias_file = work / "challenge-module"
    if not resume:
        alias_file.write_text(pal.protected_challenge_module(CONFIG) + "\n")
    alias = alias_file.read_text().strip()
    require(re.fullmatch(r"PalomarCanonical[0-9a-f]{24}\.Challenge", alias), "Bad canonical alias")
    print("Isolated challenge module", alias)
    canonical = Path(*alias.split(".")).with_suffix(".lean")
    snapshots = {str(p): digest(p) for p in paths.values()}
    done = set()
    if resume:
        prev = json.loads((work / "sources.json").read_text())
        require(prev.keys() == snapshots.keys(), "The module list changed")
        for name, p in paths.items():
            out = (statement / canonical if name == "Challenge" else lib / p).with_suffix(".olean")
            if out.is_file():
                require(prev[str(p)] == snapshots[str(p)], f"Already compiled {name} changed")
                require((logs / f"{name}.log").is_file(), f"No diagnostics recorded for {name}")
                done.add(name)
        require(all(deps[name] <= done for name in done), "Incomplete build dependency closure")
        require(digest(statement / canonical) == snapshots["Challenge.lean"],
                "The isolated problem file changed")
        print("Continuing incomplete pass", work.name, "completed modules", len(done))
    else:
        print("Fresh output directory", work.name)
        (lib / "Mirror").mkdir(parents=True)
        (lib / "Plaquette").mkdir(parents=True)
        statement.mkdir()
        logs.mkdir()
        (statement / canonical).parent.mkdir()
        shutil.copyfile(ROOT / "Challenge.lean", statement / canonical)
    (work / "sources.json").write_text(json.dumps(snapshots, sort_keys=True) + "\n")
    proof_path = os.pathsep.join([str(lib), *trusted])
    statement_path = os.pathsep.join(trusted)
    other = sorted(set(inventory) - set(anchors))
    (work / "Audit.lean").write_text("module\nimport Solution\n\n" +
                                    "".join(f"#print axioms {n}\n" for n in other))
    # Audit is generated under .lake and only reads Solution's public API.
    deps["Audit"] = {"Solution"}

    def run(name):
        cmd = [prefix / "bin/lean", "-j1", "-DautoImplicit=false", "-Dformat.width=1000"]
        where, path = ROOT, proof_path
        if name == "Challenge":
            where, path = statement, statement_path
            cmd += ["-o", canonical.with_suffix(".olean"), canonical]
        elif name == "Audit":
            where = work
            cmd += ["Audit.lean"]
        else:
            cmd += ["-o", lib / paths[name].with_suffix(".olean"), paths[name]]
        logfile = logs / f"{name}.log"
        if name in done:
            report = logfile.read_text()
        else:
            result = subprocess.run(cmd, cwd=where, env=dict(os.environ, LEAN_PATH=path),
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            report = result.stdout
            logfile.write_text(report)
            require(result.returncode == 0, f"Failed {logfile}\n{report[-4800:]}")
        if name == "Challenge":
            require("declaration uses " in report and "sorry" in report and
                    report.count("warning:") == 1, f"Review Challenge diagnostics {report}")
        elif name in {"Axioms", "Audit"}:
            verify_axioms(report, anchors if name == "Axioms" else other)
        else:
            require(not report.strip(), f"Review {name} diagnostics\n{report[:1600]}")

    schedule(deps, jobs, run)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"build max_process_rss_KiB={peak}  workers_times_max_KiB={jobs*peak}")
    print((logs / "Axioms.log").read_text().strip())
    print(f"PASS  #print axioms checked on {len(inventory)} named declarations")
    require(before == inputs(ROOT), "Sources changed during build")
    record = dict(inputs=before, work=work.name, alias=alias, prefix=str(prefix), trusted=trusted,
                  artifacts=artifacts(work))
    print("isolated artifacts sha256", record["artifacts"])
    tmp = work / "record.json"
    tmp.write_text(json.dumps(record, indent=2) + "\n")
    (work / 'complete').touch(exist_ok=False)
    os.replace(tmp, RECORD)


def verified():
    record = json.loads(RECORD.read_text())
    work = LAKE / record["work"]
    require(work.resolve().parent == LAKE and work.name.startswith("verify-"),
            "Unexpected build directory")
    require((work / "complete").is_file(), "Missing completion marker")
    require(inputs(ROOT) == record["inputs"], "Verification inputs changed since the build")
    require(artifacts(work) == record["artifacts"], "Verification artifacts changed since the build")
    return record, work


def prepare(directory):
    record, work = verified()
    prefix = Path(output("lean", "--print-prefix")).resolve()
    require(str(prefix) == record["prefix"] and REVISION in output("lean", "--version"),
            "Toolchain changed since the build")
    require(digest(KERNEL) == KERNEL_SHA, "Wrong con-ron binary")
    cfg = pal.load_comparator_config(ROOT / "comparator.json")
    require(cfg == CONFIG, "Unexpected comparator config")
    targets = pal.comparator_export_targets(cfg, pal.primitive_targets(prefix))
    require(directory.resolve().parent == LAKE and directory.name.startswith("compare."),
            "Expected a fresh temporary comparison directory")
    kernels = {"con-ron": [str(KERNEL), "--jobs=2", "--verified"]}
    cfg.update(challenge_module=record["alias"], definition_names=[], external_kernels=kernels)
    config = directory / "config.json"
    config.write_text(json.dumps(cfg, indent=2) + "\n")
    pal.validate_protected_comparator_config(config, kernels=kernels)
    (directory / "targets").write_text(" ".join(targets) + "\n")
    for module, lib in [("Challenge", "statement"), ("Solution", "lib")]:
        path = os.pathsep.join([str(work / lib), *record["trusted"]])
        (directory / f"{module}.module").write_text(cfg[module.lower()+"_module"] + "\n")
        (directory / f"{module}.path").write_text(path + "\n")
    print(f"Build hashes match  export targets={len(targets)}  con-ron sha256={KERNEL_SHA}")


def accepted(directory):
    record, work = verified()
    require(directory.resolve().parent == LAKE and directory.name.startswith("compare."),
            "Unexpected comparison directory")
    require((directory / "Challenge.module").read_text().strip() == record["alias"],
            "Unexpected comparison target")
    log = directory / "comparator.log"
    checks = [s for s in log.read_text().splitlines() if s.endswith(" kernel accepts the solution")]
    require(sorted(checks) == ["Lean default kernel accepts the solution",
                               "con-ron kernel accepts the solution"], "Missing kernel checks")
    report = dict(directory=directory.name, log=digest(log), exports=digest(directory / "hashes"),
                  inputs=record["inputs"], artifacts=record["artifacts"])
    (work / "accepted.json").write_text(json.dumps(report, indent=2) + "\n")
    print("PASS  unchanged exports and verification inputs, both kernels accepted")


def release(path):
    # Source-only check on an extracted Git tree, after adding the run report.
    require(path.is_dir() and not (path / ".lake").exists(), "Expected a clean archive")
    static_checks(path)
    record, work = verified()
    require(inputs(path) == record["inputs"], "Release differs from verified inputs")
    checked = json.loads((work / "accepted.json").read_text())
    for field in ("inputs", "artifacts"):
        require(checked[field] == record[field], f"Comparison {field} mismatch")
    comparison = LAKE / checked["directory"]
    require(digest(comparison / "hashes") == checked["exports"], "Export hashes changed")
    require(digest(path / "docs/verification/compare.log") == checked["log"], "Comparator log mismatch")
    report = b"".join((work / "logs" / f"{name}.log").read_bytes()
                      for name in ("Axioms", "Audit"))
    require((path / "docs/verification/axioms.log").read_bytes() == report, "Axiom report mismatch")
    log = (path / "docs/verification/verify.log").read_text()
    for line in (comparison / "hashes").read_text().splitlines():
        require(line in log, "Missing export checksum")
    require(record["inputs"] in log and record["artifacts"] in log
            and "PASS  source checks, fresh build, axiom audit and both kernel checks" in log,
            "Verification log mismatch")
    print("PASS  recorded comparison, complete axiom report and release log")
    print("PASS  clean archive matches the verified build inputs")
    print("checkout content sha256", fingerprint(path, checkout(path)))


if __name__ == "__main__":
    require(sys.platform == "linux" and Path.cwd() == ROOT, "Run on Linux in the project root")
    match sys.argv[1:]:
        case ["inspect"]:
            _, _, _, _, packages, _ = static_checks(ROOT)
            environment(packages)
            check_imports()
        case ["build", jobs] if jobs in {"1", "2", "3", "4"}:
            build(int(jobs))
        case ["prepare", directory]:
            prepare(Path(directory))
        case ["accepted", directory]:
            accepted(Path(directory))
        case ["release", directory]:
            release(Path(directory).resolve())
        case _:
            raise SystemExit("Use scripts/verify.sh, scripts/compare.sh or verify.py inspect / release DIRECTORY")
