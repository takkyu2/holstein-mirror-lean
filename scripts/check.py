#!/usr/bin/env python3
"""Cross-platform offline static contract and manifest verifier (no Lean execution)."""

from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

AX = ["propext", "Classical.choice", "Quot.sound"]
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LICENSE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
TARGET = "Mirror.mirror_lattice"
BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|sorryAx|native_decide|implemented_by|extern|"
    r"unsafe|run_cmd|elab|elab_rules|macro|macro_rules|initialize|partial)\b"
    r"|^\s*(?:public\s+)?(?:constant|opaque)\s",
    re.M,
)
IMPORT = re.compile(r"^(?:public )?import (\S+)$", re.M)

SUPPORT = tuple(
    map(
        Path,
        (
            ".github/workflows/palomar-preflight.yml",
            "CITATION.cff",
            "LICENSE",
            "comparator.json",
            "formalization.yaml",
            "lake-manifest.json",
            "lakefile.toml",
            "lean-toolchain",
            "scripts/check.py",
            "scripts/compare.sh",
            "scripts/dev.py",
            "scripts/env.sh",
            "scripts/measure.py",
            "scripts/verify.py",
            "scripts/verify.sh",
        ),
    )
)


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def code_text(source):
    require('"' not in source, "Unexpected quoted string in Lean source")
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


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name in (".git", ".DS_Store"):
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def check_metadata(cfg):
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [person]
        and project["responsible_maintainers"] == [person]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata",
    )
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(
        len(methods) == 1
        and methods[0].get("method") == "agent"
        and methods[0].get("framework") == "OpenAI Codex",
        "Unexpected automation metadata",
    )
    primary, *references = meta["sources"]
    require(
        primary["type"] == "original-proof" and primary.get("authors") == [person],
        "Unexpected primary source metadata",
    )
    require(
        references
        and all(
            ref["relationship"] == "background"
            and ref["type"] == "paper"
            and ref["authors"]
            and all(isinstance(a, dict) and a.get("name") for a in ref["authors"])
            for ref in references
        ),
        "Invalid background references",
    )
    related = meta.get("related_formalizations", [])
    require(
        related
        and all(
            isinstance(r, dict)
            and isinstance(r.get("id"), str)
            and r["id"].startswith("https://")
            and isinstance(r.get("relationship"), str)
            and r["relationship"].strip()
            for r in related
        ),
        "Invalid related_formalizations metadata",
    )
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(
        status["sorry_count"] == 0
        and status["sorry_in_definitions"] == 0
        and status["axioms"] == AX,
        "Proof status metadata mismatch",
    )
    results = status["main_results"]
    require(len(results) == 1, "Expected 1 main result")
    res = results[0]
    require(
        res["declaration"] == TARGET
        and res["file"] == "Solution.lean"
        and res["comparator_config"] == "comparator.json"
        and res["sorry_count"] == 0
        and res["axioms"] == AX
        and res["literature_dependencies"] == [],
        "Main result metadata mismatch",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'repository-code: "https://github.com/takkyu2/holstein-mirror-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{person["orcid"]}' in cff,
        "Citation metadata mismatch",
    )


def check_sources():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    require(
        hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() == LICENSE_SHA,
        "Apache-2.0 LICENSE SHA-256 mismatch",
    )
    cfg = load_json("comparator.json")
    require(
        cfg
        == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=[TARGET],
            permitted_axioms=AX,
        ),
        "Unexpected comparator.json",
    )
    require("external_kernels" not in cfg, "comparator.json must omit external_kernels")
    deps_manifest = load_json("lake-manifest.json")["packages"]
    require(
        [(p["inputRev"], p["rev"]) for p in deps_manifest if p["name"] == "mathlib"]
        == [("v4.36.0", MATHLIB_REV)],
        "Unexpected Mathlib manifest revision",
    )
    check_metadata(cfg)

    all_files = sorted(release_files())
    total_bytes = sum(p.stat().st_size for p in all_files)
    require(total_bytes <= 500 * 2**20, "Checkout exceeds 500 MiB")
    caps = {
        "comparator.json": 2**20,
        "lakefile.toml": 2**20,
        "LICENSE": 2**20,
        "formalization.yaml": 256 * 1024,
    }
    for p in all_files:
        if p.name in caps:
            require(p.stat().st_size <= caps[p.name], f"Oversized file {p}")

    lean_paths = {
        ".".join(p.with_suffix("").parts): p for p in all_files if p.suffix == ".lean"
    }
    sources = {m: read(p) for m, p in lean_paths.items()}
    chal = sources["Challenge"]
    require(
        len(chal.splitlines()) <= 1000 and len(chal.encode("utf-8")) <= 102400,
        "Challenge.lean exceeds hard cap",
    )
    prefix = chal.split("/-- Fixed periodic Euclidean crystals", 1)[0].rstrip()
    require(
        sources["Mirror.Specification"] == prefix + "\n\nend Mirror\n",
        "Mirror.Specification differs from Challenge definition prefix",
    )
    hole = ":= by\n  sorry\n\nend Mirror\n"
    require(chal.endswith(hole), "Expected single sorry slot in Challenge.lean")
    sig = lambda s: s.split("\ntheorem mirror_lattice :", 1)[1].split(" :=", 1)[0]
    require(sig(chal) == sig(sources["Solution"]), "Target theorem signature mismatch")

    deps = {}
    for m, src in sources.items():
        require(src.startswith("module\n") and len(src.splitlines()) <= 10000, f"Header/line cap: {m}")
        raw = src.removesuffix(hole) if m == "Challenge" else src
        if m == "Axioms":
            raw = re.sub(r"^#print axioms ", "", raw, flags=re.M)
        stripped = code_text(raw)
        bad = BAN.search(stripped)
        require(bad is None, f"Prohibited token in {m}: {bad}")
        deps[m] = set()
        for imp in IMPORT.findall(stripped):
            if imp.startswith("Mathlib."):
                continue
            require(
                imp in lean_paths and m != "Challenge" and imp != "Challenge",
                f"Invalid local import {m} -> {imp}",
            )
            deps[m].add(imp)
    tuple(TopologicalSorter(deps).static_order())

    visited = set()
    stack = ["Solution"]
    while stack:
        node = stack.pop()
        if node not in visited:
            visited.add(node)
            stack.extend(deps[node])
    outside = set(lean_paths) - visited
    require(outside == {"Axioms", "Challenge"}, f"Unexpected unreachable modules: {sorted(outside)}")
    return all_files, sorted(lean_paths.values())


def manifest_rows(paths):
    return "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
        for p in sorted(paths, key=lambda p: p.as_posix())
    )


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def main():
    all_files, lean_files = check_sources()
    require(set(SUPPORT) <= set(all_files), "Missing support inputs")
    extra = set(all_files) - set(lean_files) - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(
        all(p.parts[0] in ("docs", "checks") for p in extra),
        f"Unexpected files outside docs/checks: {sorted(extra)}",
    )
    rows = manifest_rows([*lean_files, *SUPPORT])
    manifest_path = Path("docs/verification/sources.sha256")
    if sys.argv[1:] == ["--write-manifest"]:
        manifest_path.write_text(rows, encoding="utf-8")
        print(f"Wrote {manifest_path} ({len(rows.splitlines())} entries).")
    elif sys.argv[1:] in (["--manifest"], ["--audit"], []):
        require(
            manifest_path.is_file() and rows.encode("utf-8") == manifest_path.read_bytes(),
            "Verification inputs differ from docs/verification/sources.sha256",
        )
    else:
        raise SystemExit("usage: scripts/check.py [--manifest | --audit | --write-manifest]")

    code_rows = "".join(
        f"{hashlib.sha256(code_text(read(p)).encode('utf-8')).hexdigest()}  {p.as_posix()}\n"
        for p in sorted(lean_files, key=lambda p: p.as_posix())
    )
    print(f"Project: {len(all_files)} files, {sum(p.stat().st_size for p in all_files)} bytes")
    print(f"Lean files: {len(lean_files)} ({sum(len(read(p).splitlines()) for p in lean_files)} lines)")
    print(f"Verification inputs: {len(rows.splitlines())}")
    print(f"code-only-lean-sha256  {digest(code_rows)}")
    print(f"lean-sha256            {digest(manifest_rows(lean_files))}")
    print(f"inputs-sha256          {digest(rows)}")
    print("Static contract and manifest checks passed.")


if __name__ == "__main__":
    main()
