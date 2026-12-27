# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Proof guide](Proof.md) ·
[Module map](Modules.md) · [Verify log](verification/verify.log) ·
[Compare log](verification/compare.log) ·
[Axiom inventory](verification/axioms.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
27 December 2026 UTC (`07:11:36` to `07:17:57` UTC) together with the
post-packaging integrity checks on this standalone repository.

## Summary of the Linux timed verification run

One fresh single-pass verification ([`scripts/verify.sh`](../scripts/verify.sh),
`VERIFY_JOBS=4`, one thread per Lean worker) compiled the isolated
[`Challenge.lean`](../Challenge.lean) module, all 569 proof-closure modules
(`Solution.lean`, 432 `Mirror/` modules, 136 `Plaquette/` modules),
[`Axioms.lean`](../Axioms.lean), and the generated full-inventory `Audit.lean`
into a clean output directory with zero warnings, audited all **4,774** named
declarations, and then immediately ran [`scripts/compare.sh`](../scripts/compare.sh)
on the resulting exports inside `bubblewrap` using both
`con-ron --jobs=2 --verified` and Lean's default kernel.

| Phase | Exit code | Wall time | Max single-process RSS | Sampled peak summed RSS |
| --- | ---: | ---: | ---: | ---: |
| Build and 4,774-declaration axiom audit | 0 | 228.84 s | 1,908,032 KiB (1.82 GiB) | 7,278,092 KiB (6.94 GiB) |
| Export and dual-kernel comparison | 0 | 151.88 s | 3,926,936 KiB (3.75 GiB) | 3,933,756 KiB (3.75 GiB) |
| **Entire pass** | **0** | **380.75 s** | **3,926,936 KiB (3.75 GiB)** | **7,278,092 KiB (6.94 GiB)** |

Overall CPU time measured by GNU `time` was `706.70 s` user and `128.77 s`
system. [`scripts/measure.py`](../scripts/measure.py) sampled the process tree
at 1-second intervals (`229` build samples, `152` export/comparison samples);
summed RSS can count shared pages across up to four concurrent Lean workers.

| Export / comparison step | Wall time | Max process RSS | Export size |
| --- | ---: | ---: | ---: |
| Isolated `Challenge` export | 6.75 s | 3,418,040 KiB | 185,274,092 bytes |
| `Solution` export | 19.44 s | 3,926,936 KiB | 542,059,017 bytes |
| Lake Comparator (`con-ron --jobs=2 --verified` + Lean default) | 123.99 s | 1,067,208 KiB | — |

In [`docs/verification/compare.log`](verification/compare.log),
`con-ron --jobs=2 --verified` accepted **62,532** exported declarations
(including reachable Mathlib and Lean core declarations), followed by Lean's
default kernel accepting the identical `Solution` export, terminating with
`Your solution is okay!`. Both export SHA-256 digests were rechecked after
comparison.

## Axiom inventory and isolation audit

[`scripts/verify.py`](../scripts/verify.py) enforces strict isolation between
[`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean):

* [`Challenge.lean`](../Challenge.lean) (556 physical lines, 27,419 bytes, 11
  direct `Mathlib.*` imports) is compiled under a fresh Palomar canonical
  module name using only the trusted Mathlib/Lean search path; its single
  intentional `sorry` slot on `Mirror.mirror_lattice` never enters the proof
  dependency closure.
* [`Mirror/Specification.lean`](../Mirror/Specification.lean) matches the
  complete definition prefix of `Challenge.lean` byte for byte, and the target
  theorem signature in `Solution.lean` matches `Challenge.lean` verbatim before
  kernel-level comparison.
* All 571 `.lean` files (`48,005` physical lines, longest 556 lines) start with
  `module`, contain zero `native_decide` or forbidden metaprogramming/unsafe
  tokens, and all 569 modules in the `Solution` import closure compile with
  zero `sorry` placeholders and zero diagnostics.
* The raw concatenated `#print axioms` transcript in
  [`docs/verification/axioms.log`](verification/axioms.log) covers all **4,774**
  named declarations in the proof closure (29 checkpoints in
  [`Axioms.lean`](../Axioms.lean) plus 4,745 additional named declarations,
  including 3,493 public theorem statements):

| Axiom dependency set | Named declarations |
| --- | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 4,595 |
| `propext`, `Quot.sound` | 82 |
| `propext` | 19 |
| `Quot.sound` | 8 |
| none | 70 |
| **Total** | **4,774** |

`Mirror.mirror_lattice` depends exclusively on
`[propext, Classical.choice, Quot.sound]`.

## Standalone packaging updates after the timed run

The Linux timed run above was recorded on the pre-packaging source tree
(`build inputs sha256`: `d5f1e3275e8da671aa4c1f40ed1d36c8258699c5e023bbe6cfec558d2b517685`,
pre-packaging `lean-sha256`: `307a0cabedc3f1f793fcc1b8c0263b3e343101e873b9028cbc21d08b3fbf0fdf`).
Standalone packaging for public release and Palomar readiness made only
strictly non-mathematical updates:

1. **Seventeen comment-only cleanups across `Mirror/` and `Plaquette/`:**
   cleaned module-header and single-line comments in seven `Mirror/` files
   (`Boltzmann`, `Glide`, `H33`, `Model`, `Moment`, `Oscillator`, `Windows`)
   and ten `Plaquette/` files (`ComplexBounds`, `FluxSign`, `Gauge`, `HeatGap`,
   `Pressure`, `ProductLimit`, `Shift`, `SymmetricPart`, `TraceBoard`,
   `TwoBody`) to remove internal note identifiers and monorepo paths while
   preserving exact line counts. `Challenge.lean`, `Mirror/Specification.lean`,
   `Solution.lean`, and `Axioms.lean` are 100% byte-for-byte unchanged.
   Comment-stripped comparison confirms that **100% of executable Lean code,
   definitions, theorem statements, and proof terms across all 571 `.lean`
   files are byte-for-byte identical** to the VM-verified build (invariant
   code-only SHA-256
   `cb7b760cda771c2dca56a8383d0a4e48e7326c6125832d25e40831691ba70147`, total
   `48,005` lines).
2. **Removed internal paper build artifacts:** omitted draft manuscript build
   outputs (`docs/paper.md`, `output/pdf/`, `docs/figures/`, `docs/figures.py`,
   `docs/layout.tex`, `docs/typeset.py`) so the standalone repository stays
   compact and focused strictly on the Lean formalization, verification logs,
   and finite diagnostics.
3. **English documentation, Palomar v0.4 metadata, and offline checker:**
   upgraded [`formalization.yaml`](../formalization.yaml) to v0.4 person-object
   maintainer records and published background provenance, added
   [`CITATION.cff`](../CITATION.cff),
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   and cross-platform [`scripts/check.py`](../scripts/check.py), moved raw logs
   into `docs/verification/` (updating the three log paths in
   [`scripts/verify.py`](../scripts/verify.py) `release()`), and replaced the
   Japanese notes with the English documentation suite (`README.md`,
   `docs/Proof.md`, `docs/Modules.md`, `docs/Verification.md`).

## Pinned environment and cryptographic fingerprints

| Item | Verified value |
| --- | --- |
| Linux verification host | x86-64 Linux, Ubuntu 24.04, Python `3.12.3` |
| Lean toolchain | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages, 62 direct imports) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| Code-only Lean SHA-256 (571 files, invariant before/after packaging) | `cb7b760cda771c2dca56a8383d0a4e48e7326c6125832d25e40831691ba70147` |
| Standalone `lean-sha256` (571 Lean files) | `9587d968217a6eb6b3393921b3e17a50788538f175ede309702fea5e7f1a9dba` |
| Pre-packaging `lean-sha256` (Linux VM timed run) | `307a0cabedc3f1f793fcc1b8c0263b3e343101e873b9028cbc21d08b3fbf0fdf` |
| Pre-packaging `build inputs sha256` (Linux VM timed run) | `d5f1e3275e8da671aa4c1f40ed1d36c8258699c5e023bbe6cfec558d2b517685` |
| Pre-packaging isolated artifacts SHA-256 | `eae5056c6666e679d8c5b1fbcbf068b5843fb23d7deb04e171bb7fb4372befe8` |
| `Challenge.ndjson` export SHA-256 (timed run) | `72a0af31ef5081272c1492c4f6ee25baed5cdde295424c234c541d3854006e79` |
| `Solution.ndjson` export SHA-256 (timed run) | `9a8ff3e7a8b71a7a4fad0477668bc4d3fbc345cf12d538589d39c48f9ecb58ff` |
| Standalone `inputs-sha256` (586 verification inputs in [`sources.sha256`](verification/sources.sha256)) | `54aa5e4a7cb9b1baf9d83604c04cb7018f4bcba3c085632193bc5b2a954bf98b` |

## Independent finite diagnostics

Five deterministic Python scripts in [`checks/`](../checks/README.md) run
completely outside Lean with no random seeds and verify exact lattice sign and
reflection tables (`cuts.py`), $\pi$-flux plaquettes and exact rational channel
pivots (`lattice.py`), 175-digit isolated-bond virtual splittings at
$t = 10^{-50}$ (`bond.py`), Peierls derivatives, Ward identities, and spin
sectors on a signed triangle (`spectrum.py`), and periodic discrete Poisson
solutions plus integer gradient overlaps up to $R = 1024$ (`rod.py`).

## Reproducing the verification

Offline manifest and static contract checking (no Lean installation required):

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full clean build, 4,774-declaration axiom audit, and dual-kernel comparison on
a Linux x86-64 host with Lean 4.36.0 (`elan`), `bubblewrap`, and Palomar's
`con-ron` (`/opt/palomar/bin/con-ron` and `/opt/palomar/PalomarSubmission`):

```bash
set -euo pipefail
source scripts/env.sh
mapfile -t imports < <(awk '
  $1=="import" && $2~/^Mathlib\./ {print $2}
  $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}
' Challenge.lean Mirror/*.lean Plaquette/*.lean | sort -u)
lake exe cache get "${imports[@]}"
unset VERIFY_CONTINUE
VERIFY_JOBS=4 /usr/bin/time \
  -f 'total elapsed_s=%e user_s=%U system_s=%S max_process_rss_KiB=%M exit=%x' \
  scripts/verify.sh
```

These checks constitute a local self-assessment rather than independent peer
review or hosted Palomar Registry certification.
