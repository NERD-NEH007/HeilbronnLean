# Changelog

## 1.2.0
Seven folders added; the files of version 1.1.0 are unchanged except README.md, `lakefile.toml`, `ci/check_build.sh`,
`ci/audit_check.py`, the build workflow, CITATION.cff and SHA256SUMS. New files: CHANGELOG.md, `ci/warnings_of.sh`
and `ci/warning_baseline.tsv`. The build check now compares all build warnings with an exact pinned baseline (the
`sorry` warnings of the pinned statements and five linter warnings of the new folders). The build workflow builds and
audits the new folders.
- `F11/`: 2/47 ≤ F_11 (Cantrell's eleven points; lower bound only), on the definitions of `F9/Statement.lean`.
- `Disk7/`, `Disk8/`, `Disk10/`: in the closed unit disk, the regular heptagon has least triangle area
  2 sin(2π/7) sin²(π/7), the regular heptagon plus its center (1/2) sin(π/7), and the regular nonagon plus its center
  2 sin²(π/9) sin(2π/9). Attainment only.
- `FiveTri/`: any five points in a closed triangle of area 1 span a triangle of area at most (5 − √5)/10 (not sharp).
- `Pentagon8/`: eight points in the √13 pentagon K with least triangle area (2√13 − 7)/3 times the area of K.
  Attainment only.
- `Tetra67/`: six and seven points in a tetrahedron T with least tetrahedron volume (14/135) vol(T) and
  (7/108) vol(T). Attainment only.
- Seven new pinned statement files, one per folder (nine in total, with `StressBound/Statement.lean` and
  `F9/Statement.lean`).

## 1.1.0
No statement or proof changes. The stress-bound folder and namespace are renamed `StressBound`; the top README defines
F_9 and α, and `StressBound/README.md` gives the notation of Section 2 of the paper; CITATION.cff added; the build
workflow installs the toolchain with a pinned, hash-checked installer.

## 1.0.0
First version: Theorems 2.1 and 2.2 of "The smallest triangles at a Heilbronn optimum: a stress bound and a rank
conjecture" (10.5281/zenodo.24961371), Section 2, in the pinned form; and the lower bound F_9 ≥ α of "Nine points and
their convex hull: a proof of optimality for Heilbronn's problem" (10.5281/zenodo.24868606).
