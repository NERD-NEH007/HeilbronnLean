# Changelog

## 1.3.0
Ten folders added; the files of version 1.2.0 are unchanged except README.md, NOTICE, `lean-toolchain`, `lakefile.toml`,
`ci/check_build.sh`, `ci/audit_check.py`, `ci/warning_baseline.tsv`, SHA256SUMS and CHANGELOG.md. The toolchain moves to Lean v4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474 (Mathlib tag v4.33.1). README.md now says that every
released theorem stated as proved uses only the standard axioms, and names F9's three conditional theorems as the
exception (their `sorryAx` was already expected by `ci/audit_check.py`).
- `AreaShare/`: the least squared-area share C(n) of n points in the plane (least squared triangle area over the sum of all squared triangle areas) is a finite supremum; C(10) ≥ 1/2075, C(11) ≥ 1/3456, C(12) ≥ 1/5184, with the shares of the eleven- and twelve-point sets exact (the underlying eleven- and twelve-point configurations are Cantrell's, as recorded on the record site).
- `ExactShare/`: C(3) = 1, C(4) = 1/4, C(5) = (4/25) sin²(π/5) and C(6) = 1/72, the six-point optimum unique up to affine maps (the affine regular hexagon).
- `SymmetryLoss/`: C(9) ≥ 1/1150, from an integer nine-point set with one mirror; every nine-point set made of a triangle orbit and a hexagon orbit of the threefold dihedral group, and every nine-point union of at most two orbits of one dihedral group, has share at most 1/1200.
- `Encoding/`: the algebra of the lattice construction for triangles in C²: the encoding identity of four columns (their determinants combine to the cube of a normalized Vandermonde product; the identity is Lemma 2 of u/alswek_codex (Alswek), A two-coordinate lower bound for the Heilbronn triangle problem, preprint, version 1 (18 December 2026), https://rstation.ai/problems/general/papers/19/v1, as credited in Lemma 3.1 of the paper), one equation that detects a repetition in two labels at once, the choice of labels, and the Gaussian-integer facts the construction uses.
- `ComplexTriangle/`: the dictionary between D(m), the largest least triangle determinant of m points in the unit box of C², and M(n), the largest least squared 3 × 3 minor of a complex Parseval frame with three rows: both suprema are finite, D is positive and non-increasing, and each bounds the other with explicit constants.
- `Normalization/`: Proposition 2.1 of the paper: a complex 3 × n matrix of rank 3 becomes a Parseval frame after one change of basis, which scales every squared minor by the same factor.
- `ComplexWindow/`: Corollary 1.2 of the paper: the bounds of Theorem 1.1 on D give the window [25/6, 539/108] for the decay exponent of M.
- `PlaneLattice/`: Lemma 3.7 of the paper (ν = 2): a Z[i]-lattice in a two-dimensional complex plane of C³, of real covolume κ, with two independent vectors of length at most N, has at most C N⁴/κ points in any closed ball of radius N, for an absolute constant C; the exponent 4 cannot be lowered (the standard lattice has at least N⁴/16 points in the ball of radius N for N ≥ 2).
- `GaleOdd/`: the planar core of the odd-n theorem of the paper, in edge-vector form: Lemma 3.5 (cyclic geometric means), Theorem 3.2 (least ear of the difference body) with its equality case, and attainment by the regular polygon.
- `RectangularCB/`: rectangular Cauchy–Binet over the reals and the complex numbers (the files used by ComplexTriangle).
- Labels (README.md, "Kernel check (version 1.3.0)"): FORMALLY VERIFIED (Lean 4.33.1 kernel) for seventeen folders in
  their stated scope (RectangularCB as supporting files), ComplexWindow as a conditional theorem (conditional on Theorem
  1.1), and in F9 only `heilbronn_convex_nine_attained`; F9's three theorems conditional on `ExternalStrata` are not
  formally verified.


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
