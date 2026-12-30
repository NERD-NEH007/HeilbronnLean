# HeilbronnLean

Machine-checked results on Heilbronn-type problems, in Lean 4 with Mathlib. The library grows by one folder per
result. A result enters the library only after an independent source read and a clean rebuild from scratch.

Version 1.3.0 holds eighteen results: the nine of version 1.2.0 and nine more, with the Cauchy–Binet files they
use (`RectangularCB/`, from FramesLean). The changes from version to version are listed in CHANGELOG.md.

## Results

| Folder | Result | Paper | Kind |
|---|---|---|---|
| `StressBound/` | Theorems 2.1 (identity stresses) and 2.2 (Maxwell bound for ties) of "The smallest triangles at a Heilbronn optimum: a stress bound and a rank conjecture", Section 2 | 10.5281/zenodo.24961371 (v1.2) | theorems, in the pinned form |
| `F9/` | F_9 ≥ α: nine points whose convex hull has area 1 and whose smallest triangle has area α, from "Nine points and their convex hull: a proof of optimality for Heilbronn's problem" | 10.5281/zenodo.24868606 | lower bound only |
| `F11/` | 2/47 ≤ F_11: Cantrell's eleven points, convex hull of area 1, smallest triangle of area 2/47 | 10.5281/zenodo.24883591 | lower bound only |
| `Disk7/` | the regular heptagon in the closed unit disk has least triangle area 2 sin(2π/7) sin²(π/7) | — | attainment only |
| `Disk8/` | the regular heptagon plus its center has least triangle area (1/2) sin(π/7) | — | attainment only |
| `Disk10/` | the regular nonagon plus its center has least triangle area 2 sin²(π/9) sin(2π/9) | 10.5281/zenodo.24865651 | attainment only |
| `FiveTri/` | any five points in a closed triangle of area 1 span a triangle of area at most (5 − √5)/10 | — | a bound (not sharp) |
| `Pentagon8/` | eight points in the √13 pentagon K whose least triangle area is (2√13 − 7)/3 times the area of K | forthcoming | attainment only |
| `Tetra67/` | six and seven points in a tetrahedron T whose least tetrahedron volume is (14/135) vol(T) and (7/108) vol(T) | 10.5281/zenodo.25314368 | attainment only |
| `AreaShare/` | the least squared-area share C(n) of n points in the plane (least squared triangle area over the sum of all squared triangle areas) is a finite supremum; C(10) ≥ 1/2075, C(11) ≥ 1/3456, C(12) ≥ 1/5184, with the shares of the eleven- and twelve-point sets exact (the underlying eleven- and twelve-point configurations are Cantrell's, as recorded on the record site) | 10.5281/zenodo.25647849 (balance law v1.1), for the 11- and 12-point values | lower bounds and structure |
| `ExactShare/` | C(3) = 1, C(4) = 1/4, C(5) = (4/25) sin²(π/5) and C(6) = 1/72, the six-point optimum unique up to affine maps (the affine regular hexagon) | 10.5281/zenodo.25512390 | exact values |
| `SymmetryLoss/` | C(9) ≥ 1/1150, from an integer nine-point set with one mirror; every nine-point set made of a triangle orbit and a hexagon orbit of the threefold dihedral group, and every nine-point union of at most two orbits of one dihedral group, has share at most 1/1200 | 10.5281/zenodo.25647849 (balance law v1.1) | lower bound; bounds for symmetric families |
| `Encoding/` | the algebra of the lattice construction for triangles in C²: the encoding identity of four columns (their determinants combine to the cube of a normalized Vandermonde product; the identity is Lemma 2 of u/alswek_codex (Alswek), A two-coordinate lower bound for the Heilbronn triangle problem, preprint, version 1 (18 December 2026), https://rstation.ai/problems/general/papers/19/v1, as credited in Lemma 3.1 of the paper), one equation that detects a repetition in two labels at once, the choice of labels, and the Gaussian-integer facts the construction uses | 10.5281/zenodo.25516360 (v1.1) | lemmas, in the pinned form |
| `ComplexTriangle/` | the dictionary between D(m), the largest least triangle determinant of m points in the unit box of C², and M(n), the largest least squared 3 × 3 minor of a complex Parseval frame with three rows: both suprema are finite, D is positive and non-increasing, and each bounds the other with explicit constants | 10.5281/zenodo.25516360 (v1.1) | theorems, in the pinned form |
| `Normalization/` | Proposition 2.1 of the paper: a complex 3 × n matrix of rank 3 becomes a Parseval frame after one change of basis, which scales every squared minor by the same factor | 10.5281/zenodo.25516360 (v1.1) | theorem, in the pinned form |
| `ComplexWindow/` | Corollary 1.2 of the paper: the bounds of Theorem 1.1 on D give the window [25/6, 539/108] for the decay exponent of M | 10.5281/zenodo.25516360 (v1.1) | conditional on Theorem 1.1 |
| `PlaneLattice/` | Lemma 3.7 of the paper (ν = 2): a Z[i]-lattice in a two-dimensional complex plane of C³, of real covolume κ, with two independent vectors of length at most N, has at most C N⁴/κ points in any closed ball of radius N, for an absolute constant C; the exponent 4 cannot be lowered (the standard lattice has at least N⁴/16 points in the ball of radius N for N ≥ 2) | 10.5281/zenodo.25516360 (v1.1) | lemma, in the pinned form |
| `GaleOdd/` | the planar core of the odd-n theorem of the paper, in edge-vector form: Lemma 3.5 (cyclic geometric means), Theorem 3.2 (least ear of the difference body) with its equality case, and attainment by the regular polygon | 10.5281/zenodo.25382173 | theorems, in the pinned form |
| `RectangularCB/` | rectangular Cauchy–Binet over the reals and the complex numbers (the files used by ComplexTriangle) | 10.5281/zenodo.25314307 (FramesLean 1.6.0) | supporting files |

Every released theorem stated as proved depends only on the standard axioms propext, Classical.choice and
Quot.sound (`#print axioms`, checked by `ci/audit_check.py`). The exception is F9's three conditional theorems
`F9.Release.heilbronn_convex_nine_upper_bound`, `F9.Release.heilbronn_convex_nine` and
`F9.Release.heilbronn_convex_nine_unique`: they take the unproved hypothesis `ExternalStrata` and restate pinned
statements that are not proved here, so `#print axioms` shows `sorryAx` for them, as `ci/audit_check.py` expects.
The papers of the new rows: the least squared-area share of six, seven and eight planar points (ExactShare);
Heilbronn's triangle problem in the complex plane C² and the least minor of complex frames, v1.1 (Encoding,
ComplexTriangle, Normalization, ComplexWindow, PlaneLattice); Heilbronn's problem for n points in R^{n−3} (GaleOdd).

### Scope
- **StressBound.**
  - Machine-checked: Theorems 2.1 and 2.2 of the paper, in the pinned form (checked by an independent statement
    read). The deviations from the paper's wording are listed in `StressBound/README.md`.
  - The paper's rank conjecture (Conjecture 4.1) is open; it is not formalized here.
  - Attainment: the bound is attained, for every m ≥ 3, by a family of 2m − 5 triangles covering m points (a rank
    pattern; neither a common area nor general position is claimed).
- **F9.** F_9 is the largest possible area of the smallest triangle among nine points whose convex hull has area 1;
  α ≈ 0.0640648 is the value of Cantrell's configuration (a root of a degree-14 polynomial given in the paper).
  "In Lean 4 with Mathlib we have verified the lower bound of Theorem A: there are nine points whose convex hull
  has area 1 and whose smallest triangle has area exactly α (Lean: `heilbronn_convex_nine_attained`, stated on the
  definitions of T. Stead's `heilbronn-convex` project, copied verbatim; the proof uses only the standard axioms
  propext, Classical.choice and Quot.sound). The witness is Cantrell's configuration. The upper bound F_9 ≤ α and the
  uniqueness are not yet formalized."
  - "Unconditional" applies to this theorem only. It is never attached to F_9 = α.
- **F11.** `F11.Release.cantrell_admissible` and `F11.Release.cantrell_eleven`: Cantrell's eleven points have a
  convex hull of area 1 and smallest triangle 2/47, so 2/47 ≤ F_11 (`F9.h_convex 11`, the same definitions as F9).
  Only the lower bound is formalized; the value F_11 itself is not stated here.
- **Disk7, Disk8, Disk10.** Points in the closed unit disk; the least triangle area is the minimum over all triples.
  Each folder proves that one explicit configuration lies in the disk and has the stated least area
  (`disk_seven_attained`, `disk_eight_attained`, `disk_ten_attained`). Attainment only: that no configuration does
  better is not formalized.
- **FiveTri.** `FiveTri.Release.five_in_triangle`: for any triangle ABC of area 1 and any five points in it (the
  closed triangle), some three of the points span a triangle of area at most (5 − √5)/10. The bound is not the best
  possible one; no optimality is claimed.
- **Pentagon8.** K is the pentagon with vertices (0, 0), (1, 0), (0, 1), (−u, 1 − t), (u − 1, t), where
  u = (√13 − 3)/2 and t = (4 − √13)/3. `Pentagon8.Release.attainment`: eight explicit points (the five vertices of K
  and three more) lie in K, and their least triangle area is (2√13 − 7)/3 times the area of K. Attainment only.
- **Tetra67.** T is the tetrahedron with vertices (0,0,0), (1,0,0), (0,1,0), (0,0,1). `six_attainment` and
  `seven_attainment`: six (seven) explicit points with exact rational coordinates lie in T, and the least volume of a
  tetrahedron spanned by four of them is (14/135) vol(T) ((7/108) vol(T)); `six_exists` and `seven_exists` are the
  existential forms. Attainment only: nothing is claimed about other configurations.
- **ComplexWindow.** `window_lower` and `window_upper` take the two halves of Theorem 1.1 of the paper as
  hypotheses (`LowerD`, `UpperD`), which are not proved here; `exponents` is the arithmetic of the two ends. The
  window is a conditional result here.
- **AreaShare, ExactShare.** C(n) is the supremum over all n-point configurations; `C_eq_integer_sup` shows it is
  also the supremum over integer configurations. The bounds at 10, 11 and 12 points are lower bounds only.
- **GaleOdd.** The statements use the edge vectors of the polygon with signs (whether an edge belongs to the
  polygon P or to −P); the edges are counterclockwise in an open half-plane (`CCW`). The translation back to the
  paper's polygon (Section 3.4) is not part of the folder.

### Kernel check (version 1.3.0)
Every module of the library except the three F9 files named below was rebuilt from source with Lean 4.33.1 and replayed
with leanchecker, against Mathlib v4.33.1 (0df444a360), which was used as officially prebuilt and was not replayed. Labels:
- **FORMALLY VERIFIED (Lean 4.33.1 kernel; released theorems tied by rfl to the pinned statements; standard axioms only)**, each in the scope its row and its Scope bullet above state: StressBound (Theorems 2.1, 2.2); F11 (lower
  bound 2/47 ≤ F_11); Disk7, Disk8 and Disk10 (attainment only); FiveTri (a non-sharp bound); Pentagon8 and Tetra67
  (attainment only); AreaShare (finite supremum and lower bounds); ExactShare (C(3) to C(6), with six-point
  uniqueness); SymmetryLoss; Encoding, ComplexTriangle and Normalization; PlaneLattice (Lemma 3.7, ν = 2); GaleOdd (the
  planar core, in edge-vector form); RectangularCB (supporting files: kernel-checked, no released result).
- **ComplexWindow: FORMALLY VERIFIED as a conditional theorem**, conditional on Theorem 1.1: `window_lower` and
  `window_upper` take Theorem 1.1's two halves (`LowerD`, `UpperD`) as hypotheses, which are not proved here.
- **F9, split.** `heilbronn_convex_nine_attained` (F_9 ≥ α, on the definitions copied verbatim from Stead's project) is
  FORMALLY VERIFIED (Lean 4.33.1 kernel), with standard axioms only. The three theorems
  `heilbronn_convex_nine_upper_bound`, `heilbronn_convex_nine` and `heilbronn_convex_nine_unique` are **not formally
  verified**: they are pinned statements conditional on the unproved hypothesis `ExternalStrata`, and `#print axioms`
  shows `sorryAx` for them by design. The label FORMALLY VERIFIED never attaches to F_9 = α.
- `F9/Bridge.lean`, `F9/BridgeAudit.lean` and `F9/Challenge/HeilbronnChallenge.lean` import all of Mathlib; their
  Lean 4.33.1 check is the clean build of this version ("Build and check" below).

## What "pinned" means
Each result has one statement file, fixed before any proof was written. The proofs live in other files. Each released
theorem is restated in the folder's `Release.lean` and tied to the pinned statement by `rfl` on its type. So the
released theorem is, definitionally, the pinned statement. Some pinned files keep their own `sorry` placeholders
(StressBound, F9, F11, Disk7, Disk8, Disk10, AreaShare, ExactShare, Encoding, ComplexTriangle, Normalization,
ComplexWindow, PlaneLattice, GaleOdd, SymmetryLoss); this is expected. `#print axioms` shows `sorryAx` for those pinned
names, and only the three standard axioms for the released ones (F9's three conditional theorems excepted, see above). The pinned files of FiveTri, Pentagon8 and Tetra67
state their results as definitions (`Prop`s) and contain no `sorry`.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (tag v4.33.1)
StressBound/                    Theorems 2.1–2.2 of the paper above, Section 2 (README.md: deviations and notes)
F9/                             nine points in a convex region, lower bound (README.md: modules and notes)
F9/Challenge/                   Stead's challenge file, unmodified (used only by F9/Bridge.lean)
F11/                            eleven points, lower bound 2/47 (uses the definitions of F9/Statement.lean)
Disk7/, Disk8/, Disk10/         attainment in the unit disk
FiveTri/                        five points in a triangle
Pentagon8/                      eight points in the √13 pentagon, attainment
Tetra67/                        six and seven points in a tetrahedron, attainment
AreaShare/                      the least squared-area share C(n): structure, bounds at 10, 11, 12 points
ExactShare/                     C(3), C(4), C(5), C(6) exactly; uniqueness at six points
SymmetryLoss/                   C(9) ≥ 1/1150; the bound 1/1200 for symmetric nine-point families
RectangularCB/                  rectangular Cauchy–Binet (from FramesLean 1.6.0, unchanged)
Encoding/                       triangles in C²: the algebra of the lattice construction
ComplexTriangle/                triangles in C² and complex frames with three rows: the dictionary
Normalization/                  Proposition 2.1 of the complex paper
ComplexWindow/                  Corollary 1.2 of the complex paper (conditional on Theorem 1.1)
PlaneLattice/                   Lemma 3.7 of the complex paper
GaleOdd/                        the planar core of the odd-n theorem for n points in R^{n−3}
ci/                             the build check (with its warning baseline), the axiom audit, the statement comparison
SHA256SUMS                      the sha256 of every other file of the library, except the build workflow
                                (.github/) and CITATION.cff of the public repository
CHANGELOG.md                    the changes from version to version
LICENSE, NOTICE                 Apache-2.0
THIRD_PARTY_NOTICES.txt         material from T. Stead's heilbronn-convex (MIT)
```

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
LIBS="StressBound F9 FiveTri Pentagon8 Tetra67 Disk10 Disk7 Disk8 F11 AreaShare ExactShare SymmetryLoss RectangularCB Encoding ComplexTriangle Normalization ComplexWindow PlaneLattice GaleOdd"
lake build $LIBS 2>&1 | tee build.log
find $LIBS -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in StressBound/AxiomAudit.lean F9/AxiomAudit.lean F9/AxiomAuditRelease.lean F9/BridgeAudit.lean \
    FiveTri/AxiomAudit.lean Pentagon8/AxiomAudit.lean Tetra67/AxiomAudit.lean Disk10/AxiomAudit.lean \
    Disk7/AxiomAudit.lean Disk8/AxiomAudit.lean F11/AxiomAudit.lean \
    AreaShare/AxiomAudit.lean ExactShare/AxiomAudit.lean SymmetryLoss/AxiomAudit.lean Encoding/AxiomAudit.lean \
    ComplexTriangle/AxiomAudit.lean Normalization/AxiomAudit.lean ComplexWindow/AxiomAudit.lean PlaneLattice/AxiomAudit.lean \
    GaleOdd/AxiomAudit.lean; do
  lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
python3 -I ci/stmt_diff_stressbound.py StressBound/Statement.lean StressBound/Release.lean
```
- `sha256sum -c SHA256SUMS` checks every file except the build workflow (`.github/`) and `CITATION.cff`, the pinned
  statements included, before anything is built.
- `ci/check_build.sh` requires that every module is built and that there are no errors; that `sorry` appears only in
  the pinned statements and the challenge file, with fixed counts (StressBound 4, F9 4, the challenge file 29, Disk10
  1, Disk7 1, Disk8 1, F11 2, AreaShare 12, ComplexTriangle 9, ComplexWindow 3, Encoding 6, ExactShare 7, GaleOdd 4, Normalization 4, PlaneLattice 8, SymmetryLoss 7; 102
  in all); and that the warnings of the build are exactly those pinned in `ci/warning_baseline.tsv` (the `sorry`
  warnings and the known linter warnings, each counted).
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.
- `ci/stmt_diff_stressbound.py` checks that the four released StressBound statements are the pinned ones, word for word.
- `F9/Bridge.lean` imports all of Mathlib (to compare the copied definitions with Stead's original file), so a full
  build needs the Mathlib cache.

## License
Apache-2.0 (LICENSE, NOTICE). The files listed in THIRD_PARTY_NOTICES.txt contain material from T. Stead's
heilbronn-convex project, under the MIT License, whose text is included there.
