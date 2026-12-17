# HeilbronnLean

Machine-checked results on Heilbronn-type problems, in Lean 4 with Mathlib. The library grows by one folder per
result. A result enters the library only after an independent proof read and a clean rebuild from scratch.

Version 1.2.0 holds nine results. The changes from version to version are listed in CHANGELOG.md.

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
| `Tetra67/` | six and seven points in a tetrahedron T whose least tetrahedron volume is (14/135) vol(T) and (7/108) vol(T) | forthcoming | attainment only |

Every released theorem depends only on the standard axioms propext, Classical.choice and Quot.sound
(`#print axioms`, checked by `ci/audit_check.py`).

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

## What "pinned" means
Each result has one statement file, fixed before any proof was written. The proofs live in other files. Each released
theorem is restated in the folder's `Release.lean` and tied to the pinned statement by `rfl` on its type. So the
released theorem is, definitionally, the pinned statement. Some pinned files keep their own `sorry` placeholders
(StressBound, F9, F11, Disk7, Disk8, Disk10); this is expected. `#print axioms` shows `sorryAx` for those pinned
names, and only the three standard axioms for the released ones. The pinned files of FiveTri, Pentagon8 and Tetra67
state their results as definitions (`Prop`s) and contain no `sorry`.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
StressBound/                    Theorems 2.1–2.2 of the paper above, Section 2 (README.md: deviations and notes)
F9/                             nine points in a convex region, lower bound (README.md: modules and notes)
F9/Challenge/                   Stead's challenge file, unmodified (used only by F9/Bridge.lean)
F11/                            eleven points, lower bound 2/47 (uses the definitions of F9/Statement.lean)
Disk7/, Disk8/, Disk10/         attainment in the unit disk
FiveTri/                        five points in a triangle
Pentagon8/                      eight points in the √13 pentagon, attainment
Tetra67/                        six and seven points in a tetrahedron, attainment
ci/                             the build check (with its warning baseline), the axiom audit, the statement comparison
SHA256SUMS                      the sha256 of every other file of the library
CHANGELOG.md                    the changes from version to version
LICENSE, NOTICE                 Apache-2.0
THIRD_PARTY_NOTICES.txt         material from T. Stead's heilbronn-convex (MIT)
```

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
LIBS="StressBound F9 FiveTri Pentagon8 Tetra67 Disk10 Disk7 Disk8 F11"
lake build $LIBS 2>&1 | tee build.log
find $LIBS -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in StressBound/AxiomAudit.lean F9/AxiomAudit.lean F9/AxiomAuditRelease.lean F9/BridgeAudit.lean \
    FiveTri/AxiomAudit.lean Pentagon8/AxiomAudit.lean Tetra67/AxiomAudit.lean Disk10/AxiomAudit.lean \
    Disk7/AxiomAudit.lean Disk8/AxiomAudit.lean F11/AxiomAudit.lean; do
  lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
python3 -I ci/stmt_diff_stressbound.py StressBound/Statement.lean StressBound/Release.lean
```
- `sha256sum -c SHA256SUMS` checks every file, the pinned statements included, before anything is built.
- `ci/check_build.sh` requires that every module is built and that there are no errors; that `sorry` appears only in
  the pinned statements and the challenge file, with fixed counts (StressBound 4, F9 4, the challenge file 29, Disk10
  1, Disk7 1, Disk8 1, F11 2); and that the warnings of the build are exactly those pinned in
  `ci/warning_baseline.tsv` (the `sorry` warnings and five linter warnings: one unused variable in FiveTri, four
  unused simp arguments in Pentagon8).
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.
- `ci/stmt_diff_stressbound.py` checks that the four released StressBound statements are the pinned ones, word for word.
- `F9/Bridge.lean` imports all of Mathlib (to compare the copied definitions with Stead's original file), so a full
  build needs the Mathlib cache.

## License
Apache-2.0 (LICENSE, NOTICE). The files listed in THIRD_PARTY_NOTICES.txt contain material from T. Stead's
heilbronn-convex project, under the MIT License, whose text is included there.
