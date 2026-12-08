# HeilbronnLean

Machine-checked results on Heilbronn-type problems, in Lean 4 with Mathlib. The library grows by one folder per
result. A result enters the library only after an independent proof read and a clean rebuild from scratch.

Version 1 holds two results.

## Results

| Result | Paper | Lean (folder, pinned statement, sha256) | What is machine-checked | Axioms of the released theorems |
|---|---|---|---|---|
| StressBound: Section 2 of "The smallest triangles at a Heilbronn optimum: a stress bound and a rank conjecture", Theorem 2.1 (identity stresses) and Theorem 2.2 (Maxwell bound for ties) | 10.5281/zenodo.24961371 (v1.2) | `StressBound/`, `StressBound/Statement.lean`, see SHA256SUMS | Theorems 2.1 and 2.2 of the paper, in the pinned form (checked by an independent statement read): the identity stresses, the bound at every configuration, attainment, and affine invariance. The deviations from the paper's wording are listed in `StressBound/README.md`. | propext, Classical.choice, Quot.sound |
| F9: "Nine points and their convex hull: a proof of optimality for Heilbronn's problem", the lower bound F_9 ≥ α | 10.5281/zenodo.24868606 | `F9/`, `F9/Statement.lean`, see SHA256SUMS | The lower bound only (see the wording below). The upper bound F_9 ≤ α and the uniqueness are stated in the pinned file but not yet formalized. | propext, Classical.choice, Quot.sound |

### Scope
- **StressBound.**
  - Machine-checked: Theorems 2.1 and 2.2 of the paper, in the pinned form (checked by an independent statement
    read).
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

## What "pinned" means
Each result has one statement file, fixed before any proof was written. The proofs live in other files. Each released
theorem is restated in the folder's `Release.lean` and tied to the pinned statement by `rfl` on its type. So the
released theorem is, definitionally, the pinned statement. The pinned files keep their own `sorry` placeholders; this
is expected. `#print axioms` shows `sorryAx` for the pinned names, and only the three standard axioms for the released
ones.

## Layout
```
lean-toolchain, lakefile.toml   one shared pin: Lean v4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
StressBound/                    Theorems 2.1–2.2 of the paper above, Section 2 (README.md: deviations and notes)
F9/                             nine points in a convex region, lower bound (README.md: modules and notes)
F9/Challenge/                   Stead's challenge file, unmodified (used only by F9/Bridge.lean)
ci/                             the build check, the axiom audit and the statement comparison
SHA256SUMS                      the sha256 of every other file of the library
LICENSE, NOTICE                 Apache-2.0
THIRD_PARTY_NOTICES.txt         material from T. Stead's heilbronn-convex (MIT)
```

## Build and check
```
sha256sum -c SHA256SUMS
lake exe cache get
lake build StressBound F9 2>&1 | tee build.log
find StressBound F9 -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g' > modules.txt
bash ci/check_build.sh build.log modules.txt
for f in StressBound/AxiomAudit.lean F9/AxiomAudit.lean F9/AxiomAuditRelease.lean F9/BridgeAudit.lean; do
  lake env lean "$f"; done 2>&1 | tee audit.log
python3 -I ci/audit_check.py audit.log
python3 -I ci/stmt_diff_stressbound.py StressBound/Statement.lean StressBound/Release.lean
```
- `sha256sum -c SHA256SUMS` checks every file, the two pinned statements included, before anything is built.
- `ci/check_build.sh` requires that every module is built, that there are no errors, that `sorry` appears only in the
  pinned statements and the challenge file (with fixed counts: 4, 4 and 29), and that there are no other warnings.
- `ci/audit_check.py` compares every `#print axioms` line with one expected table.
- `ci/stmt_diff_stressbound.py` checks that the four released StressBound statements are the pinned ones, word for word.
- `F9/Bridge.lean` imports all of Mathlib (to compare the copied definitions with Stead's original file), so a full
  build needs the Mathlib cache.

## License
Apache-2.0 (LICENSE, NOTICE). The files listed in THIRD_PARTY_NOTICES.txt contain material from T. Stead's
heilbronn-convex project, under the MIT License, whose text is included there.
