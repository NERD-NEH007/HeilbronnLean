/-
SymmetryLoss/Release.lean: every pinned theorem of `SymmetryLoss/Statement.lean`, restated word for word and proved in
`SymmetryLoss/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.
-/
import SymmetryLoss.Proof

namespace SymmetryLoss.Release
open AreaShare SymmetryLoss

theorem z9_feasible : Feasible (ofInt z9) (1 / 1150) :=
  SymmetryLoss.z9_feasible_proof

theorem C_nine : (1 : ℝ) / 1150 ≤ C 9 :=
  SymmetryLoss.C_nine_proof

theorem threeSix_upper (x a b s : ℝ) (h : Feasible (threeSix x a b) s) : s ≤ 1 / 1200 :=
  SymmetryLoss.threeSix_upper_proof x a b s h

theorem nine_upper (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 1200 :=
  SymmetryLoss.nine_upper_proof p hp s h

theorem symmetry_loses_at_nine (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s < C 9 :=
  SymmetryLoss.symmetry_loses_at_nine_proof p hp s h

theorem C_lower {n : ℕ} (hn : 3 ≤ n) : 1 / (n : ℝ) ^ 7 ≤ C n :=
  SymmetryLoss.C_lower_proof hn

theorem symmetry_loses_large {n : ℕ} (hn : 7938 ≤ n) (p : Fin n → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) :
    s < C n :=
  SymmetryLoss.symmetry_loses_large_proof hn p hp s h

example : type_of% @SymmetryLoss.Release.z9_feasible = type_of% @SymmetryLoss.z9_feasible := rfl
example : type_of% @SymmetryLoss.Release.C_nine = type_of% @SymmetryLoss.C_nine := rfl
example : type_of% @SymmetryLoss.Release.threeSix_upper = type_of% @SymmetryLoss.threeSix_upper := rfl
example : type_of% @SymmetryLoss.Release.nine_upper = type_of% @SymmetryLoss.nine_upper := rfl
example : type_of% @SymmetryLoss.Release.symmetry_loses_at_nine = type_of% @SymmetryLoss.symmetry_loses_at_nine := rfl
example : type_of% @SymmetryLoss.Release.C_lower = type_of% @SymmetryLoss.C_lower := rfl
example : type_of% @SymmetryLoss.Release.symmetry_loses_large = type_of% @SymmetryLoss.symmetry_loses_large := rfl

end SymmetryLoss.Release
