/-
ExactShare/Release.lean: every pinned theorem of `ExactShare/Statement.lean`, restated word for word and proved in
`ExactShare/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.
-/
import ExactShare.Proof

namespace AreaShare.ExactRelease
open AreaShare

theorem C_three : C 3 = 1 :=
  AreaShare.C_three_proof

theorem C_four : C 4 = 1 / 4 :=
  AreaShare.C_four_proof

theorem C_five : C 5 = 4 / 25 * Real.sin (Real.pi / 5) ^ 2 :=
  AreaShare.C_five_proof

theorem hex_feasible : Feasible (ofInt hex) (1 / 72) :=
  AreaShare.hex_feasible_proof

theorem six_upper (p : Fin 6 → ℝ × ℝ) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 72 :=
  AreaShare.six_upper_proof p s h

theorem C_six : C 6 = 1 / 72 :=
  AreaShare.C_six_proof

theorem six_unique (p : Fin 6 → ℝ × ℝ) (h : Feasible p (1 / 72)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (a b c d e f : ℝ), ∀ i,
      p (σ i) = (a * (hex i).1 + b * (hex i).2 + e, c * (hex i).1 + d * (hex i).2 + f) :=
  AreaShare.six_unique_proof p h

example : type_of% @AreaShare.ExactRelease.C_three = type_of% @AreaShare.C_three := rfl
example : type_of% @AreaShare.ExactRelease.C_four = type_of% @AreaShare.C_four := rfl
example : type_of% @AreaShare.ExactRelease.C_five = type_of% @AreaShare.C_five := rfl
example : type_of% @AreaShare.ExactRelease.hex_feasible = type_of% @AreaShare.hex_feasible := rfl
example : type_of% @AreaShare.ExactRelease.six_upper = type_of% @AreaShare.six_upper := rfl
example : type_of% @AreaShare.ExactRelease.C_six = type_of% @AreaShare.C_six := rfl
example : type_of% @AreaShare.ExactRelease.six_unique = type_of% @AreaShare.six_unique := rfl

end AreaShare.ExactRelease
