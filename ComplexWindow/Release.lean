/-
ComplexWindow/Release.lean: every pinned theorem of `ComplexWindow/Statement.lean`, restated word for word and proved in
`ComplexWindow/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.

`window_lower` and `window_upper` are CONDITIONAL ON THEOREM 1.1 of the paper: `LowerD` and `UpperD` are hypotheses.
-/
import ComplexWindow.Proof

namespace ComplexWindow.Release
open ComplexTriangle ComplexWindow

theorem window_lower (h : LowerD) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * (n : ℝ) ^ (-(539 / 108 + ε)) ≤ M n :=
  ComplexWindow.Proof.window_lower h

theorem window_upper (h : UpperD) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C * (n : ℝ) ^ (-(25 / 6 - ε)) :=
  ComplexWindow.Proof.window_upper h

theorem exponents : (3 : ℚ) + 2 * (215 / 216) = 539 / 108 ∧ (3 : ℚ) + 2 * (7 / 12) = 25 / 6 :=
  ComplexWindow.Proof.exponents

example : type_of% @ComplexWindow.Release.window_lower = type_of% @ComplexWindow.window_lower := rfl
example : type_of% @ComplexWindow.Release.window_upper = type_of% @ComplexWindow.window_upper := rfl
example : type_of% @ComplexWindow.Release.exponents = type_of% @ComplexWindow.exponents := rfl

end ComplexWindow.Release
