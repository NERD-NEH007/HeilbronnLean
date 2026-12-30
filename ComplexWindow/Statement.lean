import ComplexTriangle.Statement

/-!
Corollary 1.2 of the complex Heilbronn paper, conditional on Theorem 1.1: the bounds on `D` (complex triangles) give
the window `[25/6, 539/108]` for the least squared minor `M` of complex Parseval frames with three rows. `D` and `M`
are the pinned definitions of `ComplexTriangle.Statement`; Theorem 1.1 is a
hypothesis, not proved here.
-/
namespace ComplexWindow
open ComplexTriangle

/-- Theorem 1.1, lower bound: `D m ≫_ε m^(-215/216 - ε)`. -/
def LowerD : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → c * (m : ℝ) ^ (-(215 / 216 + ε)) ≤ D m

/-- Theorem 1.1, upper bound: `D m ≪_ε m^(-7/12 + ε)`. -/
def UpperD : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-(7 / 12 - ε))

/-- Corollary 1.2, lower bound: `M n ≫_ε n^(-539/108 - ε)`. -/
theorem window_lower (h : LowerD) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * (n : ℝ) ^ (-(539 / 108 + ε)) ≤ M n := by sorry

/-- Corollary 1.2, upper bound: `M n ≪_ε n^(-25/6 + ε)`. -/
theorem window_upper (h : UpperD) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C * (n : ℝ) ^ (-(25 / 6 - ε)) := by sorry

/-- The exponent bookkeeping: `3 + 2 b` at the two ends of Theorem 1.1. -/
theorem exponents : (3 : ℚ) + 2 * (215 / 216) = 539 / 108 ∧ (3 : ℚ) + 2 * (7 / 12) = 25 / 6 := by sorry

end ComplexWindow
