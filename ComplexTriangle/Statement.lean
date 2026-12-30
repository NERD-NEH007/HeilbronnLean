import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The dictionary between the triangle problem for points of `ℂ²` and the least maximal minor of complex Parseval frames with
three rows, with explicit constants.
-/
namespace ComplexTriangle
open Matrix

/-- The determinant of the triangle `p q s` in `ℂ²`; it vanishes exactly when the points lie on a complex line. -/
def cdet (p q s : ℂ × ℂ) : ℂ := (q.1 - p.1) * (s.2 - p.2) - (s.1 - p.1) * (q.2 - p.2)

/-- The unit box: real and imaginary parts of both coordinates lie in `[0, 1]`. -/
def box : Set (ℂ × ℂ) :=
  {p | (0 ≤ p.1.re ∧ p.1.re ≤ 1) ∧ (0 ≤ p.1.im ∧ p.1.im ≤ 1) ∧ (0 ≤ p.2.re ∧ p.2.re ≤ 1) ∧ (0 ≤ p.2.im ∧ p.2.im ≤ 1)}

/-- `m` points of the box all of whose triangles have determinant of modulus at least `t`. -/
def TriangleFloor (m : ℕ) (t : ℝ) : Prop :=
  ∃ p : Fin m → ℂ × ℂ, (∀ i, p i ∈ box) ∧ ∀ i j k : Fin m, i < j → j < k → t ≤ ‖cdet (p i) (p j) (p k)‖

/-- The largest possible least determinant of `m` points of the box. -/
noncomputable def D (m : ℕ) : ℝ := sSup {t | TriangleFloor m t}

/-- A complex Parseval frame with three rows all of whose squared `3 × 3` minors are at least `t`. -/
def MinorFloor (n : ℕ) (t : ℝ) : Prop :=
  ∃ F : Matrix (Fin 3) (Fin n) ℂ, F * Fᴴ = 1 ∧ ∀ c : Fin 3 ↪o Fin n, t ≤ ‖(F.submatrix id c).det‖ ^ 2

/-- The largest possible least squared minor. -/
noncomputable def M (n : ℕ) : ℝ := sSup {t | MinorFloor n t}

/-! ### H1: both quantities are genuine suprema -/

theorem triangleFloor_bddAbove {m : ℕ} (h : 3 ≤ m) : BddAbove {t | TriangleFloor m t} := by sorry
theorem minorFloor_bddAbove {n : ℕ} (h : 3 ≤ n) : BddAbove {t | MinorFloor n t} := by sorry
theorem D_pos {m : ℕ} (h : 3 ≤ m) : 0 < D m := by sorry
theorem D_antitone {a b : ℕ} (ha : 3 ≤ a) (h : a ≤ b) : D b ≤ D a := by sorry

/-! ### H2: from points to frames -/

theorem M_ge {n : ℕ} (h : 3 ≤ n) : D n ^ 2 / (16 * (n.choose 3 : ℝ)) ≤ M n := by sorry

/-! ### H3: from frames to points -/

theorem M_le {n : ℕ} (h : 18 ≤ n) : M n ≤ 16 * (6 / (n : ℝ)) ^ 3 * D (n / 6) ^ 2 := by sorry

/-! ### H4: the elementary bound that any theorem on `D` has to beat -/

theorem D_le_elementary {m : ℕ} (h : 3 ≤ m) : D m ≤ 28 / Real.sqrt m := by sorry

/-! ### H5: how a power bound transfers -/

theorem M_le_of_D_le {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b)) :
    ∃ C' : ℝ, ∀ n : ℕ, 18 ≤ n → M n ≤ C' * (n : ℝ) ^ (-(3 + 2 * b)) := by sorry

theorem M_ge_of_D_ge {C b : ℝ} (hC : 0 < C) (h : ∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(3 + 2 * b)) ≤ M n := by sorry

end ComplexTriangle
