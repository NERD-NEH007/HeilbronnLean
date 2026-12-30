import AreaShare.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Exact values of the least squared-area share constant `AreaShare.C` for three to six points.
Definitions are those of `AreaShare/Statement.lean`, unchanged.
-/
namespace AreaShare

/-- An affinely regular hexagon with integer coordinates, in cyclic order. -/
def hex : Fin 6 → ℤ × ℤ := ![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]

/-! ### Y1: three and four points -/

theorem C_three : C 3 = 1 := by sorry
theorem C_four : C 4 = 1 / 4 := by sorry

/-! ### Y2: five points -/

theorem C_five : C 5 = 4 / 25 * Real.sin (Real.pi / 5) ^ 2 := by sorry

/-! ### Y3: six points -/

theorem hex_feasible : Feasible (ofInt hex) (1 / 72) := by sorry

/-- Upper bound: no six points have share above `1 / 72`. -/
theorem six_upper (p : Fin 6 → ℝ × ℝ) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 72 := by sorry

theorem C_six : C 6 = 1 / 72 := by sorry

/-! ### Y4: uniqueness at six points -/

/-- Six points with share `1 / 72` are, after relabeling, the image of `hex` under an affine map of the plane. -/
theorem six_unique (p : Fin 6 → ℝ × ℝ) (h : Feasible p (1 / 72)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (a b c d e f : ℝ), ∀ i,
      p (σ i) = (a * (hex i).1 + b * (hex i).2 + e, c * (hex i).1 + d * (hex i).2 + f) := by sorry

end AreaShare
