import AreaShare.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic

/-!
Highly symmetric point sets do not maximize the least squared-area share: a formal comparison at nine points and for all
large numbers of points. Definitions of the share are those of `AreaShare/Statement.lean`, unchanged.
-/
namespace SymmetryLoss
open AreaShare

/-- The point of the plane as a complex number. -/
def toC (q : ℝ × ℝ) : ℂ := ⟨q.1, q.2⟩

/-- The orbit of `z` under the dihedral group of order `2m` that fixes `0` and the real axis: all rotations of `z` and of its
conjugate by multiples of `2π/m`. -/
def orbit (m : ℕ) (z : ℂ) : Set ℂ :=
  {w | ∃ k : ℕ, w = Complex.exp (2 * Real.pi * Complex.I * k / m) * z ∨
    w = Complex.exp (2 * Real.pi * Complex.I * k / m) * (starRingEnd ℂ) z}

/-- The set of points is a union of at most two orbits of one dihedral group (`z₁` and `z₂` may give the same orbit). -/
def TwoOrbits {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  ∃ (m : ℕ) (z₁ z₂ : ℂ), 0 < m ∧ Set.range (fun i => toC (p i)) = orbit m z₁ ∪ orbit m z₂

/-- An integer nine-point set with one mirror. -/
def z9 : Fin 9 → ℤ × ℤ :=
  ![(0, 0), (91, 91), (24, 184), (-150, 54), (-69, 165), (91, -91), (24, -184), (-150, -54), (-69, -165)]

/-- Nine points: a triangle orbit and a hexagon orbit of the threefold dihedral group, written after the affine change
`(X, Y) ↦ (X, Y / √3)`, which makes the rotation rational. -/
noncomputable def threeSix (x a b : ℝ) : Fin 9 → ℝ × ℝ :=
  ![(x, 0), (-x / 2, x / 2), (-x / 2, -x / 2),
    (a, b), (-(a + 3 * b) / 2, (a - b) / 2), ((3 * b - a) / 2, -(a + b) / 2),
    (a, -b), ((3 * b - a) / 2, (a + b) / 2), (-(a + 3 * b) / 2, (b - a) / 2)]

/-! ### S1: a nine-point set with a single mirror -/

theorem z9_feasible : Feasible (ofInt z9) (1 / 1150) := by sorry
theorem C_nine : (1 : ℝ) / 1150 ≤ C 9 := by sorry

/-! ### S2: the triangle-and-hexagon family stays below -/

theorem threeSix_upper (x a b s : ℝ) (h : Feasible (threeSix x a b) s) : s ≤ 1 / 1200 := by sorry

/-! ### S3: every union of at most two dihedral orbits stays below, at nine points -/

theorem nine_upper (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 1200 := by sorry
theorem symmetry_loses_at_nine (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s < C 9 := by sorry

/-! ### S4: a lower bound for every number of points -/

theorem C_lower {n : ℕ} (hn : 3 ≤ n) : 1 / (n : ℝ) ^ 7 ≤ C n := by sorry

/-! ### S5: symmetry loses for all large numbers of points -/

theorem symmetry_loses_large {n : ℕ} (hn : 7938 ≤ n) (p : Fin n → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) :
    s < C n := by sorry

end SymmetryLoss
