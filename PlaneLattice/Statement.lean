import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
Lemma `lem:plane` of the complex Heilbronn paper (Section 3.4, the case `K = ℂ`, `ν = 2`): a `ℤ[i]`-lattice in a
two-dimensional complex plane of `ℂ³`, of real covolume `κ`, that contains two independent vectors of length at most
`N`, has at most `C N⁴ / κ` points in any closed ball of radius `N`, with an absolute constant `C`.

The lattice is given by a `ℤ[i]`-basis `b₁, b₂` (every lattice of the paper has one). Its real covolume in its plane is
the Hermitian Gram determinant `‖b₁‖²‖b₂‖² - |⟨b₁, b₂⟩|²` (the real 4-volume spanned by `b₁, i b₁, b₂, i b₂`); it does
not depend on the choice of basis. Lengths are Euclidean on `ℂ³ = ℝ⁶`; no conjugation enters the lattice itself.
-/
namespace PlaneLattice

/-- Squared Euclidean length on `ℂ³`. -/
noncomputable def sq (u : Fin 3 → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

/-- The Hermitian inner product on `ℂ³` (linear in the first argument). -/
noncomputable def herm (u v : Fin 3 → ℂ) : ℂ := ∑ i, u i * (starRingEnd ℂ) (v i)

/-- The Hermitian Gram determinant of `b₁, b₂`: the real covolume of the lattice `ℤ[i] b₁ + ℤ[i] b₂` in its plane. -/
noncomputable def gram (b₁ b₂ : Fin 3 → ℂ) : ℝ := sq b₁ * sq b₂ - Complex.normSq (herm b₁ b₂)

/-- The lattice point with `ℤ[i]`-coordinates `m` in the basis `b₁, b₂`. -/
noncomputable def pt (b₁ b₂ : Fin 3 → ℂ) (m : GaussianInt × GaussianInt) : Fin 3 → ℂ :=
  fun i => GaussianInt.toComplex m.1 * b₁ i + GaussianInt.toComplex m.2 * b₂ i

/-- Coordinates of the lattice points in the closed ball of radius `N` about `c`. -/
def ballPts (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ) : Set (GaussianInt × GaussianInt) :=
  {m | sq (fun i => pt b₁ b₂ m i - c i) ≤ N ^ 2}

/-- The lattice contains two vectors, independent over `ℂ`, of length at most `N`. -/
def TwoShort (b₁ b₂ : Fin 3 → ℂ) (N : ℝ) : Prop :=
  ∃ m m' : GaussianInt × GaussianInt, gram (pt b₁ b₂ m) (pt b₁ b₂ m') ≠ 0 ∧
    sq (pt b₁ b₂ m) ≤ N ^ 2 ∧ sq (pt b₁ b₂ m') ≤ N ^ 2

/-- The Gram determinant is unchanged by a change of `ℤ[i]`-basis (here: by an elementary operation and by swapping);
this is what makes `gram` the covolume of the lattice and not of the basis. -/
theorem gram_add_smul (b₁ b₂ : Fin 3 → ℂ) (k : GaussianInt) :
    gram b₁ (fun i => b₂ i + GaussianInt.toComplex k * b₁ i) = gram b₁ b₂ := by sorry

theorem gram_swap (b₁ b₂ : Fin 3 → ℂ) : gram b₂ b₁ = gram b₁ b₂ := by sorry

/-- Independence: the Gram determinant is nonnegative, and positive exactly when `b₁, b₂` are `ℂ`-independent. -/
theorem gram_nonneg (b₁ b₂ : Fin 3 → ℂ) : 0 ≤ gram b₁ b₂ := by sorry

theorem gram_pos_iff (b₁ b₂ : Fin 3 → ℂ) :
    0 < gram b₁ b₂ ↔ ∀ x y : ℂ, (∀ i, x * b₁ i + y * b₂ i = 0) → x = 0 ∧ y = 0 := by sorry

/-- Every ball contains finitely many lattice points, so `Set.ncard` below is a true count, not the junk value `0` of
an infinite set. -/
theorem ballPts_finite (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ) (h : 0 < gram b₁ b₂) : (ballPts b₁ b₂ c N).Finite := by sorry

/-- **Lemma `lem:plane` (ν = 2).** -/
theorem ball_count : ∃ C : ℝ, 0 < C ∧ ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 0 < gram b₁ b₂ → TwoShort b₁ b₂ N →
    ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂ := by sorry

/-- The hypotheses of `ball_count` can be met, for every radius `N ≥ 1` (the standard lattice `ℤ[i]² × {0}`). -/
theorem hypotheses_satisfiable (N : ℝ) (hN : 1 ≤ N) :
    0 < gram ![1, 0, 0] ![0, 1, 0] ∧ TwoShort ![1, 0, 0] ![0, 1, 0] N := by sorry

/-- The exponent `4` cannot be lowered: the standard lattice has at least `N⁴ / 16` points in the ball of radius `N`
about `0`, for every `N ≥ 2`. -/
theorem ball_count_lower (N : ℝ) (hN : 2 ≤ N) :
    N ^ 4 / 16 ≤ ((ballPts ![1, 0, 0] ![0, 1, 0] 0 N).ncard : ℝ) := by sorry

end PlaneLattice
