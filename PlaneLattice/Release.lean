import PlaneLattice.Statement
import PlaneLattice.Proof

/-!
The eight theorems pinned in `PlaneLattice/Statement.lean`, each restated word for word and proved from
`PlaneLattice/Proof.lean`.
-/
namespace PlaneLattice.Release
open PlaneLattice

/-- The Gram determinant is unchanged by a change of `ℤ[i]`-basis (here: by an elementary operation and by swapping);
this is what makes `gram` the covolume of the lattice and not of the basis. -/
theorem gram_add_smul (b₁ b₂ : Fin 3 → ℂ) (k : GaussianInt) :
    gram b₁ (fun i => b₂ i + GaussianInt.toComplex k * b₁ i) = gram b₁ b₂ :=
  PlaneLattice.Proof.gram_add_smul b₁ b₂ k

theorem gram_swap (b₁ b₂ : Fin 3 → ℂ) : gram b₂ b₁ = gram b₁ b₂ :=
  PlaneLattice.Proof.gram_swap b₁ b₂

/-- Independence: the Gram determinant is nonnegative, and positive exactly when `b₁, b₂` are `ℂ`-independent. -/
theorem gram_nonneg (b₁ b₂ : Fin 3 → ℂ) : 0 ≤ gram b₁ b₂ :=
  PlaneLattice.Proof.gram_nonneg b₁ b₂

theorem gram_pos_iff (b₁ b₂ : Fin 3 → ℂ) :
    0 < gram b₁ b₂ ↔ ∀ x y : ℂ, (∀ i, x * b₁ i + y * b₂ i = 0) → x = 0 ∧ y = 0 :=
  PlaneLattice.Proof.gram_pos_iff b₁ b₂

/-- Every ball contains finitely many lattice points, so `Set.ncard` below is a true count, not the junk value `0` of
an infinite set. -/
theorem ballPts_finite (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ) (h : 0 < gram b₁ b₂) : (ballPts b₁ b₂ c N).Finite :=
  PlaneLattice.Proof.ballPts_finite b₁ b₂ c N h

/-- **Lemma `lem:plane` (ν = 2).** -/
theorem ball_count : ∃ C : ℝ, 0 < C ∧ ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 0 < gram b₁ b₂ → TwoShort b₁ b₂ N →
    ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂ :=
  PlaneLattice.Proof.ball_count

/-- The hypotheses of `ball_count` can be met, for every radius `N ≥ 1` (the standard lattice `ℤ[i]² × {0}`). -/
theorem hypotheses_satisfiable (N : ℝ) (hN : 1 ≤ N) :
    0 < gram ![1, 0, 0] ![0, 1, 0] ∧ TwoShort ![1, 0, 0] ![0, 1, 0] N :=
  PlaneLattice.Proof.hypotheses_satisfiable N hN

/-- The exponent `4` cannot be lowered: the standard lattice has at least `N⁴ / 16` points in the ball of radius `N`
about `0`, for every `N ≥ 2`. -/
theorem ball_count_lower (N : ℝ) (hN : 2 ≤ N) :
    N ^ 4 / 16 ≤ ((ballPts ![1, 0, 0] ![0, 1, 0] 0 N).ncard : ℝ) :=
  PlaneLattice.Proof.ball_count_lower N hN

/-! Each released theorem has exactly the type of the pinned one (checked by `rfl`). -/
example : type_of% @PlaneLattice.Release.gram_add_smul = type_of% @PlaneLattice.gram_add_smul := rfl
example : type_of% @PlaneLattice.Release.gram_swap = type_of% @PlaneLattice.gram_swap := rfl
example : type_of% @PlaneLattice.Release.gram_nonneg = type_of% @PlaneLattice.gram_nonneg := rfl
example : type_of% @PlaneLattice.Release.gram_pos_iff = type_of% @PlaneLattice.gram_pos_iff := rfl
example : type_of% @PlaneLattice.Release.ballPts_finite = type_of% @PlaneLattice.ballPts_finite := rfl
example : type_of% @PlaneLattice.Release.ball_count = type_of% @PlaneLattice.ball_count := rfl
example : type_of% @PlaneLattice.Release.hypotheses_satisfiable = type_of% @PlaneLattice.hypotheses_satisfiable := rfl
example : type_of% @PlaneLattice.Release.ball_count_lower = type_of% @PlaneLattice.ball_count_lower := rfl

end PlaneLattice.Release
