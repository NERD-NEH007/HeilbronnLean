/-
StressBound/BoundAll.lean: Theorem 2.2, the bound at EVERY configuration X (deviation 3 of the pinned statement, taken
literally), and `maxwell_bound_proof` against the pinned `StressBound.maxwell_bound`.

Route (lower semicontinuity of the rank, in a Gram-determinant form; `isOpen_setOf_linearIndependent` is not at the
pinned Mathlib):
1. Choose r = rank A(X) linearly independent rows of A(X) (`exists_linearIndependent'`). With Sel the row selection,
   R(ε) = Sel · A(X + εV), and G(ε) = R(ε) R(ε)ᵀ (r × r).
2. det G(0) ≠ 0: if G(0) v = 0 then |R(0)ᵀ v|² = 0, so ∑ v_k (row k) = 0 and v = 0 by independence.
3. ε ↦ det G(ε) is continuous (A(X + εV) is affine in ε), so det G(ε) ≠ 0 for |ε| < δ.
4. V puts the vertices of one triple S0 ∈ T at a unit triangle, so D_{S0}(X + εV) = c + gε + ε² (`D_expand`), a
   monic quadratic: among ε = δ/2, δ/3, δ/4 one is not a root.
5. At that ε: r = rank G(ε) ≤ rank R(ε) ≤ rank A(X + εV) ≤ 2n_T - 5 (`rank_le_of_tri`).
-/
import StressBound.BoundTri
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
namespace StressBound

open Matrix Filter Topology

variable {n : ℕ}

theorem gradD_add_smul (S : Tri n) (X V : Config n) (ε : ℝ) (ac : Fin n × Fin 2) :
    gradD S (X + ε • V) ac = gradD S X ac + ε * gradD S V ac := by
  simp only [gradD, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem continuous_tie (P X V : Config n) (T : Finset (Tri n)) :
    Continuous fun ε : ℝ => tieMatrix P (X + ε • V) T := by
  refine continuous_matrix fun S ac => ?_
  simp only [tieMatrix, Matrix.of_apply, gradD_add_smul]
  fun_prop

/-- The unit triangle on the triple S0: vertex j at (1, 0), vertex k at (0, 1), every other point at 0. -/
def unitV (S0 : Tri n) : Config n := fun a d =>
  if a = S0.1.2.1 ∧ d = 0 then 1 else if a = S0.1.2.2 ∧ d = 1 then 1 else 0

theorem D_unitV (S0 : Tri n) : D S0 (unitV S0) = 1 := by
  obtain ⟨⟨i, j, k⟩, hij, hjk⟩ := S0
  have hne1 : i ≠ j := ne_of_lt hij
  have hne2 : j ≠ k := ne_of_lt hjk
  have hne3 : i ≠ k := ne_of_lt (lt_trans hij hjk)
  rw [D_eq]
  simp [unitV, hne1, hne2, hne3, hne2.symm]

/-- The bound at every configuration, for any nonempty family of triples. -/
theorem rank_le_every (P : Config n) (T : Finset (Tri n)) (hT : T.Nonempty) (X : Config n) :
    ((tieMatrix P X T).rank : ℤ) ≤ 2 * (nT T : ℤ) - 5 := by
  classical
  obtain ⟨S0, hS0⟩ := hT
  let V := unitV S0
  have hDV : D S0 V = 1 := D_unitV S0
  set A := tieMatrix P X T with hA
  -- 1. independent rows
  obtain ⟨κ, a, ha, hsp, hli⟩ : ∃ (κ : Type) (a : κ → T), Function.Injective a ∧
      Submodule.span ℝ (Set.range (A.row ∘ a)) = Submodule.span ℝ (Set.range A.row) ∧
      LinearIndependent ℝ (A.row ∘ a) := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hr : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli]
  let Sel : Matrix κ T ℝ := Matrix.of fun k S => if a k = S then 1 else 0
  let R : ℝ → Matrix κ (Fin n × Fin 2) ℝ := fun ε => Sel * tieMatrix P (X + ε • V) T
  let f : ℝ → ℝ := fun ε => (R ε * (R ε)ᵀ).det
  have hR0 : ∀ k, R 0 k = A (a k) := by
    intro k
    funext j
    simp [R, Sel, A, Matrix.mul_apply]
  -- 2. det G(0) ≠ 0
  have hf0 : f 0 ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hw : (v ᵥ* R 0) ⬝ᵥ (v ᵥ* R 0) = 0 := by
      have := congrArg (fun w => v ⬝ᵥ w) hGv
      simp only [dotProduct_zero] at this
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose] at this
      exact this
    have hw0 : v ᵥ* R 0 = 0 := dotProduct_self_eq_zero.mp hw
    have hsum : ∑ k, v k • (A.row ∘ a) k = 0 := by
      rw [← hw0]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
        Matrix.vecMul, dotProduct, hR0]
      rfl
    have := (Fintype.linearIndependent_iff.mp hli) v hsum
    exact hv (funext this)
  -- 3. continuity
  have hcont : Continuous f := by
    have hR : Continuous R := continuous_const.matrix_mul (continuous_tie P X V T)
    exact (hR.matrix_mul hR.matrix_transpose).matrix_det
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_ne hf0)
  -- 4. the quadratic
  set c := D S0 X
  set g := ∑ ac : Fin n × Fin 2, gradD S0 X ac * V ac.1 ac.2
  have hq : ∀ ε : ℝ, D S0 (X + ε • V) = c + ε * g + ε ^ 2 := by
    intro ε
    rw [D_expand, hDV, mul_one]
  have key : ∀ x y : ℝ, x ≠ y → c + x * g + x ^ 2 = 0 → c + y * g + y ^ 2 = 0 → g + x + y = 0 := by
    intro x y hxy hx hy
    have h : (x - y) * (g + x + y) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
  obtain ⟨ε, hεδ, hεq⟩ : ∃ ε : ℝ, dist ε 0 < δ ∧ D S0 (X + ε • V) ≠ 0 := by
    have d2 : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (show (0:ℝ) < δ / 2 by linarith)]; linarith
    have d3 : dist (δ / 3) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (show (0:ℝ) < δ / 3 by linarith)]; linarith
    have d4 : dist (δ / 4) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (show (0:ℝ) < δ / 4 by linarith)]; linarith
    by_contra hcon
    have hcon' : ∀ ε : ℝ, dist ε 0 < δ → D S0 (X + ε • V) = 0 := fun ε hε => by
      by_contra hne
      exact hcon ⟨ε, hε, hne⟩
    have q2 := hcon' _ d2
    have q3 := hcon' _ d3
    have q4 := hcon' _ d4
    rw [hq] at q2
    rw [hq] at q3
    rw [hq] at q4
    have e1 := key _ _ (by intro h; linarith) q2 q3
    have e2 := key _ _ (by intro h; linarith) q2 q4
    linarith
  -- 5. compare ranks at X + εV
  have hfε : f ε ≠ 0 := hball hεδ
  have hunit : IsUnit (R ε * (R ε)ᵀ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hfε)
  have h1 : (R ε * (R ε)ᵀ).rank = Fintype.card κ := Matrix.rank_of_isUnit _ hunit
  have h2 : (R ε * (R ε)ᵀ).rank ≤ (R ε).rank := Matrix.rank_mul_le_left _ _
  have h3 : (R ε).rank ≤ (tieMatrix P (X + ε • V) T).rank := Matrix.rank_mul_le_right _ _
  have h4 := rank_le_of_tri P (X + ε • V) T hS0 hεq
  rw [hr]
  omega

theorem maxwell_bound_proof (P : Config n) (T : Finset (Tri n)) (hspan : spans P T) :
    (∀ X : Config n, ((tieMatrix P X T).rank : ℤ) ≤ 2 * (nT T : ℤ) - 5) ∧
    (T.card : ℤ) - (2 * (nT T : ℤ) - 5) ≤ sint P T := by
  have hT : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h := hspan
    simp only [spans, covered, Finset.biUnion_empty, Finset.coe_empty, Set.image_empty,
      AffineSubspace.span_empty] at h
    exact AffineSubspace.bot_ne_top _ _ _ h
  have hb := fun X => rank_le_every P T hT X
  refine ⟨hb, ?_⟩
  have := hb P
  unfold sint
  omega

/-- The proof has exactly the pinned statement's type. -/
example : (type_of% @maxwell_bound_proof) = (type_of% @maxwell_bound) := rfl

end StressBound
