/-
StressBound/Proof21.lean: proof of Theorem 2.1 (identity stresses), `identity_stresses_proof`, against the pinned
`StressBound.identity_stresses` (StressBound/Statement.lean).

Route (paper §2.2, proof of Theorem 2.1):
1. `sum_edge`: summing F against the oriented edge [a,b] gives F(a,b) - F(b,a).
2. `two_D`: with W(e) = x_{e1} y_{e2} - x_{e2} y_{e1} (the wedge p_a ∧ p_b), 2 D_S = ∑_e ∂S(e) W(e).
3. `cycle_sum_D`: for z ∈ Z_2, ∑_S z_S D_S(Y) = 0 at EVERY configuration Y.
4. `cycle_sum_grad`: then ∑_S z_S ∇D_S(P) = 0, read off from `D_expand` (StressBound/StatementChecks.lean) at Y = P + V.
5. sigma_S² = 1 when D_S(P) ≠ 0, so μ = (z_S sigma_S) is a self-stress; the map is injective; Σ μ_S sigma_S D_S = 0.
6. s_int ≥ b_2: z ↦ (z_S sigma_S) is an injective linear map carrying Z_2 into the self-stresses, and
   dim(self-stresses) = |T| - rank A_T (rank-nullity for the transpose).
-/
import StressBound.StatementChecks

namespace StressBound

open Matrix

variable {n : ℕ}

/-- The wedge `p_a ∧ p_b` of the configuration `Y`, on an ordered pair `e = (a, b)`. -/
def W (Y : Config n) (e : Fin n × Fin n) : ℝ := Y e.1 0 * Y e.2 1 - Y e.2 0 * Y e.1 1

theorem sum_edge (a b : Fin n) (F : Fin n × Fin n → ℝ) :
    ∑ e, edge a b e * F e = F (a, b) - F (b, a) := by
  simp only [edge, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem two_D (T : Finset (Tri n)) (S : T) (Y : Config n) :
    2 * D S.1 Y = ∑ e, bdry T S e * W Y e := by
  simp only [bdry, Matrix.of_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_edge]
  simp only [W, D_eq]
  ring

theorem vecMul_bdry_eq_zero {T : Finset (Tri n)} {z : T → ℝ} (hz : z ∈ Z2 T) (e : Fin n × Fin n) :
    ∑ S, z S * bdry T S e = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hz) e
  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using h

theorem cycle_sum_D {T : Finset (Tri n)} {z : T → ℝ} (hz : z ∈ Z2 T) (Y : Config n) :
    ∑ S, z S * D S.1 Y = 0 := by
  have h2 : 2 * ∑ S, z S * D S.1 Y = ∑ e, (∑ S, z S * bdry T S e) * W Y e := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show 2 * (z S * D S.1 Y) = z S * (2 * D S.1 Y) by ring, two_D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [vecMul_bdry_eq_zero hz, zero_mul, Finset.sum_const_zero] at h2
  linarith

theorem cycle_sum_grad {T : Finset (Tri n)} {z : T → ℝ} (hz : z ∈ Z2 T) (P : Config n) (ac : Fin n × Fin 2) :
    ∑ S, z S * gradD S.1 P ac = 0 := by
  set V : Config n := fun a c => if (a, c) = ac then 1 else 0 with hV
  have hsum : ∀ S : T, ∑ ac' : Fin n × Fin 2, gradD S.1 P ac' * V ac'.1 ac'.2 = gradD S.1 P ac := by
    intro S
    simp only [hV, Prod.mk.eta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hexp := cycle_sum_D hz (P + (1 : ℝ) • V)
  simp only [D_expand, one_mul, one_pow, mul_add, Finset.sum_add_distrib, cycle_sum_D hz P, cycle_sum_D hz V,
    hsum, zero_add, add_zero] at hexp
  exact hexp

theorem sigma_sq {P : Config n} {S : Tri n} (h : D S P ≠ 0) : sigma P S * sigma P S = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero _ h with h1 | h1 <;> simp [sigma, h1]

theorem sigma_ne_zero {P : Config n} {S : Tri n} (h : D S P ≠ 0) : sigma P S ≠ 0 := by
  intro h0
  have := sigma_sq h
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-- `z ↦ (z_S σ_S)_S`, as a linear map. -/
noncomputable def sgnMul (P : Config n) (T : Finset (Tri n)) : (T → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun z S := z S * sigma P S.1
  map_add' a b := by funext S; simp [add_mul]
  map_smul' c a := by funext S; simp [mul_assoc]

theorem finrank_selfStresses (P : Config n) (T : Finset (Tri n)) :
    Module.finrank ℝ (selfStresses P T) + (tieMatrix P P T).rank = T.card := by
  have hlin : Matrix.vecMulLinear (tieMatrix P P T) = (tieMatrix P P T)ᵀ.mulVecLin := by
    ext x : 1
    simp
  have h := LinearMap.finrank_range_add_finrank_ker ((tieMatrix P P T)ᵀ.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  rw [selfStresses, hlin, ← Matrix.rank_transpose (tieMatrix P P T)]
  unfold Matrix.rank
  omega

theorem identity_stresses_proof (P : Config n) (T : Finset (Tri n)) (hP : ∀ S ∈ T, D S P ≠ 0) :
    (∀ z ∈ Z2 T, (fun S : T => z S * sigma P S.1) ∈ selfStresses P T) ∧
    Set.InjOn (fun z : T → ℝ => fun S : T => z S * sigma P S.1) (Z2 T : Set (T → ℝ)) ∧
    (∀ z ∈ Z2 T, ∑ S : T, (z S * sigma P S.1) * sigma P S.1 * D S.1 P = 0) ∧
    ((b2 T : ℕ) : ℤ) ≤ sint P T := by
  have hsq : ∀ S : T, sigma P S.1 * sigma P S.1 = 1 := fun S => sigma_sq (hP S.1 S.2)
  have hmem : ∀ z ∈ Z2 T, (fun S : T => z S * sigma P S.1) ∈ selfStresses P T := by
    intro z hz
    refine LinearMap.mem_ker.mpr (funext fun ac => ?_)
    have h := cycle_sum_grad hz P ac
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, tieMatrix, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun S _ => ?_
    calc z S * sigma P S.1 * (sigma P S.1 * gradD S.1 P ac)
        = z S * (sigma P S.1 * sigma P S.1) * gradD S.1 P ac := by ring
      _ = z S * gradD S.1 P ac := by rw [hsq S, mul_one]
  have hinj : Function.Injective (sgnMul P T) := by
    intro a b hab
    funext S
    have h := congrFun hab S
    simp only [sgnMul, LinearMap.coe_mk, AddHom.coe_mk] at h
    exact mul_right_cancel₀ (sigma_ne_zero (hP S.1 S.2)) h
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    exact hinj hab
  · intro z hz
    have h0 := cycle_sum_D hz P
    rw [← h0]
    refine Finset.sum_congr rfl fun S _ => ?_
    calc z S * sigma P S.1 * sigma P S.1 * D S.1 P
        = z S * (sigma P S.1 * sigma P S.1) * D S.1 P := by ring
      _ = z S * D S.1 P := by rw [hsq S, mul_one]
  · have hle : (Z2 T).map (sgnMul P T) ≤ selfStresses P T := by
      rintro _ ⟨z, hz, rfl⟩
      exact hmem z hz
    have heq : Module.finrank ℝ (Z2 T) = Module.finrank ℝ ((Z2 T).map (sgnMul P T)) :=
      (Submodule.equivMapOfInjective (sgnMul P T) hinj (Z2 T)).finrank_eq
    have hmono := Submodule.finrank_mono hle
    have hrank := finrank_selfStresses P T
    unfold sint b2
    omega

/-- The proof has exactly the pinned statement's type. -/
example : (type_of% @identity_stresses_proof) = (type_of% @identity_stresses) := rfl

end StressBound
