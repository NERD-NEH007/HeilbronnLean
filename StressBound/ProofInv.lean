/-
StressBound/ProofInv.lean: proof of Theorem 2.2, last clause (the self-stresses are invariant under affine maps),
`stresses_affine_invariant_proof`, against the pinned `StressBound.stresses_affine_invariant`.
`Real.sign_mul` is not at the pinned Mathlib, so `sign_mul'` is proved here by cases.

Route (paper §2.3, proof of Theorem 2.2, last sentence):
- `D_affine`: D_S(BX + c) = det B · D_S(X).
- `sigma_affine`: sigma_S(BX + c) = sign(det B) · sigma_S(X).
- `grad_affine`: for each point a, Bᵀ (∇_a D_S at BX + c) = det B · (∇_a D_S at X). It is proved separately on each
  of the three summands of `gradD`, so no case split on the labels is needed.
- `stress_of_affine`: a self-stress at BX + c is one at X (multiply by Bᵀ blockwise; det B · sign(det B) ≠ 0).
- Equality: apply this to B and to B⁻¹ (X = B⁻¹(BX + c) - B⁻¹c).
-/
import StressBound.Statement

namespace StressBound

open Matrix

variable {n : ℕ}

/-- The affine image `x ↦ B x + c` of a configuration. -/
def aff (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (X : Config n) : Config n := fun i => B *ᵥ X i + c

/-- One summand of `gradD`: the rotated difference of two points. -/
def rot (X : Config n) (u v : Fin n) (d : Fin 2) : ℝ := if d = 0 then X u 1 - X v 1 else X v 0 - X u 0

theorem gradD_eq_rot (S : Tri n) (X : Config n) (a : Fin n) (d : Fin 2) :
    gradD S X (a, d) = (if a = S.1.1 then rot X S.1.2.1 S.1.2.2 d else 0)
      + (if a = S.1.2.1 then rot X S.1.2.2 S.1.1 d else 0)
      + (if a = S.1.2.2 then rot X S.1.1 S.1.2.1 d else 0) := rfl

theorem rot_affine (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (X : Config n) (u v : Fin n) (c' : Fin 2) :
    ∑ d, B d c' * rot (aff B c X) u v d = B.det * rot X u v c' := by
  fin_cases c' <;>
    simp [rot, aff, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.det_fin_two] <;> ring

theorem ite_rot_affine (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (X : Config n) (u v : Fin n) (c' : Fin 2)
    (p : Prop) [Decidable p] :
    ∑ d, B d c' * (if p then rot (aff B c X) u v d else 0) = B.det * (if p then rot X u v c' else 0) := by
  split_ifs
  · exact rot_affine B c X u v c'
  · simp

theorem grad_affine (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (S : Tri n) (X : Config n) (a : Fin n)
    (c' : Fin 2) :
    ∑ d, B d c' * gradD S (aff B c X) (a, d) = B.det * gradD S X (a, c') := by
  simp only [gradD_eq_rot, mul_add, Finset.sum_add_distrib, ite_rot_affine]

theorem D_affine (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (S : Tri n) (X : Config n) :
    D S (aff B c X) = B.det * D S X := by
  simp only [D, aff]
  simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `Real.sign` is multiplicative (`Real.sign_mul` is not at the pinned Mathlib). -/
theorem sign_mul' (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx, Real.sign_of_neg hy]
      norm_num
    · simp [Real.sign_zero]
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx, Real.sign_of_pos hy]
      norm_num
  · simp [Real.sign_zero]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx, Real.sign_of_neg hy]
      norm_num
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]
      norm_num

theorem sigma_affine (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (S : Tri n) (X : Config n) :
    sigma (aff B c X) S = Real.sign B.det * sigma X S := by
  simp only [sigma, D_affine, sign_mul']

theorem sign_mul_self_ne_zero {r : ℝ} (h : r ≠ 0) : r * Real.sign r ≠ 0 := by
  rcases Real.sign_apply_eq_of_ne_zero _ h with h1 | h1 <;> simp [h1, h]

theorem stress_of_affine (P : Config n) (T : Finset (Tri n)) (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (hB : B.det ≠ 0) {μ : T → ℝ} (hμ : μ ∈ selfStresses (aff B c P) T) : μ ∈ selfStresses P T := by
  have h0 := LinearMap.mem_ker.mp hμ
  refine LinearMap.mem_ker.mpr (funext fun ac => ?_)
  obtain ⟨a, c'⟩ := ac
  have hY : ∀ d : Fin 2, ∑ S : T, μ S * (sigma (aff B c P) S.1 * gradD S.1 (aff B c P) (a, d)) = 0 := by
    intro d
    have := congrFun h0 (a, d)
    simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, tieMatrix, Matrix.of_apply] using this
  have key : (B.det * Real.sign B.det) *
      ∑ S : T, μ S * (sigma P S.1 * gradD S.1 P (a, c')) = 0 := by
    have hsum : ∑ d : Fin 2, B d c' *
        ∑ S : T, μ S * (sigma (aff B c P) S.1 * gradD S.1 (aff B c P) (a, d)) = 0 := by
      simp only [hY, mul_zero, Finset.sum_const_zero]
    rw [← hsum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hg := grad_affine B c S.1 P a c'
    calc B.det * Real.sign B.det * (μ S * (sigma P S.1 * gradD S.1 P (a, c')))
        = μ S * (Real.sign B.det * sigma P S.1) * (B.det * gradD S.1 P (a, c')) := by ring
      _ = μ S * sigma (aff B c P) S.1 * ∑ d, B d c' * gradD S.1 (aff B c P) (a, d) := by
          rw [hg, sigma_affine]
      _ = ∑ d, B d c' * (μ S * (sigma (aff B c P) S.1 * gradD S.1 (aff B c P) (a, d))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
  have hne := sign_mul_self_ne_zero hB
  have := (mul_eq_zero.mp key).resolve_left hne
  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, tieMatrix, Matrix.of_apply] using this

theorem aff_inv (P : Config n) (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (hB : B.det ≠ 0) :
    aff B⁻¹ (-(B⁻¹ *ᵥ c)) (aff B c P) = P := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  funext i
  simp only [aff, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hu, Matrix.one_mulVec,
    add_neg_cancel_right]

theorem stresses_affine_invariant_proof (P : Config n) (T : Finset (Tri n)) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin 2 → ℝ) (hB : B.det ≠ 0) :
    selfStresses (fun i => B *ᵥ P i + c) T = selfStresses P T := by
  have hBi : B⁻¹.det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det B (isUnit_iff_ne_zero.mpr hB)).ne_zero
  apply le_antisymm
  · intro μ hμ
    exact stress_of_affine P T B c hB hμ
  · intro μ hμ
    have h : μ ∈ selfStresses (aff B⁻¹ (-(B⁻¹ *ᵥ c)) (aff B c P)) T := by rwa [aff_inv P B c hB]
    exact stress_of_affine (aff B c P) T B⁻¹ (-(B⁻¹ *ᵥ c)) hBi h

/-- The proof has exactly the pinned statement's type. -/
example : (type_of% @stresses_affine_invariant_proof) = (type_of% @stresses_affine_invariant) := rfl

end StressBound
