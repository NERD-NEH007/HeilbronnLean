/-
Normalization/Proof.lean: proofs for the theorems pinned in `Normalization/Statement.lean`.

The Gram matrix `U Uᴴ` of a `3 × n` matrix of rank three is positive semidefinite and invertible, hence positive definite.
Its inverse has a positive definite square root by the functional calculus, and the two identities are matrix algebra.
-/
import Normalization.Statement
import Mathlib.Analysis.Matrix.Order

namespace Normalization.Proof
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-! ### A1: the Gram matrix is positive definite -/

/-- A square matrix of full rank is invertible. -/
theorem isUnit_of_rank {A : Matrix (Fin 3) (Fin 3) ℂ} (h : A.rank = 3) : IsUnit A := by
  rw [← mulVec_surjective_iff_isUnit]
  have h1 : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h]
    simp
  intro v
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 h1 v
  exact ⟨w, by simpa using hw⟩

theorem gram_posDef (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) : (U * Uᴴ).PosDef :=
  (posSemidef_self_mul_conjTranspose U).posDef_iff_isUnit.2
    (isUnit_of_rank (by rw [rank_self_mul_conjTranspose, hU]))

theorem det_gram_pos (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ g : ℝ, 0 < g ∧ (U * Uᴴ).det = (g : ℂ) := by
  have h := Complex.pos_iff.1 (gram_posDef U hU).det_pos
  exact ⟨(U * Uᴴ).det.re, h.1, Complex.ext (by simp) (by simpa using h.2.symm)⟩

theorem isUnit_det_gram (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) : IsUnit (U * Uᴴ).det :=
  (isUnit_iff_isUnit_det _).1 (gram_posDef U hU).isUnit

/-! ### A2: the positive definite square root -/

section
open scoped MatrixOrder

theorem exists_sqrt (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosDef ∧ S * S = (U * Uᴴ)⁻¹ := by
  have hG : ((U * Uᴴ)⁻¹).PosDef := (gram_posDef U hU).inv
  have h0 : 0 ≤ (U * Uᴴ)⁻¹ := hG.posSemidef.nonneg
  have hS : CFC.sqrt (U * Uᴴ)⁻¹ * CFC.sqrt (U * Uᴴ)⁻¹ = (U * Uᴴ)⁻¹ := CFC.sqrt_mul_sqrt_self _ h0
  refine ⟨CFC.sqrt (U * Uᴴ)⁻¹, ?_, hS⟩
  exact (CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.2 ((CFC.isUnit_sqrt_iff _ h0).2 hG.isUnit)

/-- The square root of `exists_sqrt` is unique, so it is the paper's `(U Uᴴ)^(-1/2)`. No hypothesis on `U` is needed. -/
theorem sqrt_unique (U : Matrix (Fin 3) (Fin n) ℂ) {S T : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosDef) (hT : T.PosDef)
    (hSS : S * S = (U * Uᴴ)⁻¹) (hTT : T * T = (U * Uᴴ)⁻¹) : S = T :=
  (CFC.sqrt_unique hSS hS.posSemidef.nonneg).symm.trans (CFC.sqrt_unique hTT hT.posSemidef.nonneg)

end

/-! ### A3: the Parseval identity -/

theorem parseval (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) : (S * U) * (S * U)ᴴ = 1 := by
  have h1 : (S * S) * (U * Uᴴ) = 1 := by rw [hSS, nonsing_inv_mul _ (isUnit_det_gram U hU)]
  rw [Matrix.mul_assoc] at h1
  have h2 : (S * (U * Uᴴ)) * S = 1 := mul_eq_one_comm.1 h1
  rw [conjTranspose_mul, hS]
  simpa only [Matrix.mul_assoc] using h2

/-! ### A4: the squared minors -/

theorem submatrix_mul_id (S : Matrix (Fin 3) (Fin 3) ℂ) (U : Matrix (Fin 3) (Fin n) ℂ) (c : Fin 3 → Fin n) :
    (S * U).submatrix id c = S * U.submatrix id c := by
  ext i j
  simp [Matrix.mul_apply]

/-- The minor identity needs neither the rank nor `Sᴴ = S`: if the Gram matrix is singular, its `Matrix.inv` is `0`, so
`det S = 0`, and the right side is a division by zero, which is `0` as well. -/
theorem minor_sq_general (U : Matrix (Fin 3) (Fin n) ℂ) (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hSS : S * S = (U * Uᴴ)⁻¹) (c : Fin 3 → Fin n) :
    ‖((S * U).submatrix id c).det‖ ^ 2 = ‖(U.submatrix id c).det‖ ^ 2 / ‖(U * Uᴴ).det‖ := by
  have h1 : ‖S.det‖ ^ 2 = ‖(U * Uᴴ).det‖⁻¹ := by
    rw [← norm_pow, pow_two, ← det_mul, hSS, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
  rw [submatrix_mul_id, det_mul, norm_mul, mul_pow, h1, div_eq_inv_mul]

theorem minor_sq (U : Matrix (Fin 3) (Fin n) ℂ) (_hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (_hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) (c : Fin 3 ↪o Fin n) :
    ‖((S * U).submatrix id c).det‖ ^ 2 = ‖(U.submatrix id c).det‖ ^ 2 / ‖(U * Uᴴ).det‖ :=
  minor_sq_general U S hSS c

end Normalization.Proof
