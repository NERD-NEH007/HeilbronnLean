import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
The normalization step of Proposition 2.1 (complex Heilbronn paper, v1.1): for a `3 × n` complex matrix `U` of rank
three, `F = S U` with `S` a Hermitian square root of `(U Uᴴ)⁻¹` is a Parseval frame, and every squared `3 × 3` minor of
`F` is the squared minor of `U` divided by `det (U Uᴴ)`. The statements allow any Hermitian square root; the paper's
`(U Uᴴ)^(-1/2)` is the positive definite one, whose existence is `exists_sqrt`.
-/
namespace Normalization
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The Gram determinant of a rank-three `U` is a positive real number. -/
theorem det_gram_pos (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ g : ℝ, 0 < g ∧ (U * Uᴴ).det = (g : ℂ) := by sorry

/-- `(U Uᴴ)⁻¹` has a positive definite square root. -/
theorem exists_sqrt (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosDef ∧ S * S = (U * Uᴴ)⁻¹ := by sorry

/-- With any Hermitian square root `S` of `(U Uᴴ)⁻¹`, the matrix `S U` is a Parseval frame. -/
theorem parseval (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) : (S * U) * (S * U)ᴴ = 1 := by sorry

/-- With any Hermitian square root `S` of `(U Uᴴ)⁻¹`, every squared minor of `S U` is the squared minor of `U`
divided by `det (U Uᴴ)`. -/
theorem minor_sq (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) (c : Fin 3 ↪o Fin n) :
    ‖((S * U).submatrix id c).det‖ ^ 2 = ‖(U.submatrix id c).det‖ ^ 2 / ‖(U * Uᴴ).det‖ := by sorry

end Normalization
