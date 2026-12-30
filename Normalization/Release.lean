/-
Normalization/Release.lean: every pinned theorem of `Normalization/Statement.lean`, restated word for word and proved in
`Normalization/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.
-/
import Normalization.Proof

namespace Normalization.Release
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

theorem det_gram_pos (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ g : ℝ, 0 < g ∧ (U * Uᴴ).det = (g : ℂ) :=
  Normalization.Proof.det_gram_pos U hU

theorem exists_sqrt (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosDef ∧ S * S = (U * Uᴴ)⁻¹ :=
  Normalization.Proof.exists_sqrt U hU

theorem parseval (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) : (S * U) * (S * U)ᴴ = 1 :=
  Normalization.Proof.parseval U hU S hS hSS

theorem minor_sq (U : Matrix (Fin 3) (Fin n) ℂ) (hU : U.rank = 3) (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᴴ = S)
    (hSS : S * S = (U * Uᴴ)⁻¹) (c : Fin 3 ↪o Fin n) :
    ‖((S * U).submatrix id c).det‖ ^ 2 = ‖(U.submatrix id c).det‖ ^ 2 / ‖(U * Uᴴ).det‖ :=
  Normalization.Proof.minor_sq U hU S hS hSS c

example : type_of% @Normalization.Release.det_gram_pos = type_of% @Normalization.det_gram_pos := rfl
example : type_of% @Normalization.Release.exists_sqrt = type_of% @Normalization.exists_sqrt := rfl
example : type_of% @Normalization.Release.parseval = type_of% @Normalization.parseval := rfl
example : type_of% @Normalization.Release.minor_sq = type_of% @Normalization.minor_sq := rfl

end Normalization.Release
