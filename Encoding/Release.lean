/-
Encoding/Release.lean: every pinned theorem of `Encoding/Statement.lean`, restated word for word and proved in
`Encoding/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.
-/
import Encoding.Proof

namespace Encoding.Release
open Encoding

universe u

variable {K : Type*} [Field K]

theorem encoding (h30 : (30 : K) ≠ 0) (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) :
    det3 (colA (z 0)) (colA (z 1)) (colA (z 2)) + det3 (colB (z 0)) (colB (z 1)) (colB (z 2))
      - det3 (colC (z 0)) (colC (z 1)) (colC (z 2)) / 30 - 3 * det3 (colD (z 0)) (colD (z 1)) (colD (z 2)) = nv z ^ 3 :=
  Encoding.Proof.encoding h30 z hz

theorem both_repeat_iff (l : K) (hl : ∀ t : K, t ^ 3 ≠ l) (x y : Fin 3 → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    nv x ^ 3 + l * nv y ^ 3 = 0 ↔ Repeats x ∧ Repeats y :=
  Encoding.Proof.both_repeat_iff l hl x y hx hy

theorem exists_noncube [Fintype K] (h : Fintype.card K % 3 = 1) : ∃ l : K, ∀ t : K, t ^ 3 ≠ l :=
  Encoding.Proof.exists_noncube h

theorem exists_labels [Fintype K] (h30 : (30 : K) ≠ 0) :
    ∃ S : Finset K, (∀ z ∈ S, z ≠ 0) ∧ Fintype.card K ≤ 14 * S.card + 1 ∧
      Set.InjOn (fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2) S ∧ Set.InjOn (fun z : K => -15 * z) S ∧
      Set.InjOn (fun z : K => -6 * z ^ 5) S ∧ Set.InjOn (fun z : K => (z⁻¹) ^ 5) S :=
  Encoding.Proof.exists_labels h30

theorem gaussian_quotient (r : ℕ) (hr : r.Prime) (h : r % 12 = 7) :
    (Ideal.span {(r : GaussianInt)}).IsMaximal ∧ Nat.card (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) = r ^ 2 ∧
      r ^ 2 % 3 = 1 ∧ (30 : GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) ≠ 0 :=
  Encoding.Proof.gaussian_quotient r hr h

theorem small_representative (L : ℕ) (hL : 0 < L) (s t : GaussianInt) (hs : 16 * s.norm < (L : ℤ) ^ 2)
    (ht : 4 * t.norm ≤ (L : ℤ) ^ 2) (hd : (L : GaussianInt) ∣ t - s) : t = s :=
  Encoding.Proof.small_representative L hL s t hs ht hd

example : type_of% @Encoding.Release.encoding.{u} = type_of% @Encoding.encoding.{u} := rfl
example : type_of% @Encoding.Release.both_repeat_iff.{u} = type_of% @Encoding.both_repeat_iff.{u} := rfl
example : type_of% @Encoding.Release.exists_noncube.{u} = type_of% @Encoding.exists_noncube.{u} := rfl
example : type_of% @Encoding.Release.exists_labels.{u} = type_of% @Encoding.exists_labels.{u} := rfl
example : type_of% @Encoding.Release.gaussian_quotient = type_of% @Encoding.gaussian_quotient := rfl
example : type_of% @Encoding.Release.small_representative = type_of% @Encoding.small_representative := rfl

end Encoding.Release
