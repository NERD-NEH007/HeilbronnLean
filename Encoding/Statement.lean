import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
Algebra behind the lattice construction for the complex triangle problem: four columns whose determinants combine to the cube
of a normalized Vandermonde product, a test that detects a repetition in two labels at once, and the choice of labels.
-/
namespace Encoding

variable {K : Type*} [Field K]

/-- Determinant of the matrix with columns `u v w`. -/
def det3 (u v w : Fin 3 → K) : K := (Matrix.of fun i j => ![u, v, w] j i).det

def colA (z : K) : Fin 3 → K := ![1, -(z⁻¹) ^ 3 - (z⁻¹) ^ 2, z ^ 3 + 6 * z ^ 2]
def colB (z : K) : Fin 3 → K := ![1, -15 * z, z⁻¹]
def colC (z : K) : Fin 3 → K := ![-(z⁻¹) ^ 3, 6 * z ^ 2, 15 * z + 30]
def colD (z : K) : Fin 3 → K := ![z ^ 3, (z⁻¹) ^ 2, z⁻¹ + 1 / 3]

/-- The normalized Vandermonde product of three labels. -/
def nv (z : Fin 3 → K) : K := (z 1 - z 0) * (z 2 - z 0) * (z 2 - z 1) / (z 0 * z 1 * z 2)

/-- Two of the three labels agree. -/
def Repeats (z : Fin 3 → K) : Prop := z 0 = z 1 ∨ z 0 = z 2 ∨ z 1 = z 2

/-! ### G1: the encoding identity -/

theorem encoding (h30 : (30 : K) ≠ 0) (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) :
    det3 (colA (z 0)) (colA (z 1)) (colA (z 2)) + det3 (colB (z 0)) (colB (z 1)) (colB (z 2))
      - det3 (colC (z 0)) (colC (z 1)) (colC (z 2)) / 30 - 3 * det3 (colD (z 0)) (colD (z 1)) (colD (z 2)) = nv z ^ 3 := by
  sorry

/-! ### G2: one equation detects two repetitions -/

theorem both_repeat_iff (l : K) (hl : ∀ t : K, t ^ 3 ≠ l) (x y : Fin 3 → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    nv x ^ 3 + l * nv y ^ 3 = 0 ↔ Repeats x ∧ Repeats y := by sorry

theorem exists_noncube [Fintype K] (h : Fintype.card K % 3 = 1) : ∃ l : K, ∀ t : K, t ^ 3 ≠ l := by sorry

/-! ### G3: labels on which the four column ratios are injective -/

theorem exists_labels [Fintype K] (h30 : (30 : K) ≠ 0) :
    ∃ S : Finset K, (∀ z ∈ S, z ≠ 0) ∧ Fintype.card K ≤ 14 * S.card + 1 ∧
      Set.InjOn (fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2) S ∧ Set.InjOn (fun z : K => -15 * z) S ∧
      Set.InjOn (fun z : K => -6 * z ^ 5) S ∧ Set.InjOn (fun z : K => (z⁻¹) ^ 5) S := by sorry

/-! ### G4: the fields used, `ℤ[i]` modulo a rational prime `r ≡ 7 (mod 12)` -/

theorem gaussian_quotient (r : ℕ) (hr : r.Prime) (h : r % 12 = 7) :
    (Ideal.span {(r : GaussianInt)}).IsMaximal ∧ Nat.card (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) = r ^ 2 ∧
      r ^ 2 % 3 = 1 ∧ (30 : GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) ≠ 0 := by sorry

/-! ### G5: a small representative is unique -/

theorem small_representative (L : ℕ) (hL : 0 < L) (s t : GaussianInt) (hs : 16 * s.norm < (L : ℤ) ^ 2)
    (ht : 4 * t.norm ≤ (L : ℤ) ^ 2) (hd : (L : GaussianInt) ∣ t - s) : t = s := by sorry

end Encoding
