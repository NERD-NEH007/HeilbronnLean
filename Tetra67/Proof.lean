/-
Tetra67/Proof.lean: proof of the attainment statements of `Tetra67/Statement.lean`.

All checks are exact rational arithmetic decided by the kernel (`decide +kernel`, no `native_decide`):
* `sdetQ` is the rational 3 × 3 determinant, written as the cofactor expansion `Matrix.det_fin_three`;
  `sdet_cast` shows that the real `sdet` of cast points is the cast of `sdetQ`.
* `six_all`, `seven_all`: all C(6,4) = 15 and C(7,4) = 35 volumes are ≥ 7/405 resp. 7/648 (ordinary volume);
  `six_tie`, `seven_tie`: the four-subset 0123 attains the value.
* `volT_eq`: vol(T) = 1/6, so 7/405 = (14/135) · vol(T) and 7/648 = (7/108) · vol(T).
* Membership: each point has barycentric coordinates 1 - x - y - z, x, y, z ≥ 0 (`mem_T`).
-/
import Tetra67.Statement
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Tetra67
open Matrix

/-- The rational signed determinant with rows b - a, c - a, d - a (cofactor expansion of `det_fin_three`). -/
def sdetQ (a b c d : Fin 3 → ℚ) : ℚ :=
  (b 0 - a 0) * (c 1 - a 1) * (d 2 - a 2) - (b 0 - a 0) * (c 2 - a 2) * (d 1 - a 1)
    - (b 1 - a 1) * (c 0 - a 0) * (d 2 - a 2) + (b 1 - a 1) * (c 2 - a 2) * (d 0 - a 0)
    + (b 2 - a 2) * (c 0 - a 0) * (d 1 - a 1) - (b 2 - a 2) * (c 1 - a 1) * (d 0 - a 0)

/-- The rational volume. -/
def volQ (a b c d : Fin 3 → ℚ) : ℚ := |sdetQ a b c d| / 6

/-- Casting points to ℝ³ commutes with the determinant. -/
theorem sdet_cast (a b c d : Fin 3 → ℚ) :
    sdet (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) (fun j => (c j : ℝ)) (fun j => (d j : ℝ)) =
      ((sdetQ a b c d : ℚ) : ℝ) := by
  simp [sdet, sdetQ, Matrix.det_fin_three]

/-- Casting points to ℝ³ commutes with the volume. -/
theorem vol_cast (a b c d : Fin 3 → ℚ) :
    vol (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) (fun j => (c j : ℝ)) (fun j => (d j : ℝ)) =
      ((volQ a b c d : ℚ) : ℝ) := by
  rw [vol, sdet_cast, volQ]
  push_cast
  rfl

/-- vol(T) = 1/6. -/
theorem volT_eq : volT = 1 / 6 := by
  simp [volT, vol, sdet, T, Matrix.det_fin_three]

/-- A point with nonnegative barycentric coordinates lies in T. -/
theorem mem_T (p : Fin 3 → ℚ) (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1) (h2 : 0 ≤ p 2) (hs : p 0 + p 1 + p 2 ≤ 1) :
    (fun j => (p j : ℝ)) ∈ convexHull ℝ (Set.range T) := by
  let w : Fin 4 → ℝ := ![1 - ((p 0 : ℝ) + p 1 + p 2), p 0, p 1, p 2]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    have h0' : (0 : ℝ) ≤ p 0 := by exact_mod_cast h0
    have h1' : (0 : ℝ) ≤ p 1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ p 2 := by exact_mod_cast h2
    have hs' : (p 0 : ℝ) + p 1 + p 2 ≤ 1 := by exact_mod_cast hs
    intro i _
    fin_cases i <;> simp [w] <;> linarith
  have h1w : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    simp [w, Fin.sum_univ_four]
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)), T i ∈ convexHull ℝ (Set.range T) :=
    fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hmem := (convex_convexHull ℝ (Set.range T)).sum_mem hw h1w hz
  convert hmem using 1
  funext j
  fin_cases j <;> simp [w, T, Fin.sum_univ_four]

/-- All 15 volumes of the six points are ≥ 7/405 (exact rational check). -/
theorem six_all : ∀ i j k l : Fin 6, i < j → j < k → k < l →
    (7 / 405 : ℚ) ≤ volQ (P6q i) (P6q j) (P6q k) (P6q l) := by
  decide +kernel

/-- The four-subset 0123 of the six points has volume 7/405. -/
theorem six_tie : volQ (P6q 0) (P6q 1) (P6q 2) (P6q 3) = 7 / 405 := by
  decide +kernel

/-- All 35 volumes of the seven points are ≥ 7/648 (exact rational check). -/
theorem seven_all : ∀ i j k l : Fin 7, i < j → j < k → k < l →
    (7 / 648 : ℚ) ≤ volQ (P7q i) (P7q j) (P7q k) (P7q l) := by
  decide +kernel

/-- The four-subset 0123 of the seven points has volume 7/648. -/
theorem seven_tie : volQ (P7q 0) (P7q 1) (P7q 2) (P7q 3) = 7 / 648 := by
  decide +kernel

/-- Barycentric coordinates of the six points are nonnegative. -/
theorem six_bary : ∀ i : Fin 6,
    0 ≤ P6q i 0 ∧ 0 ≤ P6q i 1 ∧ 0 ≤ P6q i 2 ∧ P6q i 0 + P6q i 1 + P6q i 2 ≤ 1 := by
  decide +kernel

/-- Barycentric coordinates of the seven points are nonnegative. -/
theorem seven_bary : ∀ i : Fin 7,
    0 ≤ P7q i 0 ∧ 0 ≤ P7q i 1 ∧ 0 ≤ P7q i 2 ∧ P7q i 0 + P7q i 1 + P7q i 2 ≤ 1 := by
  decide +kernel

theorem P6_mem (i : Fin 6) : P6 i ∈ convexHull ℝ (Set.range T) := by
  obtain ⟨h0, h1, h2, hs⟩ := six_bary i
  exact mem_T (P6q i) h0 h1 h2 hs

theorem P7_mem (i : Fin 7) : P7 i ∈ convexHull ℝ (Set.range T) := by
  obtain ⟨h0, h1, h2, hs⟩ := seven_bary i
  exact mem_T (P7q i) h0 h1 h2 hs

theorem six_attainment_proof : six_attainment := by
  refine ⟨P6_mem, ?_, ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_⟩⟩
  · intro i j k l hij hjk hkl
    have h := six_all i j k l hij hjk hkl
    rw [volT_eq]
    change _ ≤ vol (fun j => ((P6q i j : ℚ) : ℝ)) (fun j' => ((P6q j j' : ℚ) : ℝ))
      (fun j' => ((P6q k j' : ℚ) : ℝ)) (fun j' => ((P6q l j' : ℚ) : ℝ))
    rw [vol_cast]
    have h' : ((7 / 405 : ℚ) : ℝ) ≤ ((volQ (P6q i) (P6q j) (P6q k) (P6q l) : ℚ) : ℝ) := by exact_mod_cast h
    have e : (14 / 135 * (1 / 6) : ℝ) = ((7 / 405 : ℚ) : ℝ) := by norm_num
    rw [e]
    exact h'
  · rw [volT_eq]
    change vol (fun j => ((P6q 0 j : ℚ) : ℝ)) (fun j => ((P6q 1 j : ℚ) : ℝ))
      (fun j => ((P6q 2 j : ℚ) : ℝ)) (fun j => ((P6q 3 j : ℚ) : ℝ)) = _
    rw [vol_cast, six_tie]
    norm_num

theorem seven_attainment_proof : seven_attainment := by
  refine ⟨P7_mem, ?_, ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_⟩⟩
  · intro i j k l hij hjk hkl
    have h := seven_all i j k l hij hjk hkl
    rw [volT_eq]
    change _ ≤ vol (fun j => ((P7q i j : ℚ) : ℝ)) (fun j' => ((P7q j j' : ℚ) : ℝ))
      (fun j' => ((P7q k j' : ℚ) : ℝ)) (fun j' => ((P7q l j' : ℚ) : ℝ))
    rw [vol_cast]
    have h' : ((7 / 648 : ℚ) : ℝ) ≤ ((volQ (P7q i) (P7q j) (P7q k) (P7q l) : ℚ) : ℝ) := by exact_mod_cast h
    have e : (7 / 108 * (1 / 6) : ℝ) = ((7 / 648 : ℚ) : ℝ) := by norm_num
    rw [e]
    exact h'
  · rw [volT_eq]
    change vol (fun j => ((P7q 0 j : ℚ) : ℝ)) (fun j => ((P7q 1 j : ℚ) : ℝ))
      (fun j => ((P7q 2 j : ℚ) : ℝ)) (fun j => ((P7q 3 j : ℚ) : ℝ)) = _
    rw [vol_cast, seven_tie]
    norm_num

theorem six_exists_proof : six_exists := ⟨P6, six_attainment_proof⟩

theorem seven_exists_proof : seven_exists := ⟨P7, seven_attainment_proof⟩

end Tetra67
