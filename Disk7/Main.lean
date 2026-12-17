/-
Disk7/Main.lean: the regular heptagon `W` lies in the unit disk and has least triangle area
alpha7 = 2 S 1 ^ 2 S 2 = 2 sin(2 pi/7) sin^2(pi/7).

* Upper bound: the ear triple (0, 1, 2) has gaps (1, 1, 5) and area 2 S 1 S 1 S 5 = alpha7.
* Lower bound, every one of the 35 triples, with no case table: gaps a + b + c = 7, every factor is at least
  S 1 and one gap lies in [2, 5], so that factor is at least S 2 (`S_prod_lower`).
-/
import Disk7.Area
import Disk7.Statement

namespace Disk7
open Real

theorem W_eq (m : Fin 7) : W m = P m := rfl

theorem inDisk_W : InDisk W := fun m => P_inDisk m

/-- Every one of the 35 triples has area at least `alpha7 = 2 (S 1 S 1 S 2)`. -/
theorem tri_lower (t : Fin 7 × Fin 7 × Fin 7) (ht : t ∈ F9.triples 7) :
    2 * (S 1 * S 1 * S 2) ≤ |F9.sig (W t.1) (W t.2.1) (W t.2.2)| / 2 := by
  obtain ⟨i, j, k⟩ := t
  simp only [F9.triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨hij, hjk⟩ := ht
  have hij' : (i : ℕ) < j := hij
  have hjk' : (j : ℕ) < k := hjk
  have hk : (k : ℕ) < 7 := k.isLt
  rw [W_eq, W_eq, W_eq, sig_vertex hij' hjk' hk]
  have hp := S_prod_lower (a := (j : ℕ) - i) (b := (k : ℕ) - j) (c := 7 - ((k : ℕ) - i))
    (by omega) (by omega) (by omega) (by omega)
  have h0 : 0 < S 1 * S 1 * S 2 := by have := S_one_pos; have := S_two_pos; positivity
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

theorem alpha_eq : 2 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) ^ 2 = 2 * (S 1 * S 1 * S 2) := by
  unfold S
  rw [show ((1 : ℕ) : ℝ) * π / 7 = π / 7 by push_cast; ring,
    show ((2 : ℕ) : ℝ) * π / 7 = 2 * π / 7 by push_cast; ring]
  ring

theorem leastArea_W : leastArea W = 2 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) ^ 2 := by
  rw [alpha_eq]
  apply le_antisymm
  · have hmem : ((0 : Fin 7), (1 : Fin 7), (2 : Fin 7)) ∈ F9.triples 7 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    refine (Finset.inf'_le _ hmem).trans (le_of_eq ?_)
    show |F9.sig (P 0) (P 1) (P 2)| / 2 = _
    rw [sig_ear]
    have h1 := S_one_pos
    have h2 := S_two_pos
    rw [abs_of_pos (by positivity)]
    ring
  · exact Finset.le_inf' _ _ tri_lower

theorem disk_seven_attained_proof :
    InDisk W ∧ leastArea W = 2 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) ^ 2 :=
  ⟨inDisk_W, leastArea_W⟩

end Disk7
