/-
Disk8/Main.lean: the regular heptagon plus its center `W` lies in the unit disk and has least triangle area
alpha8 = S 1 / 2 = (1/2) sin(pi/7), where `S n = sin (n π / 7)` (Disk7/Trig.lean).

* Upper bound: the center triple (0, 3, 7) has vertices three steps apart, area |S 6| / 2 = S 1 / 2.
* Lower bound, every one of the 56 triples, with no case table:
  - two vertices and the center: area |S (2 d)| / 2 with 1 ≤ d ≤ 6, and |S (2 d)| ≥ S 1;
  - three vertices: area 2 S a S b S c ≥ 2 S 1 ^ 2 S 2 (Disk7.S_prod_lower) ≥ S 1 / 2, since 4 S 1 S 2 > 1.
  So the ears (2 S 1 ^ 2 S 2 ≈ 0.294) are not minimal; the center triples (≈ 0.217) are.
-/
import Disk7.Area
import Disk8.Statement

namespace Disk8
open Real Disk7

theorem W_of_lt (m : Fin 8) (h : (m : ℕ) < 7) : W m = P m := by
  simp [W, P, h.ne]

theorem W_of_eq (m : Fin 8) (h : (m : ℕ) = 7) : W m = (0, 0) := by
  simp [W, h]

theorem inDisk_W : InDisk W := by
  intro m
  by_cases h : (m : ℕ) = 7
  · rw [W_of_eq m h]; norm_num
  · rw [W_of_lt m (by omega)]
    exact P_inDisk m

/-- Every one of the 56 triples has area at least `S 1 / 2`. -/
theorem tri_lower (t : Fin 8 × Fin 8 × Fin 8) (ht : t ∈ F9.triples 8) :
    S 1 / 2 ≤ |F9.sig (W t.1) (W t.2.1) (W t.2.2)| / 2 := by
  obtain ⟨i, j, k⟩ := t
  simp only [F9.triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨hij, hjk⟩ := ht
  have hij' : (i : ℕ) < j := hij
  have hjk' : (j : ℕ) < k := hjk
  have hk : (k : ℕ) < 8 := k.isLt
  have h1 := S_one_pos
  have h2 := S_two_pos
  rw [W_of_lt i (by omega), W_of_lt j (by omega)]
  by_cases hk7 : (k : ℕ) = 7
  · rw [W_of_eq k hk7, sig_vertex_center hij']
    have hb := S_one_le_abs (n := 2 * ((j : ℕ) - i)) (by omega) (by omega) (by omega)
    linarith
  · rw [W_of_lt k (by omega), sig_vertex hij' hjk' (by omega)]
    have hp := S_prod_lower (a := (j : ℕ) - i) (b := (k : ℕ) - j) (c := 7 - ((k : ℕ) - i))
      (by omega) (by omega) (by omega) (by omega)
    have h4 := one_lt_four_S_one_S_two
    have h0 : 0 < S 1 * S 1 * S 2 := by positivity
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [mul_pos h1 (sub_pos.2 h4)]

theorem leastArea_W : leastArea W = 1 / 2 * Real.sin (Real.pi / 7) := by
  have hS : Real.sin (Real.pi / 7) = S 1 := by unfold S; congr 1; push_cast; ring
  rw [hS]
  apply le_antisymm
  · have hmem : ((0 : Fin 8), (3 : Fin 8), (7 : Fin 8)) ∈ F9.triples 8 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    refine (Finset.inf'_le _ hmem).trans (le_of_eq ?_)
    show |F9.sig (W 0) (W 3) (W 7)| / 2 = _
    rw [W_of_lt 0 (by decide), W_of_lt 3 (by decide), W_of_eq 7 (by decide)]
    have hc := sig_vertex_center (i := 0) (j := 3) (by norm_num)
    have h6 : S 6 = S 1 := by simpa using S_reflect 1 (by norm_num)
    norm_num at hc
    rw [show ((0 : Fin 8) : ℕ) = 0 from rfl, show ((3 : Fin 8) : ℕ) = 3 from rfl, hc, h6,
      abs_of_pos S_one_pos]
    ring
  · refine Finset.le_inf' _ _ fun t ht => ?_
    have := tri_lower t ht
    linarith

theorem disk_eight_attained_proof :
    InDisk W ∧ leastArea W = 1 / 2 * Real.sin (Real.pi / 7) :=
  ⟨inDisk_W, leastArea_W⟩

end Disk8
