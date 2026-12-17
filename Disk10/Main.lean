/-
Disk10/Main.lean: the nonagon plus center `W` lies in the unit disk and has least triangle area
alpha10 = 2 S 1 ^ 2 S 2 = 2 sin^2(pi/9) sin(2 pi/9).

* Upper bound: the ear triple (0, 1, 2) has gaps (1, 1, 7) and area 2 S 1 S 1 S 7 = alpha10.
* Lower bound, every one of the 120 triples, with no case table:
  - three vertices with gaps a + b + c = 9: every factor is at least S 1, and one gap lies in [2, 7]
    (the gaps cannot all be 1 or 8), so that factor is at least S 2;
  - two vertices and the center: |S (2 d)| >= S 1 and 4 S 1 S 2 < 1, so area >= S 1 / 2 > alpha10.
-/
import Disk10.Area

namespace Disk10
open Real

theorem inDisk_W : InDisk W := by
  intro m
  by_cases h : (m : ℕ) = 9
  · rw [W_of_eq m h]; norm_num
  · rw [W_of_lt m (by omega)]
    simp only [P]
    rw [cos_sq_add_sin_sq]

theorem prod_lower {u v X Y Z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : u ≤ X) (hY : u ≤ Y)
    (hZ : v ≤ Z) : u * u * v ≤ X * Y * Z :=
  mul_le_mul (mul_le_mul hX hY hu (hu.trans hX)) hZ hv (mul_nonneg (hu.trans hX) (hu.trans hY))

theorem S_two_pos : 0 < S 2 := S_one_pos.trans_le (S_mono (by norm_num) (by norm_num))

/-- Every vertex triple: `S 1 * S 1 * S 2 ≤ S a * S b * S c` when `a, b, c ≥ 1` and `a + b + c = 9`. -/
theorem S_prod_lower {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a + b + c = 9) :
    S 1 * S 1 * S 2 ≤ S a * S b * S c := by
  have h1 := S_one_pos.le
  have h2 := S_two_pos.le
  have ga := S_ge_one ha (by omega)
  have gb := S_ge_one hb (by omega)
  have gc := S_ge_one hc (by omega)
  rcases (show (2 ≤ c ∧ c ≤ 7) ∨ (2 ≤ a ∧ a ≤ 7) ∨ (2 ≤ b ∧ b ≤ 7) by omega) with hc' | ha' | hb'
  · exact prod_lower h1 h2 ga gb (S_ge_two hc'.1 hc'.2)
  · have := prod_lower h1 h2 gb gc (S_ge_two ha'.1 ha'.2)
    linarith [show S a * S b * S c = S b * S c * S a by ring]
  · have := prod_lower h1 h2 gc ga (S_ge_two hb'.1 hb'.2)
    linarith [show S a * S b * S c = S c * S a * S b by ring]

/-- Every one of the 120 triples has area at least `alpha10 = 2 (S 1 S 1 S 2)`. -/
theorem tri_lower (t : Fin 10 × Fin 10 × Fin 10) (ht : t ∈ F9.triples 10) :
    2 * (S 1 * S 1 * S 2) ≤ |F9.sig (W t.1) (W t.2.1) (W t.2.2)| / 2 := by
  obtain ⟨i, j, k⟩ := t
  simp only [F9.triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨hij, hjk⟩ := ht
  have hij' : (i : ℕ) < j := hij
  have hjk' : (j : ℕ) < k := hjk
  have hk : (k : ℕ) < 10 := k.isLt
  have h1 := S_one_pos
  have h2 := S_two_pos
  rw [W_of_lt i (by omega), W_of_lt j (by omega)]
  by_cases hk9 : (k : ℕ) = 9
  · rw [W_of_eq k hk9, sig_vertex_center hij']
    have hb := S_one_le_abs (n := 2 * ((j : ℕ) - i)) (by omega) (by omega) (by omega)
    have h4 := four_S_one_S_two_lt
    nlinarith [mul_pos h1 (sub_pos.2 h4)]
  · rw [W_of_lt k (by omega), sig_vertex hij' hjk' (by omega)]
    have hp := S_prod_lower (a := (j : ℕ) - i) (b := (k : ℕ) - j) (c := 9 - ((k : ℕ) - i))
      (by omega) (by omega) (by omega) (by omega)
    have h0 : 0 < S 1 * S 1 * S 2 := by positivity
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem alpha_eq : 2 * Real.sin (Real.pi / 9) ^ 2 * Real.sin (2 * Real.pi / 9) = 2 * (S 1 * S 1 * S 2) := by
  unfold S
  rw [show ((1 : ℕ) : ℝ) * π / 9 = π / 9 by push_cast; ring,
    show ((2 : ℕ) : ℝ) * π / 9 = 2 * π / 9 by push_cast; ring]
  ring

theorem leastArea_W : leastArea W = 2 * Real.sin (Real.pi / 9) ^ 2 * Real.sin (2 * Real.pi / 9) := by
  rw [alpha_eq]
  apply le_antisymm
  · have hmem : ((0 : Fin 10), (1 : Fin 10), (2 : Fin 10)) ∈ F9.triples 10 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    refine (Finset.inf'_le _ hmem).trans (le_of_eq ?_)
    have hW : F9.sig (W 0) (W 1) (W 2) = F9.sig (P 0) (P 1) (P 2) := by
      rw [W_of_lt 0 (by decide), W_of_lt 1 (by decide), W_of_lt 2 (by decide)]; rfl
    have h7 : S 7 = S 2 := by simpa using S_reflect 2 (by norm_num)
    have hv := sig_vertex (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hv
    show |F9.sig (W 0) (W 1) (W 2)| / 2 = _
    rw [hW, hv, h7]
    have h1 := S_one_pos
    have h2 := S_two_pos
    rw [abs_of_pos (by positivity)]
    ring
  · exact Finset.le_inf' _ _ tri_lower

theorem disk_ten_attained_proof :
    InDisk W ∧ leastArea W = 2 * Real.sin (Real.pi / 9) ^ 2 * Real.sin (2 * Real.pi / 9) :=
  ⟨inDisk_W, leastArea_W⟩

end Disk10

