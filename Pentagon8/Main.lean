/-
Pentagon8/Main.lean: proof of `Pentagon8.attainment`.

* Every X i is in K: X 0..X 4 are the vertices; X 5 and X 6 lie in the triangle (K 0, K 1, K 2) and X 7 in
  (K 0, K 2, K 4), by three nonnegative orientations each (`F9.mem_triangle_iff_orientations`).
* `minTri X = t`: all 56 doubled areas are at least t (`Pentagon8/Sig.lean`), and the triple (0, 1, 4) has
  doubled area exactly t (13 triples do).
* The area of K is (2 - t)/2: K is strictly convex counterclockwise (ten positive orientations), so its area is the
  fan sum 1/2 + (√13 - 3)/4 + (7 - √13)/12 (`Pentagon8/PolyVolume5.lean`).
* t/2 = (2√13 - 7)/3 · (2 - t)/2 is an identity in ℚ(√13).
-/
import Pentagon8.Sig
import Pentagon8.PolyVolume5

namespace Pentagon8
open F9

theorem mem_of_tri (x : ℝ × ℝ) (a b c : Fin 5) (habc : 0 < sig (K a) (K b) (K c))
    (h1 : 0 ≤ sig (K a) (K b) x) (h2 : 0 ≤ sig (K b) (K c) x) (h3 : 0 ≤ sig (K c) (K a) x) :
    x ∈ convexHull ℝ (Set.range K) := by
  have hsub : ({K a, K b, K c} : Set (ℝ × ℝ)) ⊆ Set.range K := by
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
  exact convexHull_mono hsub ((mem_triangle_iff_orientations x _ _ _ habc).2 ⟨h1, h2, h3⟩)

theorem X_mem (i : Fin 8) : X i ∈ convexHull ℝ (Set.range K) := by
  have hv : ∀ j : Fin 5, K j ∈ convexHull ℝ (Set.range K) := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
  fin_cases i
  · exact hv 0
  · exact hv 1
  · exact hv 2
  · exact hv 3
  · exact hv 4
  · exact mem_of_tri (X 5) 0 1 2 kp_0_1_2 mp_0_1_5 mp_1_2_5 mp_2_0_5
  · exact mem_of_tri (X 6) 0 1 2 kp_0_1_2 mp_0_1_6 mp_1_2_6 mp_2_0_6
  · exact mem_of_tri (X 7) 0 2 4 kp_0_2_4 mp_0_2_7 mp_2_4_7 mp_4_0_7

theorem tri_bound : ∀ i j k : Fin 8, i < j → j < k → t ≤ |sig (X i) (X j) (X k)| := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
  all_goals (fin_cases k <;> simp only [Fin.mk_lt_mk] at hjk <;> try omega)
  exacts [b_0_1_2, b_0_1_3, b_0_1_4, b_0_1_5, b_0_1_6, b_0_1_7, b_0_2_3, b_0_2_4, b_0_2_5, b_0_2_6, b_0_2_7, b_0_3_4, b_0_3_5, b_0_3_6, b_0_3_7, b_0_4_5, b_0_4_6, b_0_4_7, b_0_5_6, b_0_5_7, b_0_6_7, b_1_2_3, b_1_2_4, b_1_2_5, b_1_2_6, b_1_2_7, b_1_3_4, b_1_3_5, b_1_3_6, b_1_3_7, b_1_4_5, b_1_4_6, b_1_4_7, b_1_5_6, b_1_5_7, b_1_6_7, b_2_3_4, b_2_3_5, b_2_3_6, b_2_3_7, b_2_4_5, b_2_4_6, b_2_4_7, b_2_5_6, b_2_5_7, b_2_6_7, b_3_4_5, b_3_4_6, b_3_4_7, b_3_5_6, b_3_5_7, b_3_6_7, b_4_5_6, b_4_5_7, b_4_6_7, b_5_6_7]

theorem minTri_X : minTri X = t := by
  unfold minTri
  apply le_antisymm
  · have hmem : ((0 : Fin 8), (1 : Fin 8), (4 : Fin 8)) ∈ triples 8 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    refine (Finset.inf'_le _ hmem).trans (le_of_eq ?_)
    show |sig (X 0) (X 1) (X 4)| = t
    rw [s_0_1_4]
    unfold t
    rw [abs_of_pos (by linarith [rlo, rhi])]
    ring
  · refine Finset.le_inf' _ _ fun q hq => ?_
    obtain ⟨i, j, k⟩ := q
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact tri_bound i j k hq.1 hq.2

theorem K_pos : ∀ i j k : Fin 5, i < j → j < k → 0 < sig (K i) (K j) (K k) := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.mk_lt_mk] at hij hjk <;> try omega
  exacts [kp_0_1_2, kp_0_1_3, kp_0_1_4, kp_0_2_3, kp_0_2_4, kp_0_3_4, kp_1_2_3, kp_1_2_4, kp_1_3_4, kp_2_3_4]

theorem fan_sum : (∑ i : Fin 3, |sig (K 0) (fanLeft5 K i) (fanRight5 K i)| / 2) = (2 - t) / 2 := by
  rw [Fin.sum_univ_three]
  change |sig (K 0) (K 1) (K 2)| / 2 + |sig (K 0) (K 2) (K 3)| / 2 + |sig (K 0) (K 3) (K 4)| / 2 = (2 - t) / 2
  rw [abs_of_pos kp_0_1_2, abs_of_pos kp_0_2_3, abs_of_pos kp_0_3_4, k_0_1_2, k_0_2_3, k_0_3_4]
  unfold t
  ring

theorem volume_K : MeasureTheory.volume (convexHull ℝ (Set.range K)) = ENNReal.ofReal ((2 - t) / 2) := by
  rw [volume_convexHull_strictCCW5 K K_pos, ← ENNReal.ofReal_sum_of_nonneg, fan_sum]
  intro i _
  positivity

theorem attainment_proof : attainment := by
  refine ⟨X_mem, ?_⟩
  rw [volume_K, minTri_X, ENNReal.toReal_ofReal (by unfold t; linarith [rlo, rhi])]
  unfold t
  linear_combination (-1 / 9 : ℝ) * hr2

end Pentagon8
