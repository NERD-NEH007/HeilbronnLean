/-
F11/Tri.lean: all 165 triples, decided by the kernel over the integers (`decide`, no `native_decide`):
every triple has `|isig| ≥ 24`, and the triple (0, 1, 2) has `isig = 24`. Hence `minTri pC = 24 / 282 = 2 · (2/47)`.
-/
import F11.Config

namespace F11
open F9

theorem tri_check_ijk : ∀ i j k : Fin 11, i < j → j < k → 24 ≤ |isig (cq i) (cq j) (cq k)| := by
  decide

theorem tri_check : ∀ t ∈ triples 11, 24 ≤ |isig (cq t.1) (cq t.2.1) (cq t.2.2)| := by
  rintro ⟨i, j, k⟩ ht
  simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact tri_check_ijk i j k ht.1 ht.2

theorem minTri_pC : minTri pC = 2 * (2 / 47) := by
  unfold minTri
  apply le_antisymm
  · have hmem : ((0 : Fin 11), (1 : Fin 11), (2 : Fin 11)) ∈ triples 11 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    refine (Finset.inf'_le _ hmem).trans (le_of_eq ?_)
    show |sig (pC 0) (pC 1) (pC 2)| = _
    rw [sig_pC, show isig (cq 0) (cq 1) (cq 2) = 24 by decide]
    norm_num
  · refine Finset.le_inf' _ _ fun t ht => ?_
    have h := tri_check t ht
    have h' : (24 : ℝ) ≤ |(isig (cq t.1) (cq t.2.1) (cq t.2.2) : ℝ)| := by exact_mod_cast h
    rw [sig_pC, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 282)]
    rw [le_div_iff₀ (by norm_num)]
    linarith
end F11
