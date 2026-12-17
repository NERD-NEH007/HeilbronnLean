/-
F11/Hull.lean: the convex hull of `pC` has Lebesgue area 1.

The eight hull points `pC (H i)` are in strictly convex counterclockwise position (all 56 orientations positive,
decided by the kernel), so `F9.volume_convexHull_strictCCW8` (F9/PolyVolume8.lean, adapted from T. Stead's
`heilbronn-convex`) gives the area as the six-triangle fan sum, 564 / 282 / 2 = 1. The interior points 4, 5, 8 lie in
the hull triangles (H 0, H 1, H 5), (H 0, H 1, H 4), (H 0, H 3, H 5) (`F9.mem_triangle_iff_orientations`), so they do
not change the hull.
-/
import F11.Config
import F9.PolyVolume8

namespace F11
open F9

/-- The eight hull points. -/
noncomputable def pts8 (i : Fin 8) : ℝ × ℝ := pC (H i)

theorem isig_pos8 : ∀ i j k : Fin 8, i < j → j < k → 0 < isig (cq (H i)) (cq (H j)) (cq (H k)) := by
  decide

theorem pos8 (i j k : Fin 8) (hij : i < j) (hjk : j < k) : 0 < sig (pts8 i) (pts8 j) (pts8 k) := by
  have h := isig_pos8 i j k hij hjk
  have h' : (0 : ℝ) < isig (cq (H i)) (cq (H j)) (cq (H k)) := by exact_mod_cast h
  simp only [pts8]
  rw [sig_pC]
  positivity

/-- An interior point inside the hull triangle `(a, b, c)`, from three nonnegative integer orientations. -/
theorem mem_hull_of_tri (x : Fin 11) (a b c : Fin 8) (habc : a < b ∧ b < c)
    (h1 : 0 ≤ isig (cq (H a)) (cq (H b)) (cq x)) (h2 : 0 ≤ isig (cq (H b)) (cq (H c)) (cq x))
    (h3 : 0 ≤ isig (cq (H c)) (cq (H a)) (cq x)) :
    pC x ∈ convexHull ℝ (Set.range pts8) := by
  have hsub : ({pts8 a, pts8 b, pts8 c} : Set (ℝ × ℝ)) ⊆ Set.range pts8 := by
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
  apply convexHull_mono hsub
  rw [mem_triangle_iff_orientations _ _ _ _ (pos8 a b c habc.1 habc.2)]
  simp only [pts8]
  rw [sig_pC, sig_pC, sig_pC]
  refine ⟨div_nonneg (by exact_mod_cast h1) (by norm_num), div_nonneg (by exact_mod_cast h2) (by norm_num),
    div_nonneg (by exact_mod_cast h3) (by norm_num)⟩

theorem hull_eq : convexHull ℝ (Set.range pC) = convexHull ℝ (Set.range pts8) := by
  apply Set.Subset.antisymm
  · apply convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨x, rfl⟩
    fin_cases x
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · exact subset_convexHull ℝ _ ⟨7, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact mem_hull_of_tri 4 0 1 5 (by decide) (by decide) (by decide) (by decide)
    · exact mem_hull_of_tri 5 0 1 4 (by decide) (by decide) (by decide) (by decide)
    · exact subset_convexHull ℝ _ ⟨6, rfl⟩
    · exact subset_convexHull ℝ _ ⟨3, rfl⟩
    · exact mem_hull_of_tri 8 0 3 5 (by decide) (by decide) (by decide) (by decide)
    · exact subset_convexHull ℝ _ ⟨5, rfl⟩
    · exact subset_convexHull ℝ _ ⟨4, rfl⟩
  · apply convexHull_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨H k, rfl⟩

/-- The six fan triangles from `H 0` have doubled integer areas 24, 96, 108, 216, 72, 48 (sum 564). -/
theorem fan_sum : (∑ i : Fin 6, |sig (pts8 0) (fanLeft8 pts8 i) (fanRight8 pts8 i)| / 2) = 1 := by
  rw [Fin.sum_univ_six]
  change |sig (pts8 0) (pts8 1) (pts8 2)| / 2 + |sig (pts8 0) (pts8 2) (pts8 3)| / 2 +
    |sig (pts8 0) (pts8 3) (pts8 4)| / 2 + |sig (pts8 0) (pts8 4) (pts8 5)| / 2 +
    |sig (pts8 0) (pts8 5) (pts8 6)| / 2 + |sig (pts8 0) (pts8 6) (pts8 7)| / 2 = 1
  simp only [pts8, sig_pC]
  rw [show isig (cq (H 0)) (cq (H 1)) (cq (H 2)) = 24 by decide,
    show isig (cq (H 0)) (cq (H 2)) (cq (H 3)) = 96 by decide,
    show isig (cq (H 0)) (cq (H 3)) (cq (H 4)) = 108 by decide,
    show isig (cq (H 0)) (cq (H 4)) (cq (H 5)) = 216 by decide,
    show isig (cq (H 0)) (cq (H 5)) (cq (H 6)) = 72 by decide,
    show isig (cq (H 0)) (cq (H 6)) (cq (H 7)) = 48 by decide]
  norm_num

theorem volume_pC : MeasureTheory.volume (convexHull ℝ (Set.range pC)) = 1 := by
  rw [hull_eq, volume_convexHull_strictCCW8 pts8 pos8, ← ENNReal.ofReal_sum_of_nonneg, fan_sum,
    ENNReal.ofReal_one]
  intro i _
  positivity

end F11
