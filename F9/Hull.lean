/-
F9/Hull.lean: the Lebesgue area of the convex hull of the witness.

`volume_octagon_interior`: for nine points whose first eight are in strictly convex counterclockwise position and
whose ninth lies inside the triangle 0 3 5, the hull's area is half the fan sum from the ninth point (the fan sum
from point 8 equals the fan sum from point 0: the shoelace identity). The area of a strict eight-cycle comes from
`F9/PolyVolume8.lean` (adapted from T. Stead's `heilbronn-convex`; see that file's header and
`THIRD_PARTY_NOTICES.txt` (at the top of this library)). The sign facts are decided by the kernel in `F9/ChecksHull.lean`.

`volume_convexHull_w0`: the hull of the chart witness `w0` has area `eval HP cR / 2`.
-/
import F9.PolyVolume8
import F9.Witness
import F9.ChecksHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace F9
open QP

/-- Doubled area of the fan of the eight triangles (8, i, i+1) from the ninth point. -/
def fan8 (q : Fin 9 → ℝ × ℝ) : ℝ :=
  sig (q 8) (q 0) (q 1) + (sig (q 8) (q 1) (q 2) + (sig (q 8) (q 2) (q 3) + (sig (q 8) (q 3) (q 4) +
    (sig (q 8) (q 4) (q 5) + (sig (q 8) (q 5) (q 6) + (sig (q 8) (q 6) (q 7) + sig (q 8) (q 7) (q 0)))))))

theorem volume_octagon_interior (q : Fin 9 → ℝ × ℝ)
    (hpos : ∀ i j k : Fin 9, i < j → j < k → k.val < 8 → 0 < sig (q i) (q j) (q k))
    (h1 : 0 < sig (q 0) (q 3) (q 8)) (h2 : 0 < sig (q 3) (q 5) (q 8)) (h3 : sig (q 0) (q 5) (q 8) < 0) :
    MeasureTheory.volume (convexHull ℝ (Set.range q)) = ENNReal.ofReal (fan8 q / 2) := by
  let pts : Fin 8 → ℝ × ℝ := fun i => q i.castSucc
  have hpos8 : ∀ i j k : Fin 8, i < j → j < k → 0 < sig (pts i) (pts j) (pts k) :=
    fun i j k hij hjk => hpos i.castSucc j.castSucc k.castSucc hij hjk k.isLt
  have hq8 : q 8 ∈ convexHull ℝ {q 0, q 3, q 5} := by
    apply (mem_triangle_iff_orientations (q 8) (q 0) (q 3) (q 5)
      (hpos 0 3 5 (by decide) (by decide) (by decide))).2
    refine ⟨h1.le, h2.le, ?_⟩
    rw [sig_reverse (q 0) (q 5) (q 8)]
    linarith
  have hull : convexHull ℝ (Set.range q) = convexHull ℝ (Set.range pts) := by
    apply Set.Subset.antisymm
    · apply convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last =>
        have hsub : ({q 0, q 3, q 5} : Set (ℝ × ℝ)) ⊆ Set.range pts := by
          rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
          exact ⟨⟨0, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩⟩
        exact convexHull_mono hsub hq8
      | cast k => exact subset_convexHull ℝ _ ⟨k, rfl⟩
    · apply convexHull_mono
      rintro _ ⟨k, rfl⟩
      exact ⟨k.castSucc, rfl⟩
  rw [hull, volume_convexHull_strictCCW8 pts hpos8, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [Fin.sum_univ_six]
    change |sig (q 0) (q 1) (q 2)| / 2 + |sig (q 0) (q 2) (q 3)| / 2 + |sig (q 0) (q 3) (q 4)| / 2 +
      |sig (q 0) (q 4) (q 5)| / 2 + |sig (q 0) (q 5) (q 6)| / 2 + |sig (q 0) (q 6) (q 7)| / 2 = fan8 q / 2
    rw [abs_of_pos (hpos 0 1 2 (by decide) (by decide) (by decide)),
      abs_of_pos (hpos 0 2 3 (by decide) (by decide) (by decide)),
      abs_of_pos (hpos 0 3 4 (by decide) (by decide) (by decide)),
      abs_of_pos (hpos 0 4 5 (by decide) (by decide) (by decide)),
      abs_of_pos (hpos 0 5 6 (by decide) (by decide) (by decide)),
      abs_of_pos (hpos 0 6 7 (by decide) (by decide) (by decide))]
    simp only [fan8, sig]
    ring
  · intro i _
    positivity

/-! ### The chart witness -/

theorem eval_pos_of_bound (s : QP) (h : 0 < (bound cLo cHi s).1) : 0 < eval s cR :=
  lt_of_lt_of_le (by exact_mod_cast h) (bound_sound cLo cHi s cR cLo_nonneg' cR_mem.1 cR_mem.2).1

theorem eval_neg_of_bound (s : QP) (h : (bound cLo cHi s).2 < 0) : eval s cR < 0 :=
  lt_of_le_of_lt (bound_sound cLo cHi s cR cLo_nonneg' cR_mem.1 cR_mem.2).2 (by exact_mod_cast h)

theorem w0_pos (i j k : Fin 9) (hij : i < j) (hjk : j < k) (hk : k.val < 8) :
    0 < sig (w0 i) (w0 j) (w0 k) := by
  rw [sig_w0]
  exact eval_pos_of_bound _ (hull_pos i j k hij hjk (show k < 8 from hk))

theorem w0_in_038 : 0 < sig (w0 0) (w0 3) (w0 8) := by
  rw [sig_w0]; exact eval_pos_of_bound _ in_038

theorem w0_in_358 : 0 < sig (w0 3) (w0 5) (w0 8) := by
  rw [sig_w0]; exact eval_pos_of_bound _ in_358

theorem w0_in_058 : sig (w0 0) (w0 5) (w0 8) < 0 := by
  rw [sig_w0]; exact eval_neg_of_bound _ in_058

theorem fan8_w0 : fan8 w0 = eval HP cR := by
  simp only [fan8, HP, eval_add, sig_w0]

/-- The hull of the chart witness has Lebesgue area H / 2. -/
theorem volume_convexHull_w0 :
    MeasureTheory.volume (convexHull ℝ (Set.range w0)) = ENNReal.ofReal (eval HP cR / 2) := by
  rw [← fan8_w0]
  exact volume_octagon_interior w0 w0_pos w0_in_038 w0_in_358 w0_in_058

end F9
