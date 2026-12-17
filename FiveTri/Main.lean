/-
FiveTri/Main.lean: from a general closed triangle of area 1 to the standard triangle.

A point of the convex hull of {A, B, C} is A + x₁(B - A) + x₂(C - A) with x in the standard triangle (`bary`). Then
every determinant of three such points is D(A, B, C) times the determinant of their standard coordinates, and
|D(A, B, C)| = 2, so the five standard points have the same areas; `core` rules out all ten above (5 - √5)/10.
-/
import FiveTri.Core
import FiveTri.Statement
import F9.TriVolume

namespace FiveTri

theorem bary {A B C p : ℝ × ℝ} (hp : p ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :
    ∃ x : ℝ × ℝ, InStd x ∧
      p = (A.1 + x.1 * (B.1 - A.1) + x.2 * (C.1 - A.1), A.2 + x.1 * (B.2 - A.2) + x.2 * (C.2 - A.2)) := by
  obtain ⟨u, v, w, hu, hv, hw, huvw, rfl⟩ := (F9.inTri_iff_mem_convexHull p A B C).2 hp
  refine ⟨(v, w), ⟨hv, hw, by linarith⟩, ?_⟩
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    linear_combination A.1 * huvw
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    linear_combination A.2 * huvw

theorem five_in_triangle_proof : five_in_triangle := by
  intro A B C p hT hp
  choose x hx hpx using fun i => bary (hp i)
  have hS : |F9.sig A B C| = 2 := by linarith
  have key : ∀ i j k, F9.sig (p i) (p j) (p k) = F9.sig A B C * F9.sig (x i) (x j) (x k) := by
    intro i j k
    rw [hpx i, hpx j, hpx k]
    simp only [F9.sig]
    ring
  have habs : ∀ i j k, |F9.sig (p i) (p j) (p k)| / 2 = |F9.sig (x i) (x j) (x k)| := by
    intro i j k
    rw [key, abs_mul, hS]
    ring
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have hsl : 2236 / 1000 < Real.sqrt 5 := by nlinarith
  have hsh : Real.sqrt 5 < 2237 / 1000 := by nlinarith
  have ht2 : 5 * ((5 - Real.sqrt 5) / 10) ^ 2 - 5 * ((5 - Real.sqrt 5) / 10) + 1 = 0 := by
    linear_combination h5 / 20
  have H : ∀ i j k : Fin 5, i < j → j < k → (5 - Real.sqrt 5) / 10 < |F9.sig (x i) (x j) (x k)| := by
    intro i j k hij hjk
    have h := hcon (i, j, k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hjk⟩)
    rw [habs] at h
    exact h
  exact core x hx _ ht2 (by linarith) (by linarith)
    (H 0 1 2 (by decide) (by decide)) (H 0 1 3 (by decide) (by decide)) (H 0 1 4 (by decide) (by decide))
    (H 0 2 3 (by decide) (by decide)) (H 0 2 4 (by decide) (by decide)) (H 0 3 4 (by decide) (by decide))
    (H 1 2 3 (by decide) (by decide)) (H 1 2 4 (by decide) (by decide)) (H 1 3 4 (by decide) (by decide))
    (H 2 3 4 (by decide) (by decide))

end FiveTri
