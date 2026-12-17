/-
FiveTri/Release.lean: the pinned statement `FiveTri.five_in_triangle` of `FiveTri/Statement.lean`, written out word for
word and tied to it by `rfl`, proved by `FiveTri.five_in_triangle_proof` (FiveTri/Main.lean).
-/
import FiveTri.Main

namespace FiveTri.Release

theorem five_in_triangle :
    ∀ (A B C : ℝ × ℝ) (p : Fin 5 → ℝ × ℝ), |F9.sig A B C| / 2 = 1 →
      (∀ i, p i ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) →
        ∃ t ∈ F9.triples 5, |F9.sig (p t.1) (p t.2.1) (p t.2.2)| / 2 ≤ (5 - Real.sqrt 5) / 10 :=
  FiveTri.five_in_triangle_proof

example : type_of% five_in_triangle = FiveTri.five_in_triangle := rfl

end FiveTri.Release
