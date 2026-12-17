/-
Pentagon8/Release.lean: the pinned statement `Pentagon8.attainment` of `Pentagon8/Statement.lean`, written out word
for word and tied to it by `rfl`, proved by `Pentagon8.attainment_proof` (Pentagon8/Main.lean). Attainment only.
-/
import Pentagon8.Main

namespace Pentagon8.Release

theorem attainment :
    (∀ i, Pentagon8.X i ∈ convexHull ℝ (Set.range Pentagon8.K)) ∧
      F9.minTri Pentagon8.X / 2 =
        (2 * Real.sqrt 13 - 7) / 3 * (MeasureTheory.volume (convexHull ℝ (Set.range Pentagon8.K))).toReal :=
  Pentagon8.attainment_proof

example : type_of% attainment = Pentagon8.attainment := rfl

end Pentagon8.Release
