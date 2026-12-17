/-
Pentagon8/Statement.lean: ATTAINMENT for eight points in the √13 pentagon.

K is the pentagon with vertices (0, 0), (1, 0), (0, 1), (-u, 1 - t), (u - 1, t), where u = (√13 - 3)/2 and
t = (4 - √13)/3 (counterclockwise, convex). X lists eight points: the five vertices of K and the three points
(u, (1 + t)/2), (u, t), (-u, (1 - t)/2).
The statement: every X i lies in K, and the least triangle area of X equals (2√13 - 7)/3 times the area of K.
This is attainment only: it says nothing about whether another eight-point configuration in K does better.
Area of K is its Lebesgue measure; the least triangle area is `F9.minTri X / 2` (`F9.minTri` is the least
absolute doubled area over the 56 triples, from the pinned `F9/Statement.lean`). Coordinates are exact elements
of ℚ(√13) written with Mathlib's `Real.sqrt`; there are no decimal constants. Proof: `Pentagon8/Main.lean`.
-/
import F9.Statement

namespace Pentagon8

/-- u = (√13 - 3)/2. -/
noncomputable def u : ℝ := (Real.sqrt 13 - 3) / 2

/-- t = (4 - √13)/3. -/
noncomputable def t : ℝ := (4 - Real.sqrt 13) / 3

/-- The √13 pentagon, counterclockwise. -/
noncomputable def K : Fin 5 → ℝ × ℝ :=
  ![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), (-u, 1 - t), (u - 1, t)]

/-- The eight points: the vertices of K, then three further points. -/
noncomputable def X : Fin 8 → ℝ × ℝ :=
  ![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), (-u, 1 - t), (u - 1, t),
    (u, (1 + t) / 2), (u, t), (-u, (1 - t) / 2)]

/-- The 56 triples `i < j < k` of `Fin 8` are nonempty (needed by `F9.minTri`). -/
instance triples_nonempty : Fact ((F9.triples 8).Nonempty) :=
  ⟨⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩⟩

/-- Attainment: the eight points lie in K and their least triangle area is (2√13 - 7)/3 times the area of K. -/
def attainment : Prop :=
  (∀ i, X i ∈ convexHull ℝ (Set.range K)) ∧
    F9.minTri X / 2 =
      (2 * Real.sqrt 13 - 7) / 3 * (MeasureTheory.volume (convexHull ℝ (Set.range K))).toReal

end Pentagon8
