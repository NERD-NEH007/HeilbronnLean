/-
FiveTri/Statement.lean: any five points in a triangle of area 1 span a triangle of area at most (5 - √5)/10.

The determinant and the triples are the library's own: `F9.sig` (twice the signed area, D(p, q, r) = det(q - p, r - p))
and `F9.triples`, both from the pinned `F9/Statement.lean`. The triangle is closed: it is the convex hull of its three
vertices. Area is |D| / 2. The statement is a `Prop`; it is proved in `FiveTri/Release.lean`. This file has no `sorry`.
-/
import F9.Statement

namespace FiveTri

/-- Five points in a closed triangle `ABC` of area 1 span a triangle of area at most `(5 - √5)/10`. -/
def five_in_triangle : Prop :=
  ∀ (A B C : ℝ × ℝ) (p : Fin 5 → ℝ × ℝ), |F9.sig A B C| / 2 = 1 →
    (∀ i, p i ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) →
      ∃ t ∈ F9.triples 5, |F9.sig (p t.1) (p t.2.1) (p t.2.2)| / 2 ≤ (5 - Real.sqrt 5) / 10

end FiveTri
