/-
F9/Release.lean: the four theorems of `F9/Statement.lean`, restated word for word, each tied to the pinned statement
by `rfl` on its type, and closed by the best proof available now.

* `attained` is closed by `F9.Solution.heilbronn_convex_nine_attained`, with no hypothesis and no `sorry`.
* `upper_bound`, `value` and `unique` are NOT yet formalized. They are closed here only by the pinned statement's own
  `sorry`, so `#print axioms` shows `sorryAx` for them (see AxiomAudit.lean).
-/
import F9.Attained

namespace F9.Release
open F9

theorem heilbronn_convex_nine_attained :
    ∃ p : Fin 9 → ℝ × ℝ,
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 ∧
      minTri p = 2 * v9 := by
  exact Solution.heilbronn_convex_nine_attained

theorem heilbronn_convex_nine_upper_bound (hx : ExternalStrata)
    (p : Fin 9 → ℝ × ℝ)
    (hvol : MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1) :
    minTri p ≤ 2 * v9 := by
  exact F9.heilbronn_convex_nine_upper_bound hx p hvol

theorem heilbronn_convex_nine (hx : ExternalStrata) : h_convex 9 = v9 := by
  exact F9.heilbronn_convex_nine hx

theorem heilbronn_convex_nine_unique (hx : ExternalStrata)
    (p q : Fin 9 → ℝ × ℝ)
    (hpvol : MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1)
    (hqvol : MeasureTheory.volume (convexHull ℝ (Set.range q)) = 1)
    (hpopt : minTri p = 2 * v9) (hqopt : minTri q = 2 * v9) :
    AffineEquivalent p q := by
  exact F9.heilbronn_convex_nine_unique hx p q hpvol hqvol hpopt hqopt

example : (type_of% @F9.Release.heilbronn_convex_nine_attained) =
    (type_of% @F9.heilbronn_convex_nine_attained) := rfl
example : (type_of% @F9.Release.heilbronn_convex_nine_upper_bound) =
    (type_of% @F9.heilbronn_convex_nine_upper_bound) := rfl
example : (type_of% @F9.Release.heilbronn_convex_nine) = (type_of% @F9.heilbronn_convex_nine) := rfl
example : (type_of% @F9.Release.heilbronn_convex_nine_unique) =
    (type_of% @F9.heilbronn_convex_nine_unique) := rfl

end F9.Release
