/-
F9/Bridge.lean: checks that the definitions copied into `F9/Statement.lean` are definitionally equal to those of
T. Stead's original `HeilbronnChallenge.lean` (heilbronn-convex, commit d38539f8; unmodified copy in
`F9/Challenge/HeilbronnChallenge.lean`) under full Mathlib, by `rfl`. It needs a full `import Mathlib`.
Stead's file provides `Fact ((triples n).Nonempty)` only for n = 3..8, so the n = 9 instance for his `triples` is
given here (it is a Prop, so the choice of proof cannot matter).
-/
import Mathlib
import F9.Challenge.HeilbronnChallenge
import F9.Statement

instance : Fact ((HeilbronnChallenge.triples 9).Nonempty) := ⟨by decide⟩

example : @HeilbronnChallenge.sig = @F9.sig := rfl
example : HeilbronnChallenge.triples 9 = F9.triples 9 := rfl
example (v : Fin 9 → ℝ × ℝ) : HeilbronnChallenge.minTri v = F9.minTri v := rfl
example (r : ℝ) : HeilbronnChallenge.AdmissibleScore 9 r = F9.AdmissibleScore 9 r := rfl
example : HeilbronnChallenge.h_convex 9 = F9.h_convex 9 := rfl
example (v u : Fin 9 → ℝ × ℝ) : HeilbronnChallenge.AffineEquivalent v u ↔ F9.AffineEquivalent v u :=
  ⟨fun ⟨σ, T, h⟩ => ⟨σ, ⟨T.a, T.b, T.c, T.d, T.tx, T.ty, T.det_ne⟩, h⟩,
   fun ⟨σ, T, h⟩ => ⟨σ, ⟨T.a, T.b, T.c, T.d, T.tx, T.ty, T.det_ne⟩, h⟩⟩

/-! Statement-level checks: each pinned theorem, restated with Stead's definitions under full
Mathlib, is the same proposition as ours. `AffineEquivalent` is a separate (field-identical) structure in each file,
so the uniqueness statement is compared by `Iff` instead of `rfl`. -/

example : (∃ p : Fin 9 → ℝ × ℝ,
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 ∧ HeilbronnChallenge.minTri p = 2 * F9.v9) =
    (type_of% @F9.heilbronn_convex_nine_attained) := rfl

example : (∀ (_ : F9.ExternalStrata) (p : Fin 9 → ℝ × ℝ),
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 → HeilbronnChallenge.minTri p ≤ 2 * F9.v9) =
    (type_of% @F9.heilbronn_convex_nine_upper_bound) := rfl

example : (F9.ExternalStrata → HeilbronnChallenge.h_convex 9 = F9.v9) =
    (type_of% @F9.heilbronn_convex_nine) := rfl

theorem bridge_affineEquivalent (v u : Fin 9 → ℝ × ℝ) :
    HeilbronnChallenge.AffineEquivalent v u ↔ F9.AffineEquivalent v u :=
  ⟨fun ⟨σ, T, h⟩ => ⟨σ, ⟨T.a, T.b, T.c, T.d, T.tx, T.ty, T.det_ne⟩, h⟩,
   fun ⟨σ, T, h⟩ => ⟨σ, ⟨T.a, T.b, T.c, T.d, T.tx, T.ty, T.det_ne⟩, h⟩⟩

example : (∀ (_ : F9.ExternalStrata) (p q : Fin 9 → ℝ × ℝ),
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 →
      MeasureTheory.volume (convexHull ℝ (Set.range q)) = 1 →
      HeilbronnChallenge.minTri p = 2 * F9.v9 → HeilbronnChallenge.minTri q = 2 * F9.v9 →
      HeilbronnChallenge.AffineEquivalent p q) ↔
    (type_of% @F9.heilbronn_convex_nine_unique) := by
  simp only [bridge_affineEquivalent]
  exact Iff.rfl
