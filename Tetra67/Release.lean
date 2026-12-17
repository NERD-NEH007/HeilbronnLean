/-
Tetra67/Release.lean: the pinned statements of `Tetra67/Statement.lean`, written out word for word and tied to
them by `rfl`, proved in `Tetra67/Proof.lean`. Attainment only.
-/
import Tetra67.Proof

namespace Tetra67.Release
open Tetra67

theorem six_attainment :
    (∀ i, Tetra67.P6 i ∈ convexHull ℝ (Set.range Tetra67.T)) ∧
      Tetra67.LeastVolume Tetra67.P6 (14 / 135 * Tetra67.volT) :=
  Tetra67.six_attainment_proof

theorem seven_attainment :
    (∀ i, Tetra67.P7 i ∈ convexHull ℝ (Set.range Tetra67.T)) ∧
      Tetra67.LeastVolume Tetra67.P7 (7 / 108 * Tetra67.volT) :=
  Tetra67.seven_attainment_proof

theorem six_exists :
    ∃ X : Fin 6 → Tetra67.P3, (∀ i, X i ∈ convexHull ℝ (Set.range Tetra67.T)) ∧
      Tetra67.LeastVolume X (14 / 135 * Tetra67.volT) :=
  Tetra67.six_exists_proof

theorem seven_exists :
    ∃ X : Fin 7 → Tetra67.P3, (∀ i, X i ∈ convexHull ℝ (Set.range Tetra67.T)) ∧
      Tetra67.LeastVolume X (7 / 108 * Tetra67.volT) :=
  Tetra67.seven_exists_proof

example : type_of% six_attainment = Tetra67.six_attainment := rfl
example : type_of% seven_attainment = Tetra67.seven_attainment := rfl
example : type_of% six_exists = Tetra67.six_exists := rfl
example : type_of% seven_exists = Tetra67.seven_exists := rfl

end Tetra67.Release
