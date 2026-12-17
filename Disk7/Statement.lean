/-
Disk7/Statement.lean: seven points in the closed unit disk can have least triangle area
alpha7 = 2 sin(2 pi/7) sin^2(pi/7), attained by the regular heptagon.

The determinant and the 35 triples are the library's own: `F9.sig` (twice the signed area,
D(p, q, r) = det(q - p, r - p)) and `F9.triples`, both from the pinned `F9/Statement.lean`.
Only Mathlib's `Real.sin`, `Real.cos`, `Real.pi` appear; there are no decimal constants.
The proof is in `Disk7/Release.lean`; the `sorry` below is the pinned placeholder.
-/
import F9.Statement

namespace Disk7
open Real

/-- Seven points in the plane. -/
abbrev Config7 := Fin 7 → ℝ × ℝ

/-- Every point lies in the closed unit disk. -/
def InDisk (X : Config7) : Prop := ∀ i, (X i).1 ^ 2 + (X i).2 ^ 2 ≤ 1

/-- The 35 triples `i < j < k` of `Fin 7` are nonempty. -/
theorem triples_nonempty : (F9.triples 7).Nonempty :=
  ⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩

/-- The least triangle area: the minimum over the 35 triples `i < j < k` of `|D(X i, X j, X k)| / 2`. -/
noncomputable def leastArea (X : Config7) : ℝ :=
  (F9.triples 7).inf' triples_nonempty fun t => |F9.sig (X t.1) (X t.2.1) (X t.2.2)| / 2

/-- The regular heptagon `W m = (cos (2πm/7), sin (2πm/7))`, `m = 0..6`. -/
noncomputable def W (m : Fin 7) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (m : ℕ) / 7), Real.sin (2 * Real.pi * (m : ℕ) / 7))

/-- The regular heptagon lies in the unit disk and has least triangle area alpha7. -/
theorem disk_seven_attained :
    InDisk W ∧ leastArea W = 2 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) ^ 2 := by
  sorry

end Disk7
