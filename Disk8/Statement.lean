/-
Disk8/Statement.lean: eight points in the closed unit disk can have least triangle area
alpha8 = (1/2) sin(pi/7), attained by the regular heptagon plus its center.

The smallest triangles are the center triangles whose two heptagon vertices are three steps apart:
area (1/2) sin(6 pi/7) = (1/2) sin(pi/7), below the ear area 2 sin(2 pi/7) sin^2(pi/7).
The determinant and the 56 triples are the library's own: `F9.sig` and `F9.triples`, both from the pinned
`F9/Statement.lean`. Only Mathlib's `Real.sin`, `Real.cos`, `Real.pi` appear; there are no decimal constants.
The proof is in `Disk8/Release.lean`; the `sorry` below is the pinned placeholder.
-/
import F9.Statement

namespace Disk8
open Real

/-- Eight points in the plane. -/
abbrev Config8 := Fin 8 → ℝ × ℝ

/-- Every point lies in the closed unit disk. -/
def InDisk (X : Config8) : Prop := ∀ i, (X i).1 ^ 2 + (X i).2 ^ 2 ≤ 1

/-- The 56 triples `i < j < k` of `Fin 8` are nonempty. -/
theorem triples_nonempty : (F9.triples 8).Nonempty :=
  ⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩

/-- The least triangle area: the minimum over the 56 triples `i < j < k` of `|D(X i, X j, X k)| / 2`. -/
noncomputable def leastArea (X : Config8) : ℝ :=
  (F9.triples 8).inf' triples_nonempty fun t => |F9.sig (X t.1) (X t.2.1) (X t.2.2)| / 2

/-- The regular heptagon `W m = (cos (2πm/7), sin (2πm/7))`, `m = 0..6`, plus its center `W 7 = (0, 0)`. -/
noncomputable def W (m : Fin 8) : ℝ × ℝ :=
  if (m : ℕ) = 7 then (0, 0)
  else (Real.cos (2 * Real.pi * (m : ℕ) / 7), Real.sin (2 * Real.pi * (m : ℕ) / 7))

/-- The regular heptagon plus its center lies in the unit disk and has least triangle area alpha8. -/
theorem disk_eight_attained :
    InDisk W ∧ leastArea W = 1 / 2 * Real.sin (Real.pi / 7) := by
  sorry

end Disk8
