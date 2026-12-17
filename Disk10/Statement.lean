/-
Disk10/Statement.lean: ten points in the closed unit disk can have least triangle area
alpha10 = 2 sin^2(pi/9) sin(2 pi/9), attained by the regular nonagon plus its center.

The determinant and the 120 triples are the library's own: `F9.sig` (twice the signed area,
D(p, q, r) = det(q - p, r - p)) and `F9.triples`, both from the pinned `F9/Statement.lean`.
Only Mathlib's `Real.sin`, `Real.cos`, `Real.pi` appear; there are no decimal constants.
The proof is in `Disk10/Release.lean`; the `sorry` below is the pinned placeholder.
-/
import F9.Statement

namespace Disk10
open Real

/-- Ten points in the plane. -/
abbrev Config10 := Fin 10 → ℝ × ℝ

/-- Every point lies in the closed unit disk. -/
def InDisk (X : Config10) : Prop := ∀ i, (X i).1 ^ 2 + (X i).2 ^ 2 ≤ 1

/-- The 120 triples `i < j < k` of `Fin 10` are nonempty. -/
theorem triples_nonempty : (F9.triples 10).Nonempty :=
  ⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩

/-- The least triangle area: the minimum over the 120 triples `i < j < k` of `|D(X i, X j, X k)| / 2`. -/
noncomputable def leastArea (X : Config10) : ℝ :=
  (F9.triples 10).inf' triples_nonempty fun t => |F9.sig (X t.1) (X t.2.1) (X t.2.2)| / 2

/-- The regular nonagon `W m = (cos (2πm/9), sin (2πm/9))`, `m = 0..8`, plus its center `W 9 = (0, 0)`. -/
noncomputable def W (m : Fin 10) : ℝ × ℝ :=
  if (m : ℕ) = 9 then (0, 0)
  else (Real.cos (2 * Real.pi * (m : ℕ) / 9), Real.sin (2 * Real.pi * (m : ℕ) / 9))

/-- The nonagon plus its center lies in the unit disk and has least triangle area alpha10. -/
theorem disk_ten_attained :
    InDisk W ∧ leastArea W = 2 * Real.sin (Real.pi / 9) ^ 2 * Real.sin (2 * Real.pi / 9) := by
  sorry

end Disk10

