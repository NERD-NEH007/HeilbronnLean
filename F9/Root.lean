/-
F9/Root.lean: the degree-14 polynomial P9 has exactly one root in (640647523079416/10^16, 640647523079418/10^16).
Existence: P9 > 0 at the left end and < 0 at the right end (kernel-decided interval bounds), then the intermediate
value theorem. Uniqueness: P9' < 0 on the closed bracket (kernel-decided interval bound), so P9 is strictly
decreasing there. Same plan as Stead's `V8.lean` (sign change plus monotonicity), with the bounds decided by the
kernel from `QP.bound` (in `F9/Checks.lean`) instead of termwise `nlinarith`.
-/
import F9.Checks
import F9.QPoly
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace F9
open QP

theorem P9L_strictAntiOn : StrictAntiOn (fun x => eval P9L x) (Set.Icc (bLo : ℝ) bHi) := by
  have h0 : (0 : ℝ) ≤ bLo := by exact_mod_cast bLo_nonneg
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_eval P9L).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_eval P9L x).deriv]
  exact lt_of_le_of_lt (bound_sound bLo bHi (QP.deriv P9L) x h0 hx.1.le hx.2.le).2 (by exact_mod_cast dP9L_neg)

theorem P9L_root_existsUnique :
    ∃! x : ℝ, (bLo : ℝ) < x ∧ x < bHi ∧ eval P9L x = 0 := by
  have h0 : (0 : ℝ) ≤ bLo := by exact_mod_cast bLo_nonneg
  have hab : (bLo : ℝ) ≤ bHi := by exact_mod_cast bLo_le_bHi
  have hl : 0 < eval P9L bLo :=
    lt_of_lt_of_le (by exact_mod_cast P9L_left_pos) (bound_sound bLo bLo P9L bLo h0 le_rfl le_rfl).1
  have hr : eval P9L bHi < 0 :=
    lt_of_le_of_lt (bound_sound bHi bHi P9L bHi (h0.trans hab) le_rfl le_rfl).2 (by exact_mod_cast P9L_right_neg)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab (continuous_eval P9L).continuousOn ⟨hr.le, hl.le⟩
  have hx0' : eval P9L x = 0 := hx0
  have hxl : (bLo : ℝ) < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hxr : x < bHi := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  refine ⟨x, ⟨hxl, hxr, hx0'⟩, ?_⟩
  rintro y ⟨hyl, hyr, hy0⟩
  exact P9L_strictAntiOn.injOn ⟨hyl.le, hyr.le⟩ ⟨hxl.le, hxr.le⟩
    (show eval P9L y = eval P9L x by rw [hy0, hx0'])

end F9
