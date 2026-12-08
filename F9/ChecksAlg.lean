/-
F9/ChecksAlg.lean: the two field identities of the lower-bound slice, decided by the kernel:
m = alpha * H and P9(alpha) = 0, both modulo `Qc`. Core Lean only (no Mathlib import).
-/
import F9.Checks

/- Check one declaration at a time, so that the memory of each kernel run is released before the next. -/
set_option Elab.async false

namespace F9
open QP

theorem m_eq_alpha_H : trim (fmul Qc alphaP HP) = trim mP := by decide +kernel
theorem P9_alpha_zero : trim (fhorner Qc P9L alphaP) = [] := by decide +kernel

end F9
