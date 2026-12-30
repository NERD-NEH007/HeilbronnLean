/-
ExactShare/CertsCheck1.lean: the kernel evaluates the checker on certificates, part 1 of 4.
-/
import ExactShare.Checker

namespace AreaShare

theorem cert1_ok : certOK 1 cert1 = true := by decide +kernel
theorem cert15_ok : certOK 15 cert15 = true := by decide +kernel
theorem cert72_ok : certOK 72 cert72 = true := by decide +kernel
theorem cert95_ok : certOK 95 cert95 = true := by decide +kernel
theorem cert202_ok : certOK 202 cert202 = true := by decide +kernel
theorem cert223_ok : certOK 223 cert223 = true := by decide +kernel
theorem cert456_ok : certOK 456 cert456 = true := by decide +kernel
theorem cert510_ok : certOK 510 cert510 = true := by decide +kernel
theorem cert515_ok : certOK 515 cert515 = true := by decide +kernel
theorem cert575_ok : certOK 575 cert575 = true := by decide +kernel
theorem cert801_ok : certOK 801 cert801 = true := by decide +kernel
theorem cert823_ok : certOK 823 cert823 = true := by decide +kernel
theorem cert944_ok : certOK 944 cert944 = true := by decide +kernel
theorem cert959_ok : certOK 959 cert959 = true := by decide +kernel
theorem cert1012_ok : certOK 1012 cert1012 = true := by decide +kernel
theorem cert1023_ok : certOK 1023 cert1023 = true := by decide +kernel

end AreaShare
