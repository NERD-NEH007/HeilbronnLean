/-
ExactShare/CertsCheck2.lean: the kernel evaluates the checker on certificates, part 2 of 4.
-/
import ExactShare.Checker

namespace AreaShare

theorem cert3_ok : certOK 3 cert3 = true := by decide +kernel
theorem cert31_ok : certOK 31 cert31 = true := by decide +kernel
theorem cert74_ok : certOK 74 cert74 = true := by decide +kernel
theorem cert127_ok : certOK 127 cert127 = true := by decide +kernel
theorem cert216_ok : certOK 216 cert216 = true := by decide +kernel
theorem cert254_ok : certOK 254 cert254 = true := by decide +kernel
theorem cert472_ok : certOK 472 cert472 = true := by decide +kernel
theorem cert511_ok : certOK 511 cert511 = true := by decide +kernel
theorem cert519_ok : certOK 519 cert519 = true := by decide +kernel
theorem cert768_ok : certOK 768 cert768 = true := by decide +kernel
theorem cert805_ok : certOK 805 cert805 = true := by decide +kernel
theorem cert831_ok : certOK 831 cert831 = true := by decide +kernel
theorem cert948_ok : certOK 948 cert948 = true := by decide +kernel
theorem cert960_ok : certOK 960 cert960 = true := by decide +kernel
theorem cert1016_ok : certOK 1016 cert1016 = true := by decide +kernel

end AreaShare
