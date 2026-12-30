/-
ExactShare/CertsCheck4.lean: the kernel evaluates the checker on certificates, part 4 of 4.
-/
import ExactShare.Checker

namespace AreaShare

theorem cert11_ok : certOK 11 cert11 = true := by decide +kernel
theorem cert64_ok : certOK 64 cert64 = true := by decide +kernel
theorem cert79_ok : certOK 79 cert79 = true := by decide +kernel
theorem cert200_ok : certOK 200 cert200 = true := by decide +kernel
theorem cert222_ok : certOK 222 cert222 = true := by decide +kernel
theorem cert448_ok : certOK 448 cert448 = true := by decide +kernel
theorem cert508_ok : certOK 508 cert508 = true := by decide +kernel
theorem cert513_ok : certOK 513 cert513 = true := by decide +kernel
theorem cert567_ok : certOK 567 cert567 = true := by decide +kernel
theorem cert800_ok : certOK 800 cert800 = true := by decide +kernel
theorem cert821_ok : certOK 821 cert821 = true := by decide +kernel
theorem cert928_ok : certOK 928 cert928 = true := by decide +kernel
theorem cert951_ok : certOK 951 cert951 = true := by decide +kernel
theorem cert1008_ok : certOK 1008 cert1008 = true := by decide +kernel
theorem cert1022_ok : certOK 1022 cert1022 = true := by decide +kernel

end AreaShare
