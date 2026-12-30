/-
ExactShare/CertsCheck3.lean: the kernel evaluates the checker on certificates, part 3 of 4.
-/
import ExactShare.Checker

namespace AreaShare

theorem cert7_ok : certOK 7 cert7 = true := by decide +kernel
theorem cert63_ok : certOK 63 cert63 = true := by decide +kernel
theorem cert75_ok : certOK 75 cert75 = true := by decide +kernel
theorem cert192_ok : certOK 192 cert192 = true := by decide +kernel
theorem cert218_ok : certOK 218 cert218 = true := by decide +kernel
theorem cert255_ok : certOK 255 cert255 = true := by decide +kernel
theorem cert504_ok : certOK 504 cert504 = true := by decide +kernel
theorem cert512_ok : certOK 512 cert512 = true := by decide +kernel
theorem cert551_ok : certOK 551 cert551 = true := by decide +kernel
theorem cert769_ok : certOK 769 cert769 = true := by decide +kernel
theorem cert807_ok : certOK 807 cert807 = true := by decide +kernel
theorem cert896_ok : certOK 896 cert896 = true := by decide +kernel
theorem cert949_ok : certOK 949 cert949 = true := by decide +kernel
theorem cert992_ok : certOK 992 cert992 = true := by decide +kernel
theorem cert1020_ok : certOK 1020 cert1020 = true := by decide +kernel

end AreaShare
