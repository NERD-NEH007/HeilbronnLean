/-
F11/Main.lean: `cantrell_admissible_proof` (score 2/47 is admissible: `pC` has hull area 1 and `minTri pC = 2 · 2/47`)
and `cantrell_eleven_proof` (2/47 ≤ h_convex 11, since admissible scores are bounded by 1).
-/
import F11.Tri
import F11.Hull

namespace F11
open F9

theorem cantrell_admissible_proof : AdmissibleScore 11 (2 / 47) :=
  ⟨by norm_num, by norm_num, pC, volume_pC, minTri_pC⟩

theorem cantrell_eleven_proof : (2 : ℝ) / 47 ≤ h_convex 11 :=
  le_csSup ⟨1, fun _ hr => hr.2.1⟩ cantrell_admissible_proof

end F11
