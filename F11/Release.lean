/-
F11/Release.lean: the two theorems of `F11/Statement.lean`, restated word for word, each tied to the pinned
statement by `rfl` on its type, and closed by the proofs in F11/Main.lean, with no `sorry`.
-/
import F11.Main

namespace F11.Release
open F11

theorem cantrell_admissible : F9.AdmissibleScore 11 (2 / 47) := F11.cantrell_admissible_proof

theorem cantrell_eleven : (2 : ℝ) / 47 ≤ F9.h_convex 11 := F11.cantrell_eleven_proof

example : (type_of% @F11.Release.cantrell_admissible) = (type_of% @F11.cantrell_admissible) := rfl
example : (type_of% @F11.Release.cantrell_eleven) = (type_of% @F11.cantrell_eleven) := rfl

end F11.Release
