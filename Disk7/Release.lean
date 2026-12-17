/-
Disk7/Release.lean: `disk_seven_attained` of `Disk7/Statement.lean`, restated word for word, tied to the pinned
statement by `rfl` on its type, and closed by `Disk7.disk_seven_attained_proof` (Disk7/Main.lean), with no `sorry`.
-/
import Disk7.Main

namespace Disk7.Release
open Disk7

theorem disk_seven_attained :
    InDisk W ∧ leastArea W = 2 * Real.sin (2 * Real.pi / 7) * Real.sin (Real.pi / 7) ^ 2 :=
  Disk7.disk_seven_attained_proof

example : (type_of% @Disk7.Release.disk_seven_attained) = (type_of% @Disk7.disk_seven_attained) := rfl

end Disk7.Release
