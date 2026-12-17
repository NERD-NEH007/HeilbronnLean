/-
Disk8/Release.lean: `disk_eight_attained` of `Disk8/Statement.lean`, restated word for word, tied to the pinned
statement by `rfl` on its type, and closed by `Disk8.disk_eight_attained_proof` (Disk8/Main.lean), with no `sorry`.
-/
import Disk8.Main

namespace Disk8.Release
open Disk8

theorem disk_eight_attained :
    InDisk W ∧ leastArea W = 1 / 2 * Real.sin (Real.pi / 7) :=
  Disk8.disk_eight_attained_proof

example : (type_of% @Disk8.Release.disk_eight_attained) = (type_of% @Disk8.disk_eight_attained) := rfl

end Disk8.Release
