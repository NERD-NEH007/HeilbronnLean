/-
Disk10/Release.lean: `disk_ten_attained` of `Disk10/Statement.lean`, restated word for word, tied to the pinned
statement by `rfl` on its type, and closed by `Disk10.disk_ten_attained_proof` (Disk10/Main.lean), with no `sorry`.
-/
import Disk10.Main

namespace Disk10.Release
open Disk10

theorem disk_ten_attained :
    InDisk W ∧ leastArea W = 2 * Real.sin (Real.pi / 9) ^ 2 * Real.sin (2 * Real.pi / 9) :=
  Disk10.disk_ten_attained_proof

example : (type_of% @Disk10.Release.disk_ten_attained) = (type_of% @Disk10.disk_ten_attained) := rfl

end Disk10.Release

