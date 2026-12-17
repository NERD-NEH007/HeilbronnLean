/-
F11/Config.lean: Cantrell's eleven points, in integer coordinates `cq` (hull area 282) and rescaled `pC`
(x divided by 282, hull area 1), with the integer determinant `isig` and `sig_pC : sig (pC ·) = isig (cq ·) / 282`.
The hull is the octagon on points 0, 1, 3, 7, 10, 9, 6, 2 (`H`); points 4, 5, 8 are interior.
-/
import F11.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace F11
open F9

/-- Cantrell's eleven points, integer coordinates. -/
def cq : Fin 11 → ℤ × ℤ :=
  ![(6, 0), (12, 0), (0, 4), (18, 4), (6, 8), (12, 8), (0, 12), (18, 12), (9, 14), (3, 18), (15, 18)]

/-- Twice the signed area over the integers (the same formula as `F9.sig`). -/
def isig (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

/-- The rescaled configuration: `x / 282`, `y`. Its hull has area 1. -/
noncomputable def pC (i : Fin 11) : ℝ × ℝ := (((cq i).1 : ℝ) / 282, ((cq i).2 : ℝ))

theorem sig_pC (i j k : Fin 11) :
    sig (pC i) (pC j) (pC k) = (isig (cq i) (cq j) (cq k) : ℝ) / 282 := by
  simp only [sig, pC, isig]
  push_cast
  ring

/-- The hull octagon, counterclockwise. -/
def H : Fin 8 → Fin 11 := ![0, 1, 3, 7, 10, 9, 6, 2]

end F11
