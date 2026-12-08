/-
F9/Checks.lean, with `F9/ChecksTri.lean` and `F9/ChecksAlg.lean`: every finite fact of the lower-bound slice,
decided by the kernel (`decide +kernel`) from the lists of `F9/WData.lean` with the operations of `F9/Comp.lean`.
This file: the definitions and the interval facts; `ChecksTri`: the 84 triangles; `ChecksAlg`: the two field
identities. Core Lean only (no Mathlib import), so that the
heavy kernel work runs in a small process. The real-number arguments that use these facts are in `F9/Root.lean`
and `F9/Witness.lean`.

The definitions that need the data (`fsig`, `sigP`, `checkS`, `HP`, the bracket ends `bLo`, `bHi`) are here
because `WData` imports `Comp`.
-/
import F9.WData

/- Check one declaration at a time, so that the memory of each kernel run is released before the next. -/
set_option Elab.async false

namespace F9
open QP

/-! ### The bracket of the root of P9 -/

def bLo : Rat := 640647523079416 / 10 ^ 16
def bHi : Rat := 640647523079418 / 10 ^ 16

theorem P9L_left_pos : 0 < (bound bLo bLo P9L).1 := by decide +kernel
theorem P9L_right_neg : (bound bHi bHi P9L).2 < 0 := by decide +kernel
theorem dP9L_neg : (bound bLo bHi (deriv P9L)).2 < 0 := by decide +kernel
theorem bLo_nonneg : (0 : Rat) ≤ bLo := by decide +kernel
theorem bLo_le_bHi : bLo ≤ bHi := by decide +kernel

/-! ### The generator c: a sign change of Qc on [cLo, cHi] -/

theorem Qc_lo_neg : (bound cLo cLo Qc).2 < 0 := by decide +kernel
theorem Qc_hi_pos : 0 < (bound cHi cHi Qc).1 := by decide +kernel
theorem cLo_nonneg : (0 : Rat) ≤ cLo := by decide +kernel
theorem cLo_le_cHi : cLo ≤ cHi := by decide +kernel

/-! ### The triangles: definitions, the tie 048, m > 0 -/

/-- Doubled signed area, modulo `Qc`. -/
def fsig (x1 y1 x2 y2 x3 y3 : QP) : QP :=
  sub (fmul Qc (sub x2 x1) (sub y3 y1)) (fmul Qc (sub x3 x1) (sub y2 y1))

def sigP (i j k : Fin 9) : QP := fsig (XP i) (YP i) (XP j) (YP j) (XP k) (YP k)

/-- One triangle's check: a tie (doubled area ±m exactly) or strictly larger than m in absolute value. -/
def checkS (s : QP) : Bool :=
  decide (trim s = trim mP) || decide (trim s = trim (neg mP)) ||
    decide (0 < (bound cLo cHi (sub s mP)).1) || decide (0 < (bound cLo cHi (sub (neg s) mP)).1)

theorem tie048 : trim (sigP 0 4 8) = trim mP := by decide +kernel
theorem m_pos_bound : 0 < (bound cLo cHi mP).1 := by decide +kernel

/-! ### The hull's doubled area and the value -/

/-- Doubled area of the octagon, as the fan from the interior point 8 (counterclockwise hull 0..7). -/
def HP : QP :=
  add (sigP 8 0 1) (add (sigP 8 1 2) (add (sigP 8 2 3) (add (sigP 8 3 4)
    (add (sigP 8 4 5) (add (sigP 8 5 6) (add (sigP 8 6 7) (sigP 8 7 0)))))))

theorem H_pos_bound : 0 < (bound cLo cHi HP).1 := by decide +kernel
theorem alpha_lo : bLo < (bound cLo cHi alphaP).1 := by decide +kernel
theorem alpha_hi : (bound cLo cHi alphaP).2 < bHi := by decide +kernel

end F9
