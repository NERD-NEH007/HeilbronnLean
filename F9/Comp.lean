/-
F9/Comp.lean: the computable core of the F9 proof (core Lean only: no Mathlib import).

Polynomials over the rationals as coefficient lists (lowest degree first), computable, so that the kernel decides
identities and interval bounds by exact rational arithmetic (`decide +kernel`); no floating point, no `native_decide`.
The soundness lemmas about the value of these lists at a real point are in `F9/QPoly.lean`.
-/

namespace F9

/-- A polynomial over the rationals: coefficient list, lowest degree first. -/
abbrev QP := List Rat

namespace QP

def add : QP → QP → QP
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : Rat) (p : QP) : QP := p.map (c * ·)

def neg (p : QP) : QP := smul (-1) p

def sub (p q : QP) : QP := add p (neg q)

def mul : QP → QP → QP
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- `x ^ k * p`. -/
def shift : Nat → QP → QP
  | 0, p => p
  | k + 1, p => 0 :: shift k p

/-- Drop trailing zero coefficients. -/
def trim : QP → QP
  | [] => []
  | a :: p => if trim p = [] ∧ a = 0 then [] else a :: trim p

/-- One reduction step by `q`: if `p` is at least as long, subtract `(lead p / lead q) * x ^ (len p - len q) * q`,
trim. (So a trimmed `p` ends shorter than `q`: degree below the degree of `q`.) -/
def modStep (q p : QP) : QP :=
  if q.length ≤ p.length then
    trim (sub p (smul (p.getLast! / q.getLast!) (shift (p.length - q.length) q)))
  else p

/-- Reduction by `q` with fuel. -/
def modBy (q : QP) : Nat → QP → QP
  | 0, p => p
  | n + 1, p => modBy q n (modStep q p)

/-- Product modulo `q`: multiply, then reduce (fuel = the product's length). -/
def fmul (q a b : QP) : QP := let p := mul a b; modBy q p.length p

/-- Lower and upper bounds of the value of `p` on `[lo, hi]`, assuming `0 ≤ lo` (interval Horner). -/
def bound (lo hi : Rat) : QP → Rat × Rat
  | [] => (0, 0)
  | a :: p => (a + min (lo * (bound lo hi p).1) (hi * (bound lo hi p).1),
               a + max (lo * (bound lo hi p).2) (hi * (bound lo hi p).2))

/-! The order facts about `min` and `max` that the soundness proof of `bound` uses. -/

theorem rmin_le_left (a b : Rat) : min a b ≤ a := by
  rw [Rat.min_def]; split
  · exact Rat.le_refl
  · exact Rat.le_total.resolve_left ‹_›

theorem rmin_le_right (a b : Rat) : min a b ≤ b := by
  rw [Rat.min_def]; split
  · assumption
  · exact Rat.le_refl

theorem le_rmax_left (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]; split
  · assumption
  · exact Rat.le_refl

theorem le_rmax_right (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]; split
  · exact Rat.le_refl
  · exact Rat.le_total.resolve_left ‹_›

/-- Formal derivative (as a list; not normalized). -/
def deriv : QP → QP
  | [] => []
  | _ :: p => add p (0 :: deriv p)

/-- Horner evaluation of a rational polynomial `ks` at an element `a`, modulo `q`. -/
def fhorner (q : QP) : QP → QP → QP
  | [], _ => []
  | k :: ks, a => add [k] (fmul q a (fhorner q ks a))

end QP
end F9
