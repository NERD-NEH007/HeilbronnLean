/-
F9/QPoly.lean: soundness of the computable core `F9/Comp.lean` over the reals.

`Comp` holds polynomials over ℚ as coefficient lists (lowest degree first) and their computable operations, so that
the kernel decides identities and interval bounds by exact rational arithmetic (`decide +kernel`, in `F9/Checks.lean`).
Here each operation gets one soundness lemma about `eval` into ℝ, proved once:
  * `eval_add`, `eval_smul`, `eval_neg`, `eval_sub`, `eval_mul`, `eval_shift`, `eval_trim`;
  * `eval_modBy`, `eval_fmul`, `eval_fhorner`: reducing by `q` keeps the value at every root of `q`. The reduction
    is only ever used through these lemmas, so it needs no correctness proof of its own: if it reduced badly, a
    later `decide` would fail;
  * `bound_sound`: interval Horner bounds for `lo ≤ x ≤ hi` with `0 ≤ lo`;
  * `hasDerivAt_eval`, `continuous_eval`.
-/
import F9.Comp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace F9
namespace QP

/-- Value at a real point (Horner). -/
noncomputable def eval : QP → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * eval p x

@[simp] theorem eval_nil (x : ℝ) : eval [] x = 0 := rfl

@[simp] theorem eval_cons (a : ℚ) (p : QP) (x : ℝ) : eval (a :: p) x = a + x * eval p x := rfl

theorem eval_add (p q : QP) (x : ℝ) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, eval_cons, ih]; push_cast; ring

theorem eval_smul (c : ℚ) (p : QP) (x : ℝ) : eval (smul c p) x = c * eval p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    simp only [smul, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem eval_neg (p : QP) (x : ℝ) : eval (neg p) x = - eval p x := by
  simp only [neg, eval_smul]; push_cast; ring

theorem eval_sub (p q : QP) (x : ℝ) : eval (sub p q) x = eval p x - eval q x := by
  simp only [sub, eval_add, eval_neg]; ring

theorem eval_mul (p q : QP) (x : ℝ) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, eval_add, eval_smul, eval_cons, ih]; push_cast; ring

theorem eval_shift (k : ℕ) (p : QP) (x : ℝ) : eval (shift k p) x = x ^ k * eval p x := by
  induction k with
  | zero => simp [shift]
  | succ k ih => simp only [shift, eval_cons, ih]; push_cast; ring

theorem eval_trim (p : QP) (x : ℝ) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    split_ifs with h
    · rw [eval_cons, ← ih, h.1, h.2]; simp
    · rw [eval_cons, eval_cons, ih]

theorem eval_modStep (q p : QP) (x : ℝ) (hq : eval q x = 0) : eval (modStep q p) x = eval p x := by
  unfold modStep
  split_ifs
  · rw [eval_trim, eval_sub, eval_smul, eval_shift, hq]; ring
  · rfl

theorem eval_modBy (q : QP) (n : ℕ) (p : QP) (x : ℝ) (hq : eval q x = 0) :
    eval (modBy q n p) x = eval p x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [modBy]; rw [ih, eval_modStep q p x hq]

theorem eval_fmul (q a b : QP) (x : ℝ) (hq : eval q x = 0) :
    eval (fmul q a b) x = eval a x * eval b x := by
  simp only [fmul]; rw [eval_modBy q _ _ x hq, eval_mul]

theorem eval_fhorner (q ks a : QP) (x : ℝ) (hq : eval q x = 0) :
    eval (fhorner q ks a) x = eval ks (eval a x) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [fhorner, eval_add, eval_fmul q _ _ x hq, ih, eval_cons, eval_nil]; ring

/-! ### Interval Horner bounds, for `0 ≤ lo ≤ x ≤ hi` -/

private theorem lo_aux (lo hi l m : ℚ) (x e : ℝ) (hx0 : 0 ≤ x) (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi)
    (h1 : (l : ℝ) ≤ e) (hm1 : m ≤ lo * l) (hm2 : m ≤ hi * l) : (m : ℝ) ≤ x * e := by
  have a1 : (m : ℝ) ≤ lo * l := by exact_mod_cast hm1
  have a2 : (m : ℝ) ≤ hi * l := by exact_mod_cast hm2
  have hxl : x * (l : ℝ) ≤ x * e := mul_le_mul_of_nonneg_left h1 hx0
  rcases le_total 0 (l : ℝ) with hl0 | hl0
  · have := mul_le_mul_of_nonneg_right hl hl0
    linarith
  · have := mul_le_mul_of_nonpos_right hh hl0
    linarith

private theorem hi_aux (lo hi u m : ℚ) (x e : ℝ) (hx0 : 0 ≤ x) (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi)
    (h2 : e ≤ (u : ℝ)) (hm1 : lo * u ≤ m) (hm2 : hi * u ≤ m) : x * e ≤ (m : ℝ) := by
  have a1 : (lo : ℝ) * u ≤ m := by exact_mod_cast hm1
  have a2 : (hi : ℝ) * u ≤ m := by exact_mod_cast hm2
  have hxu : x * e ≤ x * (u : ℝ) := mul_le_mul_of_nonneg_left h2 hx0
  rcases le_total 0 (u : ℝ) with hu0 | hu0
  · have := mul_le_mul_of_nonneg_right hh hu0
    linarith
  · have := mul_le_mul_of_nonpos_right hl hu0
    linarith

theorem bound_sound (lo hi : ℚ) (p : QP) (x : ℝ) (h0 : (0 : ℝ) ≤ lo) (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi) :
    ((bound lo hi p).1 : ℝ) ≤ eval p x ∧ eval p x ≤ ((bound lo hi p).2 : ℝ) := by
  induction p with
  | nil => simp [bound]
  | cons a p ih =>
    obtain ⟨h1, h2⟩ := ih
    have hx0 : (0 : ℝ) ≤ x := le_trans h0 hl
    have k1 := lo_aux lo hi _ _ x (eval p x) hx0 hl hh h1 (rmin_le_left _ _) (rmin_le_right _ _)
    have k2 := hi_aux lo hi _ _ x (eval p x) hx0 hl hh h2 (le_rmax_left _ _) (le_rmax_right _ _)
    constructor
    · simp only [bound, eval_cons, Rat.cast_add]
      linarith
    · simp only [bound, eval_cons, Rat.cast_add]
      linarith

/-! ### Derivative and continuity -/

theorem hasDerivAt_eval (p : QP) (x : ℝ) : HasDerivAt (fun y => eval p y) (eval (QP.deriv p) x) x := by
  induction p with
  | nil =>
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  | cons a p ih =>
    have h : HasDerivAt (fun y : ℝ => (a : ℝ) + y * eval p y) (0 + (1 * eval p x + x * eval (QP.deriv p) x)) x :=
      HasDerivAt.add (hasDerivAt_const x (a : ℝ)) (HasDerivAt.mul (hasDerivAt_id' x) ih)
    have e : eval (QP.deriv (a :: p)) x = 0 + (1 * eval p x + x * eval (QP.deriv p) x) := by
      simp only [QP.deriv, eval_add, eval_cons]; push_cast; ring
    rw [e]
    exact h

theorem continuous_eval (p : QP) : Continuous (fun y => eval p y) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_eval p x).continuousAt

end QP
end F9
