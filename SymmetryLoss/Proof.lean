/-
SymmetryLoss/Proof.lean: proofs of the pinned statements of `SymmetryLoss/Statement.lean`.

* S1: integer arithmetic in the kernel, as in `AreaShare/Proof.lean`.
* S2: four times each doubled area of `threeSix` is an integer quadratic form, and the total is `27 / 4 * hh ^ 2`. A
  bisection of three faces of the cube `max(|x|, |a|, |b|) = 1` (`cover`, integer interval arithmetic, `cover_sound`)
  is run by the kernel with `decide +kernel`; each box passes when `10 |form| ≤ 3 hh` for one form.
* S3: the rotation, the conjugation and the half-turn act on the indices as permutations. A permutation of prime order
  `q` moves the points in cycles of length `q`, so nine points leave only the rotation orders 3 (the family of S2) and 9
  (the regular nonagon), once collinear cases are removed.
* S4: the points `(j, j² mod q)` for a prime `n < q ≤ 2n`, Vandermonde modulo `q`, and the scatter identity.
* S5: a rotation of order at least three makes the scatter isotropic, and two adjacent gaps of one orbit give a small
  triangle.
-/
import SymmetryLoss.Statement
import AreaShare.Proof
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace SymmetryLoss
open AreaShare

/-! ### S1 -/

theorem totalZ_z9 : totalZ z9 = 87725254160 := by decide +kernel
theorem least_z9 : ∀ i j k : Fin 9, i < j → j < k → 76317696 ≤ dblZ (z9 i) (z9 j) (z9 k) ^ 2 := by
  decide +kernel

theorem z9_feasible_proof : Feasible (ofInt z9) (1 / 1150) :=
  feasible_of_int z9 _ _ totalZ_z9 (by norm_num) least_z9 _ (by norm_num)

theorem C_nine_proof : (1 : ℝ) / 1150 ≤ C 9 := le_C (by norm_num) z9_feasible_proof

/-! ### S2 -/

/-- Quadratic form with coefficients `(xx, aa, bb, xa, xb, ab)`. -/
structure Form where
  (xx aa bb xa xb ab : ℤ)

/-- Value of a form at a real point. -/
def Form.val (q : Form) (x a b : ℝ) : ℝ :=
  q.xx * x ^ 2 + q.aa * a ^ 2 + q.bb * b ^ 2 + q.xa * (x * a) + q.xb * (x * b) + q.ab * (a * b)

/-- `27 / 4` times the square of this form is the total. -/
def hh (x a b : ℝ) : ℝ := x ^ 2 + 2 * a ^ 2 + 6 * b ^ 2

/-- Four times the doubled areas used by the cover, each with one triple that has it. -/
def forms : List ((Fin 9 × Fin 9 × Fin 9) × Form) :=
  [((0, 3, 7), ⟨0, 2, -6, -2, 2, 4⟩), ((0, 3, 8), ⟨0, -2, 6, 2, 2, 4⟩),
   ((0, 5, 7), ⟨0, -2, 6, -4, -4, 4⟩), ((0, 4, 8), ⟨0, 2, -6, 4, -4, 4⟩),
   ((0, 3, 5), ⟨0, -2, -6, 2, 6, 0⟩), ((0, 3, 4), ⟨0, 2, 6, -2, 6, 0⟩),
   ((0, 3, 6), ⟨0, 0, 0, 0, 8, -8⟩), ((0, 4, 7), ⟨0, 0, 0, 0, -4, -8⟩),
   ((0, 1, 3), ⟨2, 0, 0, -2, -6, 0⟩), ((0, 1, 4), ⟨2, 0, 0, -2, 6, 0⟩),
   ((0, 1, 5), ⟨2, 0, 0, 4, 0, 0⟩), ((0, 4, 5), ⟨0, 2, 6, 4, 0, 0⟩),
   ((0, 1, 2), ⟨6, 0, 0, 0, 0, 0⟩), ((3, 4, 8), ⟨0, 6, -6, 0, 0, 0⟩),
   ((3, 4, 6), ⟨0, 0, 12, 0, 0, 12⟩), ((3, 4, 7), ⟨0, 0, 12, 0, 0, -12⟩)]

/-- A box with integer ends. -/
structure Box where
  (x₀ x₁ a₀ a₁ b₀ b₁ : ℤ)

def Box.Mem (B : Box) (x a b : ℝ) : Prop :=
  ((B.x₀ : ℝ) ≤ x ∧ x ≤ B.x₁) ∧ ((B.a₀ : ℝ) ≤ a ∧ a ≤ B.a₁) ∧ ((B.b₀ : ℝ) ≤ b ∧ b ≤ B.b₁)

/-- Lower end of the squares of `[u, v]`. -/
def sqLo (u v : ℤ) : ℤ := if 0 ≤ u then u * u else if v ≤ 0 then v * v else 0
/-- Upper end of the squares of `[u, v]`. -/
def sqHi (u v : ℤ) : ℤ := max (u * u) (v * v)
/-- Lower end of the products of `[u, v]` and `[r, t]`. -/
def mulLo (u v r t : ℤ) : ℤ := min (min (u * r) (u * t)) (min (v * r) (v * t))
/-- Upper end of the products of `[u, v]` and `[r, t]`. -/
def mulHi (u v r t : ℤ) : ℤ := max (max (u * r) (u * t)) (max (v * r) (v * t))
/-- Lower end of `c * y` for `y` in `[lo, hi]`. -/
def term (c lo hi : ℤ) : ℤ := if 0 ≤ c then c * lo else c * hi

/-- Lower and upper ends of the six monomials on a box. -/
structure Ends where
  (l₁ h₁ l₂ h₂ l₃ h₃ l₄ h₄ l₅ h₅ l₆ h₆ : ℤ)

def Box.ends (B : Box) : Ends :=
  ⟨sqLo B.x₀ B.x₁, sqHi B.x₀ B.x₁, sqLo B.a₀ B.a₁, sqHi B.a₀ B.a₁, sqLo B.b₀ B.b₁, sqHi B.b₀ B.b₁,
   mulLo B.x₀ B.x₁ B.a₀ B.a₁, mulHi B.x₀ B.x₁ B.a₀ B.a₁, mulLo B.x₀ B.x₁ B.b₀ B.b₁, mulHi B.x₀ B.x₁ B.b₀ B.b₁,
   mulLo B.a₀ B.a₁ B.b₀ B.b₁, mulHi B.a₀ B.a₁ B.b₀ B.b₁⟩

/-- Lower bound of a form on a box. -/
def Form.low (q : Form) (e : Ends) : ℤ :=
  term q.xx e.l₁ e.h₁ + term q.aa e.l₂ e.h₂ + term q.bb e.l₃ e.h₃ + term q.xa e.l₄ e.h₄ + term q.xb e.l₅ e.h₅
    + term q.ab e.l₆ e.h₆

/-- The form `num * hh + sg * den * q`. -/
def comb (num den sg : ℤ) (q : Form) : Form :=
  ⟨num + sg * den * q.xx, 2 * num + sg * den * q.aa, 6 * num + sg * den * q.bb, sg * den * q.xa, sg * den * q.xb,
    sg * den * q.ab⟩

/-- `den * |q| ≤ num * hh` on the whole box, by interval arithmetic. -/
def small (num den : ℤ) (e : Ends) (q : Form) : Bool :=
  decide (0 ≤ (comb num den 1 q).low e) && decide (0 ≤ (comb num den (-1) q).low e)

def Box.left (B : Box) : Box :=
  if B.a₁ - B.a₀ ≤ B.x₁ - B.x₀ ∧ B.b₁ - B.b₀ ≤ B.x₁ - B.x₀ then
    ⟨2 * B.x₀, B.x₀ + B.x₁, 2 * B.a₀, 2 * B.a₁, 2 * B.b₀, 2 * B.b₁⟩
  else if B.b₁ - B.b₀ ≤ B.a₁ - B.a₀ then ⟨2 * B.x₀, 2 * B.x₁, 2 * B.a₀, B.a₀ + B.a₁, 2 * B.b₀, 2 * B.b₁⟩
  else ⟨2 * B.x₀, 2 * B.x₁, 2 * B.a₀, 2 * B.a₁, 2 * B.b₀, B.b₀ + B.b₁⟩

def Box.right (B : Box) : Box :=
  if B.a₁ - B.a₀ ≤ B.x₁ - B.x₀ ∧ B.b₁ - B.b₀ ≤ B.x₁ - B.x₀ then
    ⟨B.x₀ + B.x₁, 2 * B.x₁, 2 * B.a₀, 2 * B.a₁, 2 * B.b₀, 2 * B.b₁⟩
  else if B.b₁ - B.b₀ ≤ B.a₁ - B.a₀ then ⟨2 * B.x₀, 2 * B.x₁, B.a₀ + B.a₁, 2 * B.a₁, 2 * B.b₀, 2 * B.b₁⟩
  else ⟨2 * B.x₀, 2 * B.x₁, 2 * B.a₀, 2 * B.a₁, B.b₀ + B.b₁, 2 * B.b₁⟩

/-- Bisection: every box of the tree passes with one form, within the given depth. -/
def cover (num den : ℤ) : ℕ → Box → Bool
  | 0, B => forms.any fun f => small num den B.ends f.2
  | d + 1, B => (forms.any fun f => small num den B.ends f.2) || (cover num den d B.left && cover num den d B.right)

/-! #### Soundness -/

theorem sqLo_le {u v : ℤ} {x : ℝ} (h₀ : (u : ℝ) ≤ x) (h₁ : x ≤ v) : (sqLo u v : ℝ) ≤ x ^ 2 := by
  unfold sqLo
  split_ifs with h h'
  · have : (0 : ℝ) ≤ u := by exact_mod_cast h
    push_cast; nlinarith
  · have : (v : ℝ) ≤ 0 := by exact_mod_cast h'
    push_cast; nlinarith
  · simpa using sq_nonneg x

theorem le_sqHi {u v : ℤ} {x : ℝ} (h₀ : (u : ℝ) ≤ x) (h₁ : x ≤ v) : x ^ 2 ≤ (sqHi u v : ℝ) := by
  unfold sqHi
  push_cast
  rcases le_total 0 x with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- A linear function on an interval is at least its least end value. -/
theorem min_le_mul {r t y c : ℝ} (h₀ : r ≤ y) (h₁ : y ≤ t) : min (c * r) (c * t) ≤ c * y := by
  rcases le_total 0 c with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₀ h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₁ h)

theorem mul_le_max {r t y c : ℝ} (h₀ : r ≤ y) (h₁ : y ≤ t) : c * y ≤ max (c * r) (c * t) := by
  rcases le_total 0 c with h | h
  · exact (mul_le_mul_of_nonneg_left h₁ h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h₀ h).trans (le_max_left _ _)

theorem mulLo_le {u v r t : ℤ} {x y : ℝ} (h₀ : (u : ℝ) ≤ x) (h₁ : x ≤ v) (k₀ : (r : ℝ) ≤ y) (k₁ : y ≤ t) :
    (mulLo u v r t : ℝ) ≤ x * y := by
  unfold mulLo
  push_cast
  have h := min_le_mul (c := y) h₀ h₁
  rw [mul_comm y, mul_comm y, mul_comm y] at h
  exact (min_le_min (min_le_mul k₀ k₁) (min_le_mul k₀ k₁)).trans h

theorem le_mulHi {u v r t : ℤ} {x y : ℝ} (h₀ : (u : ℝ) ≤ x) (h₁ : x ≤ v) (k₀ : (r : ℝ) ≤ y) (k₁ : y ≤ t) :
    x * y ≤ (mulHi u v r t : ℝ) := by
  unfold mulHi
  push_cast
  have h := mul_le_max (c := y) h₀ h₁
  rw [mul_comm y, mul_comm y, mul_comm y] at h
  exact h.trans (max_le_max (mul_le_max k₀ k₁) (mul_le_max k₀ k₁))

theorem term_le {c lo hi : ℤ} {y : ℝ} (h₀ : (lo : ℝ) ≤ y) (h₁ : y ≤ hi) : (term c lo hi : ℝ) ≤ c * y := by
  unfold term
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left h₀ (by exact_mod_cast h)
  · push_cast
    exact mul_le_mul_of_nonpos_left h₁ (by exact_mod_cast (not_le.1 h).le)

theorem Form.low_le (q : Form) {B : Box} {x a b : ℝ} (h : B.Mem x a b) : (q.low B.ends : ℝ) ≤ q.val x a b := by
  obtain ⟨⟨hx₀, hx₁⟩, ⟨ha₀, ha₁⟩, hb₀, hb₁⟩ := h
  have e₁ := term_le (c := q.xx) (sqLo_le hx₀ hx₁) (le_sqHi hx₀ hx₁)
  have e₂ := term_le (c := q.aa) (sqLo_le ha₀ ha₁) (le_sqHi ha₀ ha₁)
  have e₃ := term_le (c := q.bb) (sqLo_le hb₀ hb₁) (le_sqHi hb₀ hb₁)
  have e₄ := term_le (c := q.xa) (mulLo_le hx₀ hx₁ ha₀ ha₁) (le_mulHi hx₀ hx₁ ha₀ ha₁)
  have e₅ := term_le (c := q.xb) (mulLo_le hx₀ hx₁ hb₀ hb₁) (le_mulHi hx₀ hx₁ hb₀ hb₁)
  have e₆ := term_le (c := q.ab) (mulLo_le ha₀ ha₁ hb₀ hb₁) (le_mulHi ha₀ ha₁ hb₀ hb₁)
  simp only [Form.low, Form.val, Box.ends]
  push_cast
  linarith

/-- What the cover certifies at a point. -/
def Good (num den : ℤ) (x a b : ℝ) : Prop :=
  ∃ f ∈ forms, (den : ℝ) * |f.2.val x a b| ≤ num * hh x a b

theorem good_of_any {num den : ℤ} (hd : 0 ≤ den) {B : Box} {x a b : ℝ} (hB : B.Mem x a b)
    (h : (forms.any fun f => small num den B.ends f.2) = true) : Good num den x a b := by
  obtain ⟨f, hf, hs⟩ := List.any_eq_true.1 h
  refine ⟨f, hf, ?_⟩
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs
  have h₁ := (Int.cast_nonneg (R := ℝ) hs.1).trans ((comb num den 1 f.2).low_le hB)
  have h₂ := (Int.cast_nonneg (R := ℝ) hs.2).trans ((comb num den (-1) f.2).low_le hB)
  have hd' : (0 : ℝ) ≤ den := by exact_mod_cast hd
  rw [← abs_of_nonneg hd', ← abs_mul, abs_le]
  simp only [comb, Form.val, hh] at h₁ h₂ ⊢
  push_cast at h₁ h₂
  constructor <;> linarith

theorem val_smul (q : Form) (c x a b : ℝ) : q.val (c * x) (c * a) (c * b) = c ^ 2 * q.val x a b := by
  simp only [Form.val]; ring

theorem hh_smul (c x a b : ℝ) : hh (c * x) (c * a) (c * b) = c ^ 2 * hh x a b := by
  simp only [hh]; ring

theorem Good.of_smul {num den : ℤ} {c x a b : ℝ} (hc : c ≠ 0) (h : Good num den (c * x) (c * a) (c * b)) :
    Good num den x a b := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, ?_⟩
  have hc2 : 0 < c ^ 2 := by positivity
  rw [val_smul, hh_smul, abs_mul, abs_of_pos hc2] at h
  refine le_of_mul_le_mul_left ?_ hc2
  linarith

theorem Box.mem_left_or_right {B : Box} {x a b : ℝ} (h : B.Mem x a b) :
    B.left.Mem (2 * x) (2 * a) (2 * b) ∨ B.right.Mem (2 * x) (2 * a) (2 * b) := by
  obtain ⟨⟨hx₀, hx₁⟩, ⟨ha₀, ha₁⟩, hb₀, hb₁⟩ := h
  unfold Box.left Box.right
  split_ifs
  · rcases le_total (2 * x) (B.x₀ + B.x₁) with h | h
    · left; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases le_total (2 * a) (B.a₀ + B.a₁) with h | h
    · left; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases le_total (2 * b) (B.b₀ + B.b₁) with h | h
    · left; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; simp only [Box.Mem]; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem cover_sound {num den : ℤ} (hd : 0 ≤ den) : ∀ (d : ℕ) (B : Box), cover num den d B = true →
    ∀ x a b : ℝ, B.Mem x a b → Good num den x a b
  | 0, _, h, _, _, _, hB => good_of_any hd hB h
  | d + 1, B, h, x, a, b, hB => by
    rw [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact good_of_any hd hB h
    · refine Good.of_smul two_ne_zero ?_
      rcases Box.mem_left_or_right hB with h | h
      · exact cover_sound hd d _ hl _ _ _ h
      · exact cover_sound hd d _ hr _ _ _ h

/-! #### The kernel runs, one for each face of the cube `max(|x|, |a|, |b|) = 1` up to sign -/

theorem cover_x : cover 3 10 14 ⟨1, 1, -1, 1, -1, 1⟩ = true := by decide +kernel
theorem cover_a : cover 3 10 15 ⟨-1, 1, 1, 1, -1, 1⟩ = true := by decide +kernel
theorem cover_b : cover 3 10 11 ⟨-1, 1, -1, 1, 1, 1⟩ = true := by decide +kernel

theorem mem_unit {c y : ℝ} (hc : c ≠ 0) (h : |y| ≤ |c|) : -1 ≤ c⁻¹ * y ∧ c⁻¹ * y ≤ 1 := by
  rw [← abs_le, abs_mul, abs_inv]
  have : 0 < |c| := abs_pos.2 hc
  rw [inv_mul_le_iff₀ this, mul_one]
  exact h

theorem good_all {x a b : ℝ} (h : ¬(x = 0 ∧ a = 0 ∧ b = 0)) : Good 3 10 x a b := by
  have key : ∀ c : ℝ, c ≠ 0 → Good 3 10 (c⁻¹ * x) (c⁻¹ * a) (c⁻¹ * b) → Good 3 10 x a b :=
    fun c hc hg => hg.of_smul (inv_ne_zero hc)
  by_cases h₁ : |a| ≤ |x| ∧ |b| ≤ |x|
  · have hx : x ≠ 0 := by
      rintro rfl
      simp only [abs_zero, abs_nonpos_iff] at h₁
      exact h ⟨rfl, h₁⟩
    refine key x hx (cover_sound (by norm_num) _ _ cover_x _ _ _ ?_)
    simp only [Box.Mem, inv_mul_cancel₀ hx]
    push_cast
    exact ⟨⟨le_rfl, le_rfl⟩, mem_unit hx h₁.1, mem_unit hx h₁.2⟩
  by_cases h₂ : |x| ≤ |a| ∧ |b| ≤ |a|
  · have ha : a ≠ 0 := by
      rintro rfl
      simp only [abs_zero, abs_nonpos_iff] at h₂
      exact h ⟨h₂.1, rfl, h₂.2⟩
    refine key a ha (cover_sound (by norm_num) _ _ cover_a _ _ _ ?_)
    simp only [Box.Mem, inv_mul_cancel₀ ha]
    push_cast
    exact ⟨mem_unit ha h₂.1, ⟨le_rfl, le_rfl⟩, mem_unit ha h₂.2⟩
  have h₃ : |x| ≤ |b| ∧ |a| ≤ |b| := by
    rcases le_total |x| |a| with hxa | hxa <;> rcases le_total |x| |b| with hxb | hxb <;>
      rcases le_total |a| |b| with hab | hab <;> first | exact ⟨hxb, hab⟩ | (exfalso; tauto) | skip
    all_goals exact ⟨by linarith, by linarith⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [abs_zero, abs_nonpos_iff] at h₃
    exact h ⟨h₃.1, h₃.2, rfl⟩
  refine key b hb (cover_sound (by norm_num) _ _ cover_b _ _ _ ?_)
  simp only [Box.Mem, inv_mul_cancel₀ hb]
  push_cast
  exact ⟨mem_unit hb h₃.1, mem_unit hb h₃.2, le_rfl, le_rfl⟩

/-- Every listed form is four times the doubled area of its triple. -/
theorem forms_spec : ∀ f ∈ forms, f.1 ∈ triples 9 ∧ ∀ x a b : ℝ,
    4 * dbl (threeSix x a b f.1.1) (threeSix x a b f.1.2.1) (threeSix x a b f.1.2.2) = f.2.val x a b := by
  simp only [forms, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨by decide +kernel, fun x a b => ?_⟩ <;>
    simp [threeSix, dbl, Form.val] <;> ring

theorem total_threeSix (x a b : ℝ) : total (threeSix x a b) = 27 / 4 * hh x a b ^ 2 := by
  rw [total_eq_scatter_proof]
  simp [threeSix, Fin.sum_univ_succ, hh]
  ring

theorem threeSix_upper_proof (x a b s : ℝ) (h : Feasible (threeSix x a b) s) : s ≤ 1 / 1200 := by
  obtain ⟨h₀, h⟩ := h
  rw [total_threeSix] at h₀ h
  have hne : ¬(x = 0 ∧ a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    simp [hh] at h₀
  obtain ⟨f, hf, hb⟩ := good_all hne
  obtain ⟨ht, hv⟩ := forms_spec f hf
  have h1 := h _ ht
  have h2 := hv x a b
  set d := dbl (threeSix x a b f.1.1) (threeSix x a b f.1.2.1) (threeSix x a b f.1.2.2)
  rw [← h2] at hb
  push_cast at hb
  have hH : 0 < hh x a b ^ 2 := by linarith
  have h3 : (10 * |4 * d|) ^ 2 ≤ (3 * hh x a b) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow, sq_abs] at h3
  have h4 : s * hh x a b ^ 2 ≤ 1 / 1200 * hh x a b ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h4 hH

/-! ### Tools for `Feasible` -/

theorem dbl_eq_zero_of_eq {n : ℕ} (p : Fin n → ℝ × ℝ) {i j k : Fin n}
    (h : p i = p j ∨ p j = p k ∨ p i = p k) : dbl (p i) (p j) (p k) = 0 := by
  rcases h with h | h | h <;> rw [h] <;> simp only [dbl] <;> ring

/-- The inequality of `Feasible` for a triple in any order. -/
theorem feasible_any {n : ℕ} {p : Fin n → ℝ × ℝ} {s : ℝ} (h : Feasible p s) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : s * total p ≤ dbl (p i) (p j) (p k) ^ 2 := by
  have key : ∀ a b c : Fin n, a < b → b < c → s * total p ≤ dbl (p a) (p b) (p c) ^ 2 := fun a b c h₁ h₂ =>
    h.2 (a, b, c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩)
  rcases lt_or_gt_of_ne hij with h₁ | h₁ <;> rcases lt_or_gt_of_ne hjk with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hik with h₃ | h₃
  · exact key _ _ _ h₁ h₂
  · exact absurd (h₁.trans h₂) h₃.not_gt
  · exact (key _ _ _ h₃ h₂).trans_eq (by simp only [dbl]; ring)
  · exact (key _ _ _ h₃ h₁).trans_eq (by simp only [dbl]; ring)
  · exact (key _ _ _ h₁ h₃).trans_eq (by simp only [dbl]; ring)
  · exact (key _ _ _ h₂ h₃).trans_eq (by simp only [dbl]; ring)
  · exact absurd (h₂.trans h₁) h₃.not_gt
  · exact (key _ _ _ h₂ h₁).trans_eq (by simp only [dbl]; ring)

/-- A degenerate triple of different indices forces `s ≤ 0`. -/
theorem nonpos_of_dbl_eq_zero {n : ℕ} {p : Fin n → ℝ × ℝ} {s : ℝ} (h : Feasible p s) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h0 : dbl (p i) (p j) (p k) = 0) : s ≤ 0 := by
  have h1 := feasible_any h hij hjk hik
  rw [h0] at h1
  by_contra hs
  have := mul_pos (not_le.1 hs) h.1
  norm_num at h1
  linarith

/-- Repeated points force `s ≤ 0`. -/
theorem nonpos_of_not_injective {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ × ℝ} {s : ℝ} (h : Feasible p s)
    (hp : ¬Function.Injective p) : s ≤ 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hp
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset (Fin n)) := by
    by_contra hall
    push Not at hall
    have h1 : (Finset.univ : Finset (Fin n)).card ≤ ({i, j} : Finset (Fin n)).card :=
      Finset.card_le_card fun x _ => hall x
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := h1.trans Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact nonpos_of_dbl_eq_zero h hne (Ne.symm hk.2) (Ne.symm hk.1) (dbl_eq_zero_of_eq p (Or.inl hij))

/-- The share does not depend on the order of the points. -/
theorem feasible_perm {n : ℕ} {p q : Fin n → ℝ × ℝ} {s : ℝ} (σ : Equiv.Perm (Fin n)) (hq : ∀ i, p i = q (σ i))
    (h : Feasible p s) : Feasible q s := by
  have ht : total p = total q := by
    have e : ∀ f : ℝ × ℝ → ℝ, ∑ i, f (p i) = ∑ i, f (q i) := fun f => by
      simp only [hq]
      exact Equiv.sum_comp σ fun i => f (q i)
    rw [total_eq_scatter_proof, total_eq_scatter_proof, e fun u => u.1 ^ 2, e fun u => u.2 ^ 2, e fun u => u.1,
      e fun u => u.2, e fun u => u.1 * u.2]
  refine ⟨ht ▸ h.1, fun t htr => ?_⟩
  have hlt := (Finset.mem_filter.1 htr).2
  have := feasible_any h (i := σ.symm t.1) (j := σ.symm t.2.1) (k := σ.symm t.2.2)
    (σ.symm.injective.ne hlt.1.ne) (σ.symm.injective.ne hlt.2.ne) (σ.symm.injective.ne (hlt.1.trans hlt.2).ne)
  simpa only [hq, Equiv.apply_symm_apply, ← ht] using this

/-- Stretching the second coordinate does not change the share. -/
theorem feasible_stretch {n : ℕ} {p q : Fin n → ℝ × ℝ} {s c : ℝ} (hc : c ≠ 0) (hq : ∀ i, p i = ((q i).1, c * (q i).2))
    (h : Feasible p s) : Feasible q s := by
  have hd : ∀ i j k, dbl (p i) (p j) (p k) = c * dbl (q i) (q j) (q k) := fun i j k => by
    simp only [hq, dbl]; ring
  have ht : total p = c ^ 2 * total q := by
    simp only [total, hd, mul_pow, Finset.mul_sum]
  have hc2 : 0 < c ^ 2 := by positivity
  obtain ⟨h₀, h⟩ := h
  rw [ht] at h₀ h
  refine ⟨pos_of_mul_pos_right h₀ hc2.le, fun t htr => ?_⟩
  have := h t htr
  rw [hd, mul_pow] at this
  refine le_of_mul_le_mul_left ?_ hc2
  linarith

/-! ### Complex coordinates -/

theorem toC_injective : Function.Injective toC := fun u v h => by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  exact Prod.ext h₁ h₂

/-- The rotation of the group of order `2m`. -/
noncomputable def om (m : ℕ) : ℂ := Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I)

theorem exp_eq_om_pow (m k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * k / m) = om m ^ k := by
  rw [om, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem mem_orbit {m : ℕ} {z w : ℂ} :
    w ∈ orbit m z ↔ ∃ k : ℕ, w = om m ^ k * z ∨ w = om m ^ k * (starRingEnd ℂ) z := by
  simp only [orbit, Set.mem_ofPred_eq, exp_eq_om_pow]

theorem om_pow_self {m : ℕ} (hm : 0 < m) : om m ^ m = 1 := by
  rw [om, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem om_pow_ne_one {m k : ℕ} (hk : 0 < k) (hkm : k < m) : om m ^ k ≠ 1 := by
  intro h
  rw [om, ← Complex.exp_nat_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (hk.trans hkm).ne'
  have h₁ := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat] at h₁
  have h₂ : 2 * Real.pi * (k - n * m) = 0 := by
    field_simp at h₁
    linear_combination h₁
  have h₃ : (k : ℝ) = n * m := sub_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left (by positivity))
  have h₄ : (k : ℤ) = n * m := by exact_mod_cast h₃
  have h₅ : (m : ℤ) ∣ k := ⟨n, by rw [h₄, mul_comm]⟩
  exact absurd (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h₅)) (by omega)

theorem om_ne_zero (m : ℕ) : om m ≠ 0 := Complex.exp_ne_zero _

theorem om_pow_inj {m j k : ℕ} (hj : j < m) (hk : k < m) (h : om m ^ j = om m ^ k) : j = k := by
  have key : ∀ a b : ℕ, a < b → b < m → om m ^ a ≠ om m ^ b := fun a b hab hb e => by
    refine om_pow_ne_one (Nat.sub_pos_of_lt hab) (by omega : b - a < m) (mul_left_cancel₀ (pow_ne_zero a (om_ne_zero m)) ?_)
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, e]
  rcases lt_trichotomy j k with h' | h' | h'
  · exact absurd h (key _ _ h' hk)
  · exact h'
  · exact absurd h.symm (key _ _ h' hj)

theorem norm_om (m : ℕ) : ‖om m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem conj_om (m : ℕ) : (starRingEnd ℂ) (om m) * om m = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; norm_num

theorem conj_om_eq {m : ℕ} (hm : 0 < m) : (starRingEnd ℂ) (om m) = om m ^ (m - 1) := by
  apply mul_right_cancel₀ (om_ne_zero m)
  rw [conj_om, ← pow_succ, Nat.sub_add_cancel hm, om_pow_self hm]

theorem orbit_rot {m : ℕ} {z w : ℂ} (h : w ∈ orbit m z) : om m * w ∈ orbit m z := by
  rw [mem_orbit] at h ⊢
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k + 1, Or.inl (by rw [h, pow_succ]; ring)⟩
  · exact ⟨k + 1, Or.inr (by rw [h, pow_succ]; ring)⟩

theorem orbit_conj {m : ℕ} (hm : 0 < m) {z w : ℂ} (h : w ∈ orbit m z) : (starRingEnd ℂ) w ∈ orbit m z := by
  rw [mem_orbit] at h ⊢
  obtain ⟨k, h | h⟩ := h
  · exact ⟨(m - 1) * k, Or.inr (by rw [h, map_mul, map_pow, conj_om_eq hm, pow_mul])⟩
  · exact ⟨(m - 1) * k, Or.inl (by rw [h, map_mul, map_pow, conj_om_eq hm, pow_mul, Complex.conj_conj])⟩

theorem norm_of_mem_orbit {m : ℕ} {z w : ℂ} (h : w ∈ orbit m z) : ‖w‖ = ‖z‖ := by
  rw [mem_orbit] at h
  obtain ⟨k, h | h⟩ := h <;> simp [h, norm_om]

/-- A map of the plane that keeps the point set moves the indices by a permutation. -/
theorem exists_perm {n : ℕ} {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {f : ℂ → ℂ} (hf : Function.Injective f)
    (h : ∀ i, f (toC (p i)) ∈ Set.range fun i => toC (p i)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, toC (p (σ i)) = f (toC (p i)) := by
  choose g hg using h
  have hinj : Function.Injective g := fun i j hij => by
    have : f (toC (p i)) = f (toC (p j)) := by rw [← hg, ← hg, hij]
    exact hp (toC_injective (hf this))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hg⟩

/-- The doubled area in complex coordinates. -/
theorem dbl_eq_im (p q s : ℝ × ℝ) :
    dbl p q s = ((starRingEnd ℂ) (toC q - toC p) * (toC s - toC p)).im := by
  simp [dbl, toC]
  ring

/-- Three points on a circle around `0`, by the two turning angles. -/
theorem dbl_circle {p q s : ℝ × ℝ} {z : ℂ} {α β : ℝ} (hp : toC p = z)
    (hq : toC q = Complex.exp ((α : ℂ) * Complex.I) * z) (hs : toC s = Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) * z) :
    dbl p q s = ‖z‖ ^ 2 * (Real.sin α + Real.sin β - Real.sin (α + β)) := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hβ : Real.sin β = Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [dbl_eq_im, hp, hq, hs, hz, hβ]
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The three-sine formula. -/
theorem sines_eq (α β : ℝ) : Real.sin α + Real.sin β - Real.sin (α + β) =
    4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin (α / 2 + β / 2) := by
  have h₁ : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have h₂ : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have h₃ : Real.sin (α + β) = 2 * Real.sin (α / 2 + β / 2) * Real.cos (α / 2 + β / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [h₁, h₂, h₃, Real.sin_add, Real.cos_add]
  have c₁ := Real.sin_sq_add_cos_sq (α / 2)
  have c₂ := Real.sin_sq_add_cos_sq (β / 2)
  linear_combination (-2 * Real.sin (β / 2) * Real.cos (β / 2)) * c₁ + (-2 * Real.sin (α / 2) * Real.cos (α / 2)) * c₂

/-- The three-sine formula and `sin u ≤ u`. -/
theorem abs_sines_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |Real.sin α + Real.sin β - Real.sin (α + β)| ≤ α * β * (α + β) / 2 := by
  have hs : ∀ u : ℝ, 0 ≤ u → |Real.sin u| ≤ u := fun u hu => (Real.abs_sin_le_abs (x := u)).trans_eq (abs_of_nonneg hu)
  rw [sines_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h₁ := hs (α / 2) (by linarith)
  have h₂ := hs (β / 2) (by linarith)
  have h₃ := hs (α / 2 + β / 2) (by linarith)
  calc 4 * |Real.sin (α / 2)| * |Real.sin (β / 2)| * |Real.sin (α / 2 + β / 2)|
      ≤ 4 * (α / 2) * (β / 2) * (α / 2 + β / 2) := by gcongr
    _ = _ := by ring

/-- Two adjacent gaps of total `τ`: the doubled area is at most `R² τ³ / 8`. -/
theorem abs_dbl_circle_le {p q s : ℝ × ℝ} {z : ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : toC p = z)
    (hq : toC q = Complex.exp ((α : ℂ) * Complex.I) * z) (hs : toC s = Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) * z) :
    |dbl p q s| ≤ ‖z‖ ^ 2 * ((α + β) / 2) ^ 3 := by
  rw [dbl_circle hp hq hs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)]
  refine mul_le_mul_of_nonneg_left ((abs_sines_le hα hβ).trans ?_) (by positivity)
  nlinarith [mul_nonneg (add_nonneg hα hβ) (sq_nonneg (α - β))]

/-! ### The total of a set with a rotation of order at least three -/

theorem sum_eq_zero_of_perm {n : ℕ} {f : Fin n → ℂ} {c : ℂ} (hc : c ≠ 1) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, f (σ i) = c * f i) : ∑ i, f i = 0 := by
  have h₁ : ∑ i, f i = c * ∑ i, f i := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => h i]
    exact (Equiv.sum_comp σ f).symm
  have h₂ : (1 - c) * ∑ i, f i = 0 := by linear_combination h₁
  exact (mul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 hc.symm)

/-- Centroid `0` and isotropic scatter: the total is `n / 4` times the square of the moment of inertia. -/
theorem total_of_rotation {n : ℕ} {p : Fin n → ℝ × ℝ} {c : ℂ} (h₁ : c ≠ 1) (h₂ : c ^ 2 ≠ 1) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, toC (p (σ i)) = c * toC (p i)) : total p = n * ((∑ i, ‖toC (p i)‖ ^ 2) / 2) ^ 2 := by
  have e₁ := sum_eq_zero_of_perm (f := fun i => toC (p i)) h₁ σ h
  have e₂ := sum_eq_zero_of_perm (f := fun i => toC (p i) ^ 2) h₂ σ fun i => by simp only [h, mul_pow]
  have x₁ : ∑ i, (p i).1 = 0 := by simpa [toC] using congrArg Complex.re e₁
  have x₂ : ∑ i, (p i).2 = 0 := by simpa [toC] using congrArg Complex.im e₁
  have y₁ : ∑ i, (p i).1 ^ 2 = ∑ i, (p i).2 ^ 2 := by
    have := congrArg Complex.re e₂
    simp only [toC, sq, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, Complex.zero_re] at this
    simp only [sq]
    linarith
  have y₂ : ∑ i, (p i).1 * (p i).2 = 0 := by
    have := congrArg Complex.im e₂
    simp only [toC, sq, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, Complex.zero_im] at this
    simp only [mul_comm (p _).2 (p _).1] at this
    linarith
  have y₃ : ∑ i, ‖toC (p i)‖ ^ 2 = ∑ i, (p i).1 ^ 2 + ∑ i, (p i).2 ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toC]; ring
  rw [total_eq_scatter_proof, x₁, x₂, y₂, y₃, y₁]
  ring

theorem om_ne_one {m : ℕ} (hm : 3 ≤ m) : om m ≠ 1 := by
  simpa using om_pow_ne_one one_pos (by omega : 1 < m)

theorem om_sq_ne_one {m : ℕ} (hm : 3 ≤ m) : om m ^ 2 ≠ 1 := om_pow_ne_one two_pos (by omega)

/-- `k` points on the circle of radius `‖z‖` give a lower bound for the total. -/
theorem moment_le_total {n m : ℕ} (hm : 3 ≤ m) {p : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i, toC (p (σ i)) = om m * toC (p i)) {z : ℂ} (S : Finset (Fin n)) (hS : ∀ i ∈ S, ‖toC (p i)‖ = ‖z‖) :
    n * (S.card * ‖z‖ ^ 2 / 2) ^ 2 ≤ total p := by
  rw [total_of_rotation (om_ne_one hm) (om_sq_ne_one hm) σ h]
  have : (S.card : ℝ) * ‖z‖ ^ 2 ≤ ∑ i, ‖toC (p i)‖ ^ 2 := by
    calc (S.card : ℝ) * ‖z‖ ^ 2 = ∑ i ∈ S, ‖toC (p i)‖ ^ 2 := by
          rw [Finset.sum_congr rfl fun i hi => by rw [hS i hi], Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  gcongr

theorem perm_pow {n m : ℕ} {p : Fin n → ℝ × ℝ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, toC (p (σ i)) = om m * toC (p i)) (k : ℕ) (i : Fin n) :
    toC (p ((σ ^ k) i)) = om m ^ k * toC (p i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ]; ring

/-! ### Two orbits: closure, permutations, counting -/

theorem two_orbits_rot {n m : ℕ} {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {z₁ z₂ : ℂ}
    (h : Set.range (fun i => toC (p i)) = orbit m z₁ ∪ orbit m z₂) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, toC (p (σ i)) = om m * toC (p i) := by
  refine exists_perm hp (f := fun w => om m * w) (mul_right_injective₀ (om_ne_zero m)) fun i => ?_
  have hi : toC (p i) ∈ orbit m z₁ ∪ orbit m z₂ := h ▸ Set.mem_range_self i
  rw [h]
  exact hi.imp orbit_rot orbit_rot

theorem two_orbits_conj {n m : ℕ} (hm : 0 < m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {z₁ z₂ : ℂ}
    (h : Set.range (fun i => toC (p i)) = orbit m z₁ ∪ orbit m z₂) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, toC (p (τ i)) = (starRingEnd ℂ) (toC (p i)) := by
  refine exists_perm hp (starRingEnd ℂ).injective fun i => ?_
  have hi : toC (p i) ∈ orbit m z₁ ∪ orbit m z₂ := h ▸ Set.mem_range_self i
  rw [h]
  exact hi.imp (orbit_conj hm) (orbit_conj hm)

theorem om_zpow_reduce {m : ℕ} (hm : 0 < m) (j : ℤ) : ∃ k < m, om m ^ j = om m ^ k := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₀ := Int.emod_nonneg j hm'
  have h₁ := Int.emod_lt_of_pos j (by exact_mod_cast hm : (0 : ℤ) < m)
  refine ⟨(j % m).toNat, by omega, ?_⟩
  have e : j = m * (j / m) + ((j % m).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h₀]; exact (Int.mul_ediv_add_emod j m).symm
  conv_lhs => rw [e, zpow_add₀ (om_ne_zero m), zpow_mul, zpow_natCast, om_pow_self hm, one_zpow, one_mul, zpow_natCast]

theorem mem_orbit_lt {m : ℕ} (hm : 0 < m) {z w : ℂ} (h : w ∈ orbit m z) :
    ∃ k < m, w = om m ^ k * z ∨ w = om m ^ k * (starRingEnd ℂ) z := by
  obtain ⟨k, h⟩ := mem_orbit.1 h
  obtain ⟨k', hk', e⟩ := om_zpow_reduce hm k
  rw [zpow_natCast] at e
  exact ⟨k', hk', e ▸ h⟩

theorem card_le_of_mem {n : ℕ} {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {S : Finset (Fin n)} {F : Finset ℂ}
    (h : ∀ i ∈ S, toC (p i) ∈ F) : S.card ≤ F.card :=
  Finset.card_le_card_of_injOn (fun i => toC (p i)) h fun _ _ _ _ e => hp (toC_injective e)

/-- An orbit has at most `2m` points. -/
theorem card_orbit_le {n m : ℕ} (hm : 0 < m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {z : ℂ}
    {S : Finset (Fin n)} (h : ∀ i ∈ S, toC (p i) ∈ orbit m z) : S.card ≤ 2 * m := by
  classical
  refine (card_le_of_mem hp (F := (Finset.range m).image (fun k => om m ^ k * z) ∪
    (Finset.range m).image (fun k => om m ^ k * (starRingEnd ℂ) z)) fun i hi => ?_).trans ?_
  · obtain ⟨k, hk, e | e⟩ := mem_orbit_lt hm (h i hi)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, e.symm⟩)
  · refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.range m) (f := fun k => om m ^ k * z)
    have h₂ := Finset.card_image_le (s := Finset.range m) (f := fun k => om m ^ k * (starRingEnd ℂ) z)
    rw [Finset.card_range] at h₁ h₂
    omega

/-- A mirror orbit has at most `m` points. -/
theorem card_orbit_le' {n m : ℕ} (hm : 0 < m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {z : ℂ}
    {S : Finset (Fin n)} (h : ∀ i ∈ S, toC (p i) ∈ orbit m z) {j : ℤ} (hj : (starRingEnd ℂ) z = om m ^ j * z) :
    S.card ≤ m := by
  classical
  refine (card_le_of_mem hp (F := (Finset.range m).image fun k => om m ^ k * z) fun i hi => ?_).trans ?_
  · obtain ⟨k, hk, e | e⟩ := mem_orbit_lt hm (h i hi)
    · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, e.symm⟩
    · obtain ⟨k', hk', e'⟩ := om_zpow_reduce hm (k + j)
      refine Finset.mem_image.2 ⟨k', Finset.mem_range.2 hk', ?_⟩
      rw [e, hj, ← e', zpow_add₀ (om_ne_zero m), zpow_natCast]; ring
  · exact Finset.card_image_le.trans_eq (Finset.card_range m)

/-- Two orbits have at most `4m` points. -/
theorem le_four_mul {n m : ℕ} (hm : 0 < m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) {z₁ z₂ : ℂ}
    (h : Set.range (fun i => toC (p i)) = orbit m z₁ ∪ orbit m z₂) : n ≤ 4 * m := by
  classical
  have h₁ := card_orbit_le hm hp (z := z₁) (S := Finset.univ.filter fun i => toC (p i) ∈ orbit m z₁)
    fun i hi => (Finset.mem_filter.1 hi).2
  have h₂ := card_orbit_le hm hp (z := z₂) (S := Finset.univ.filter fun i => toC (p i) ∈ orbit m z₂)
    fun i hi => (Finset.mem_filter.1 hi).2
  have h₃ : (Finset.univ : Finset (Fin n)).card ≤ _ := Finset.card_le_card (t := (Finset.univ.filter fun i =>
      toC (p i) ∈ orbit m z₁) ∪ Finset.univ.filter fun i => toC (p i) ∈ orbit m z₂) fun i _ => by
    have hi : toC (p i) ∈ orbit m z₁ ∪ orbit m z₂ := h ▸ Set.mem_range_self i
    simpa using hi
  rw [Finset.card_univ, Fintype.card_fin] at h₃
  have := h₃.trans (Finset.card_union_le _ _)
  omega

theorem orbit_symm {m : ℕ} (hm : 0 < m) {z w : ℂ} (h : w ∈ orbit m z) : z ∈ orbit m w := by
  have e : ∀ k : ℕ, om m ^ ((m - 1) * k) * om m ^ k = 1 := fun k => by
    rw [← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, pow_mul, om_pow_self hm, one_pow]
  obtain ⟨k, h | h⟩ := mem_orbit.1 h
  · exact mem_orbit.2 ⟨(m - 1) * k, Or.inl (by rw [h, ← mul_assoc, e, one_mul])⟩
  · rw [← Complex.conj_conj z]
    exact orbit_conj hm (mem_orbit.2 ⟨(m - 1) * k, Or.inl (by rw [h, ← mul_assoc, e, one_mul])⟩)

theorem orbit_trans {m : ℕ} (hm : 0 < m) {u z w : ℂ} (h : u ∈ orbit m z) (h' : z ∈ orbit m w) : u ∈ orbit m w := by
  have r : ∀ (k : ℕ) (v : ℂ), v ∈ orbit m w → om m ^ k * v ∈ orbit m w := fun k v hv => by
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', mul_assoc]; exact orbit_rot ih
  obtain ⟨k, h | h⟩ := mem_orbit.1 h
  · exact h ▸ r k _ h'
  · exact h ▸ r k _ (orbit_conj hm h')

/-! ### S3: nine points -/

theorem om_three : om 3 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have e : (2 * Real.pi / (3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  apply Complex.ext
  · rw [om, Complex.exp_ofReal_mul_I_re, e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [om, Complex.exp_ofReal_mul_I_im, e, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The threefold case is the family of S2 after a stretch. -/
theorem nine_three {p : Fin 9 → ℝ × ℝ} (hp : Function.Injective p) {z₁ z₂ : ℂ}
    (h : ∀ i, toC (p i) ∈ orbit 3 z₁ ∪ orbit 3 z₂) {i₀ : Fin 9} (h₀ : toC (p i₀) ∈ orbit 3 z₁)
    (hr : (starRingEnd ℂ) (toC (p i₀)) = toC (p i₀)) {s : ℝ} (hs : Feasible p s) : s ≤ 1 / 1200 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have him : (p i₀).2 = 0 := by
    have := congrArg Complex.im hr
    simp only [toC, Complex.conj_im] at this
    linarith
  set x := (p i₀).1 with hx
  set a := z₂.re with ha
  obtain ⟨b, hb⟩ : ∃ b, z₂.im = Real.sqrt 3 * b := ⟨z₂.im / Real.sqrt 3, by field_simp⟩
  have key : ∀ i, ∃ j, p i = ((threeSix x a b j).1, Real.sqrt 3 * (threeSix x a b j).2) := by
    intro i
    have e₁ : om 3 ^ 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by rw [pow_one, om_three]
    have e₂ : om 3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
      rw [sq, om_three]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> linarith
    have fin : ∀ (w : ℂ) (j : Fin 9), toC (p i) = w → w.re = (threeSix x a b j).1 →
        w.im = Real.sqrt 3 * (threeSix x a b j).2 → ∃ j, p i = ((threeSix x a b j).1, Real.sqrt 3 * (threeSix x a b j).2) :=
      fun w j e e₁ e₂ => ⟨j, Prod.ext (by rw [← e₁, ← e]; rfl) (by rw [← e₂, ← e]; rfl)⟩
    rcases h i with hi | hi
    · obtain ⟨k, hk, e⟩ := mem_orbit_lt (by norm_num) (orbit_trans (by norm_num) hi (orbit_symm (by norm_num) h₀))
      rw [hr, or_self] at e
      interval_cases k
      · refine fin _ 0 e ?_ ?_ <;> simp [toC, threeSix, him, hx]
      · refine fin _ 1 e ?_ ?_ <;> simp [e₁, toC, threeSix, him, hx, -pow_one] <;> ring
      · refine fin _ 2 e ?_ ?_ <;> simp [e₂, toC, threeSix, him, hx] <;> ring
    · obtain ⟨k, hk, e⟩ := mem_orbit_lt (by norm_num) hi
      interval_cases k <;> rcases e with e | e
      · refine fin _ 3 e ?_ ?_ <;> simp [threeSix, hb, ha]
      · refine fin _ 6 e ?_ ?_ <;> simp [threeSix, hb, ha]
      · refine fin _ 4 e ?_ ?_ <;> simp [e₁, threeSix, hb, ← ha, -pow_one] <;>
          first | ring1 | linear_combination (b / 2) * h33 | linear_combination (-b / 2) * h33
      · refine fin _ 7 e ?_ ?_ <;> simp [e₁, threeSix, hb, ← ha, -pow_one] <;>
          first | ring1 | linear_combination (b / 2) * h33
      · refine fin _ 5 e ?_ ?_ <;> simp [e₂, threeSix, hb, ← ha] <;>
          first | ring1 | linear_combination (b / 2) * h33
      · refine fin _ 8 e ?_ ?_ <;> simp [e₂, threeSix, hb, ← ha] <;>
          first | ring1 | linear_combination (b / 2) * h33 | linear_combination (-b / 2) * h33
  choose g hg using key
  have hinj : Function.Injective g := fun i j hij => hp (by rw [hg i, hg j, hij])
  have h₁ := feasible_perm (q := fun j => ((threeSix x a b j).1, Real.sqrt 3 * (threeSix x a b j).2))
    (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)) hg hs
  exact threeSix_upper_proof x a b s (feasible_stretch h3.ne' (fun _ => rfl) h₁)

theorem perm_pow_eq_one {n m : ℕ} (hm : 0 < m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p)
    {σ : Equiv.Perm (Fin n)} (h : ∀ i, toC (p (σ i)) = om m * toC (p i)) : σ ^ m = 1 := by
  ext1 i
  exact hp (toC_injective (by rw [perm_pow h, om_pow_self hm, one_mul]; rfl))

/-- The regular nonagon. -/
theorem nine_nine {p : Fin 9 → ℝ × ℝ} {σ : Equiv.Perm (Fin 9)} (h : ∀ i, toC (p (σ i)) = om 9 * toC (p i))
    {i₀ : Fin 9} (h₀ : toC (p i₀) ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs : Feasible p s) : s ≤ 1 / 1200 := by
  classical
  have hinj : ∀ j < 9, ∀ k < 9, (σ ^ j) i₀ = (σ ^ k) i₀ → j = k := fun j hj k hk e => by
    have := perm_pow h j i₀
    rw [e, perm_pow h] at this
    exact (om_pow_inj hk hj (mul_right_cancel₀ h₀ this)).symm
  have hT := moment_le_total (by norm_num) σ h (z := toC (p i₀)) ((Finset.range 9).image fun j => (σ ^ j) i₀) fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    rw [perm_pow h, norm_mul, norm_pow, norm_om, one_pow, one_mul]
  rw [Finset.card_image_of_injOn fun j hj k hk e => hinj j (by simpa using hj) k (by simpa using hk) e,
    Finset.card_range] at hT
  have hτ : 0 ≤ 2 * Real.pi / (9 : ℕ) := by positivity
  have hd := abs_dbl_circle_le (p := p i₀) (q := p ((σ ^ 1) i₀)) (s := p ((σ ^ 2) i₀)) hτ hτ rfl
    (by rw [perm_pow h, pow_one, om]) (by
      rw [perm_pow h, om, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring)
  have hne : ∀ j < 9, ∀ k < 9, j ≠ k → (σ ^ j) i₀ ≠ (σ ^ k) i₀ := fun j hj k hk hjk e => hjk (hinj j hj k hk e)
  have hf := feasible_any hs (i := i₀) (j := (σ ^ 1) i₀) (k := (σ ^ 2) i₀)
    (hne 0 (by norm_num) 1 (by norm_num) (by norm_num))
    (hne 1 (by norm_num) 2 (by norm_num) (by norm_num)) (hne 0 (by norm_num) 2 (by norm_num) (by norm_num))
  have hR : 0 < ‖toC (p i₀)‖ ^ 2 := by positivity
  set R := ‖toC (p i₀)‖ ^ 2
  have ht : ((2 * Real.pi / (9 : ℕ) + 2 * Real.pi / (9 : ℕ)) / 2) ^ 3 ≤ 0.341 := by
    have h₁ : (2 * Real.pi / (9 : ℕ) + 2 * Real.pi / (9 : ℕ)) / 2 ≤ 0.6982 := by
      push_cast; linarith [Real.pi_lt_d4]
    exact (pow_le_pow_left₀ (by positivity) h₁ 3).trans (by norm_num)
  have hd' : |dbl (p i₀) (p ((σ ^ 1) i₀)) (p ((σ ^ 2) i₀))| ≤ R * 0.341 := hd.trans (by gcongr)
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd' 2
  rw [sq_abs] at hd2
  have h₁ : s * (9 * (9 * R / 2) ^ 2) ≤ s * total p := by
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    simpa using hT
  have hR2 : 0 < R ^ 2 := by positivity
  have h₂ : s * R ^ 2 ≤ 1 / 1200 * R ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h₂ hR2

/-- An even rotation order gives a point at the center and an antipodal pair. -/
theorem nine_even {m : ℕ} (hm : 0 < m) {p : Fin 9 → ℝ × ℝ} (hp : Function.Injective p) {σ : Equiv.Perm (Fin 9)}
    (h : ∀ i, toC (p (σ i)) = om (2 * m) * toC (p i)) {s : ℝ} (hs : Feasible p s) : s ≤ 0 := by
  have h2 : (σ ^ m) ^ 2 ^ 1 = 1 := by
    rw [pow_one, ← pow_mul, mul_comm]; exact perm_pow_eq_one (by omega) hp h
  have hneg : om (2 * m) ^ m = -1 := by
    have h₁ := om_pow_self (by omega : 0 < 2 * m)
    have h₂ := om_pow_ne_one hm (by omega : m < 2 * m)
    rw [pow_mul'] at h₁
    rw [sq] at h₁
    exact (mul_self_eq_one_iff.1 h₁).resolve_left h₂
  have hv : ∀ i, toC (p ((σ ^ m) i)) = -toC (p i) := fun i => by rw [perm_pow h, hneg, neg_one_mul]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime (by simp) h2
  have hi0 : toC (p i) = 0 := by
    have := hv i
    rw [hi] at this
    exact self_eq_neg.1 this
  obtain ⟨j, hj⟩ := exists_ne i
  have hj0 : toC (p j) ≠ 0 := fun e => hj (hp (toC_injective (e.trans hi0.symm)))
  have hk1 : j ≠ (σ ^ m) j := fun e => hj0 (by have := hv j; rw [← e] at this; exact self_eq_neg.1 this)
  have hk2 : i ≠ (σ ^ m) j := fun e => hj0 (by have := hv j; rw [← e, hi0] at this; simpa using this.symm)
  refine nonpos_of_dbl_eq_zero hs hj.symm hk1 hk2 ?_
  rw [dbl_eq_im, hv, hi0, sub_zero, sub_zero, mul_neg, Complex.neg_im, mul_comm, Complex.mul_conj, Complex.ofReal_im,
    neg_zero]

/-- Rotation of prime order `q ≥ 3`: at most one fixed point, so `9` is `0` or `1` modulo `q`. -/
theorem nine_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) {p : Fin 9 → ℝ × ℝ} (hp : Function.Injective p)
    {σ : Equiv.Perm (Fin 9)} (h : ∀ i, toC (p (σ i)) = om q * toC (p i)) : ∃ c ≤ 1, c ≡ 9 [MOD q] := by
  have := Fact.mk hq
  have h₁ := Equiv.Perm.card_compl_support_modEq (p := q) (n := 1) (σ := σ)
    (by rw [pow_one]; exact perm_pow_eq_one hq.pos hp h)
  rw [Fintype.card_fin] at h₁
  refine ⟨_, Finset.card_le_one.2 fun i hi j hj => ?_, h₁⟩
  have z : ∀ i, i ∈ σ.supportᶜ → toC (p i) = 0 := fun i hi => by
    rw [Finset.mem_compl, Equiv.Perm.notMem_support] at hi
    have := h i
    rw [hi] at this
    by_contra h0
    exact om_ne_one hq3 (mul_right_cancel₀ h0 (by rw [← this, one_mul]))
  exact hp (toC_injective ((z i hi).trans (z j hj).symm))

theorem nine_upper_proof (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 1200 := by
  classical
  rcases le_or_gt s 0 with hs0 | hs0
  · linarith
  by_cases hinj : Function.Injective p
  swap
  · linarith [nonpos_of_not_injective (by norm_num) h hinj]
  obtain ⟨m, z₁, z₂, hm, hr⟩ := hp
  have hm3 : 3 ≤ m := by have := le_four_mul hm hinj hr; omega
  obtain ⟨σ, hσ⟩ := two_orbits_rot hinj hr
  obtain ⟨τ, hτ⟩ := two_orbits_conj hm hinj hr
  obtain ⟨i₀, hi₀⟩ : ∃ i, toC (p i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact absurd (hinj (toC_injective ((hall 0).trans (hall 1).symm))) (by decide)
  have hm9 : m ≤ 9 := by
    have := Finset.card_le_card_of_injOn (s := Finset.range m) (t := (Finset.univ : Finset (Fin 9)))
      (fun j => (σ ^ j) i₀) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun j hj k hk e => by
        have e' := perm_pow hσ j i₀
        simp only at e
        rw [e, perm_pow hσ] at e'
        exact (om_pow_inj (by simpa using hk) (by simpa using hj) (mul_right_cancel₀ hi₀ e')).symm
    simpa using this
  have hn : ¬s ≤ 0 := not_le.2 hs0
  interval_cases m
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hτ2 : τ ^ 2 ^ 1 = 1 := by
      ext1 i
      refine hinj (toC_injective ?_)
      rw [pow_one, sq, Equiv.Perm.mul_apply, hτ, hτ, Complex.conj_conj]; rfl
    obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime (by simp) hτ2
    have hr' : ∀ i, toC (p i) ∈ orbit 3 z₁ ∪ orbit 3 z₂ := fun i => hr ▸ Set.mem_range_self i
    have hreal := hτ i
    rw [hi] at hreal
    rcases hr' i with hi1 | hi2
    · exact nine_three hinj hr' hi1 hreal.symm h
    · exact nine_three hinj (fun i => (hr' i).symm) hi2 hreal.symm h
  · exact absurd (nine_even (m := 2) (by norm_num) hinj hσ h) hn
  · obtain ⟨c, hc, e⟩ := nine_prime (by norm_num) (by norm_num) hinj hσ
    interval_cases c <;> exact absurd e (by decide)
  · exact absurd (nine_even (m := 3) (by norm_num) hinj hσ h) hn
  · obtain ⟨c, hc, e⟩ := nine_prime (by norm_num) (by norm_num) hinj hσ
    interval_cases c <;> exact absurd e (by decide)
  · exact absurd (nine_even (m := 4) (by norm_num) hinj hσ h) hn
  · exact nine_nine hσ hi₀ hs0 h

theorem symmetry_loses_at_nine_proof (p : Fin 9 → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ) (h : Feasible p s) : s < C 9 :=
  (nine_upper_proof p hp s h).trans_lt (lt_of_lt_of_le (by norm_num) C_nine_proof)

/-! ### S4: points on a parabola modulo a prime -/

/-- `n` times the total is at most the product of the two scaled variances. -/
theorem n_mul_total_le {n : ℕ} (p : Fin n → ℝ × ℝ) :
    n * total p ≤ (n * ∑ i, (p i).1 ^ 2 - (∑ i, (p i).1) ^ 2) * (n * ∑ i, (p i).2 ^ 2 - (∑ i, (p i).2) ^ 2) := by
  rw [total_eq_scatter_proof]
  nlinarith [sq_nonneg (n * ∑ i, (p i).1 * (p i).2 - (∑ i, (p i).1) * ∑ i, (p i).2)]

/-- The scaled variance of `n` numbers in `[0, r]` is at most `n² r² / 4`. -/
theorem variance_le {n : ℕ} (f : Fin n → ℝ) (r : ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ r) :
    n * ∑ i, f i ^ 2 - (∑ i, f i) ^ 2 ≤ (n : ℝ) ^ 2 * r ^ 2 / 4 := by
  have h : ∑ i, f i ^ 2 ≤ r * ∑ i, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h₀ i, h₁ i]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h hn, sq_nonneg (∑ i, f i - n * r / 2)]

theorem variance_nonneg {n : ℕ} (f : Fin n → ℝ) : 0 ≤ n * ∑ i, f i ^ 2 - (∑ i, f i) ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := f)
  rw [Finset.card_univ, Fintype.card_fin] at this
  linarith

/-- The points `(j, j² mod q)`. -/
def par (n q : ℕ) : Fin n → ℤ × ℤ := fun j => ((j : ℕ), ((j : ℕ) ^ 2 % q : ℕ))

/-- Vandermonde modulo `q`: no three of the points are collinear. -/
theorem par_dbl_ne_zero {n q : ℕ} (hq : q.Prime) (hn : n ≤ q) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    dblZ (par n q i) (par n q j) (par n q k) ≠ 0 := by
  intro h0
  have h : (((dblZ (par n q i) (par n q j) (par n q k) : ℤ)) : ZMod q) = 0 := by rw [h0]; simp
  have := Fact.mk hq
  have e : (((dblZ (par n q i) (par n q j) (par n q k) : ℤ)) : ZMod q) =
      (((j : ℕ) - (i : ℕ) : ℕ) : ZMod q) * (((k : ℕ) - (i : ℕ) : ℕ) : ZMod q) * (((k : ℕ) - (j : ℕ) : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [dblZ, par]
    push_cast
    ring
  rw [e] at h
  have hz : ∀ d : ℕ, 0 < d → d < q → (d : ZMod q) ≠ 0 := fun d h₀ h₁ hd =>
    absurd (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff d q).1 hd)) (by omega)
  have hk := k.isLt
  exact mul_ne_zero (mul_ne_zero (hz _ (by omega) (by omega)) (hz _ (by omega) (by omega)))
    (hz _ (by omega) (by omega)) h

theorem par_feasible {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) (h₁ : n ≤ q) (h₂ : q ≤ 2 * n) :
    Feasible (ofInt (par n q)) (1 / (n : ℝ) ^ 7) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hone : ∀ t ∈ triples n, 1 ≤ dbl (ofInt (par n q) t.1) (ofInt (par n q) t.2.1) (ofInt (par n q) t.2.2) ^ 2 := by
    intro t ht
    have hlt := (Finset.mem_filter.1 ht).2
    rw [dbl_ofInt]
    have h := Int.one_le_abs (par_dbl_ne_zero hq h₁ hlt.1 hlt.2)
    have h' : (1 : ℤ) ≤ dblZ (par n q t.1) (par n q t.2.1) (par n q t.2.2) ^ 2 := by
      rw [← sq_abs]; nlinarith
    exact_mod_cast h'
  have hpos : 0 < total (ofInt (par n q)) := by
    refine Finset.sum_pos (fun t ht => lt_of_lt_of_le one_pos (hone t ht)) ?_
    exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [triples]⟩
  refine ⟨hpos, fun t ht => le_trans ?_ (hone t ht)⟩
  have hqR : (q : ℝ) ≤ 2 * n := by exact_mod_cast h₂
  have v₁ := variance_le (fun i => (ofInt (par n q) i).1) q (fun i => by simp [ofInt, par])
    (fun i => by
      have : ((i : ℕ) : ℝ) ≤ q := by exact_mod_cast (i.isLt.le.trans h₁)
      simpa [ofInt, par] using this)
  have v₂ := variance_le (fun i => (ofInt (par n q) i).2) q (fun i => by simp only [ofInt, par]; positivity)
    (fun i => by
      have : (((i : ℕ) ^ 2 % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt _ hq.pos).le
      simpa only [ofInt, par, Int.cast_natCast] using this)
  have hv := variance_nonneg fun i => (ofInt (par n q) i).1
  have hT := (n_mul_total_le (ofInt (par n q))).trans (mul_le_mul v₁ v₂ (variance_nonneg _) (by positivity))
  have hq4 : (q : ℝ) ^ 4 ≤ (2 * n) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqR 4
  have hfin : n * total (ofInt (par n q)) ≤ n * (n : ℝ) ^ 7 := by
    refine hT.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hq4 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_of_mul_le_mul_left hfin hnR

theorem C_lower_proof {n : ℕ} (hn : 3 ≤ n) : 1 / (n : ℝ) ^ 7 ≤ C n := by
  obtain ⟨q, hq, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact le_C hn (par_feasible hn hq h₁.le h₂)

/-! ### S5: large numbers of points -/

theorem perm_zpow {n m : ℕ} {p : Fin n → ℝ × ℝ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, toC (p (σ i)) = om m * toC (p i)) (j : ℤ) (i : Fin n) :
    toC (p ((σ ^ j) i)) = om m ^ j * toC (p i) := by
  obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using perm_pow h k i
  · have := perm_pow h k ((σ ^ (-(k : ℤ))) i)
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast σ k, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this, ← mul_assoc, ← zpow_natCast (om m) k, ← zpow_add₀ (om_ne_zero m), neg_add_cancel, zpow_zero, one_mul]

theorem om_zpow_eq (m : ℕ) (j : ℤ) : om m ^ j = Complex.exp (((j * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) := by
  rw [om, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- `k` points of one orbit on a circle of radius `‖z‖` contain a triangle of doubled area at most `‖z‖² (2π / k)³`. -/
theorem exists_small {n m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k) {p : Fin n → ℝ × ℝ}
    {σ τ : Equiv.Perm (Fin n)} (hσ : ∀ i, toC (p (σ i)) = om m * toC (p i))
    (hτ : ∀ i, toC (p (τ i)) = (starRingEnd ℂ) (toC (p i))) {i₀ : Fin n} (h₀ : toC (p i₀) ≠ 0) (hk2 : k ≤ 2 * m)
    (hkm : (∃ j : ℤ, (starRingEnd ℂ) (toC (p i₀)) = om m ^ j * toC (p i₀)) → k ≤ m) :
    ∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ |dbl (p i) (p j) (p l)| ≤ ‖toC (p i₀)‖ ^ 2 * (2 * Real.pi / k) ^ 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  set z := toC (p i₀) with hz
  have hσ1 : i₀ ≠ σ i₀ := fun e => om_ne_one hm (mul_right_cancel₀ h₀ (by rw [hz, ← hσ, ← e, one_mul]))
  have hw : 0 < 2 * Real.pi / m := by positivity
  by_cases hmir : ∃ j : ℤ, (starRingEnd ℂ) z = om m ^ j * z
  · have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm hmir
    have hσ2 : toC (p (σ (σ i₀))) = om m ^ 2 * z := by rw [hσ, hσ]; ring
    refine ⟨i₀, σ i₀, σ (σ i₀), hσ1, σ.injective.ne hσ1, fun e => om_sq_ne_one hm (mul_right_cancel₀ h₀ ?_), ?_⟩
    · rw [← hσ2, ← e, one_mul]
    · refine (abs_dbl_circle_le hw.le hw.le (p := p i₀) (z := z) rfl (hσ i₀) ?_).trans ?_
      · rw [hσ2, om, ← Complex.exp_nat_mul]
        congr 2
        push_cast
        ring
      · have : (2 * Real.pi / m + 2 * Real.pi / m) / 2 ≤ 2 * Real.pi / k := by
          rw [add_self_div_two]; gcongr
        gcongr
  · push Not at hmir
    have hk2' : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk2
    set j : ℤ := ⌈2 * z.arg / (2 * Real.pi / m)⌉ with hj
    set α : ℝ := j * (2 * Real.pi / m) - 2 * z.arg with hα
    have hα0 : 0 ≤ α := by
      have := Int.le_ceil (2 * z.arg / (2 * Real.pi / m))
      rw [← hj, div_le_iff₀ hw] at this
      linarith
    have hα1 : α ≤ 2 * Real.pi / m := by
      have := (Int.ceil_lt_add_one (2 * z.arg / (2 * Real.pi / m))).le
      rw [← hj, ← sub_le_iff_le_add, le_div_iff₀ hw] at this
      linarith
    have hconj : (starRingEnd ℂ) z = Complex.exp (((-(2 * z.arg) : ℝ) : ℂ) * Complex.I) * z := by
      have h₁ := Complex.norm_mul_exp_arg_mul_I z
      have h₂ : Complex.exp ((z.arg : ℂ) * -Complex.I) =
          Complex.exp (((-(2 * z.arg) : ℝ) : ℂ) * Complex.I) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (starRingEnd ℂ) z = (starRingEnd ℂ) (‖z‖ * Complex.exp (z.arg * Complex.I)) := by rw [h₁]
        _ = Complex.exp (((-(2 * z.arg) : ℝ) : ℂ) * Complex.I) * (‖z‖ * Complex.exp (z.arg * Complex.I)) := by
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, h₂]
          ring
        _ = _ := by rw [h₁]
    have hmid : toC (p ((σ ^ j) (τ i₀))) = om m ^ j * (starRingEnd ℂ) z := by rw [perm_zpow hσ, hτ]
    refine ⟨i₀, (σ ^ j) (τ i₀), σ i₀, fun e => ?_, fun e => ?_, hσ1, ?_⟩
    · rw [← e, ← hz] at hmid
      refine hmir (-j) ?_
      rw [eq_comm, zpow_neg, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ (om_ne_zero m))]
      exact hmid
    · rw [e, hσ, ← hz] at hmid
      refine hmir (1 - j) ?_
      rw [zpow_sub₀ (om_ne_zero m), zpow_one, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (om_ne_zero m)), hmid, mul_comm]
    · refine (abs_dbl_circle_le hα0 (sub_nonneg.2 hα1) (p := p i₀) (z := z) rfl ?_ ?_).trans ?_
      · rw [hmid, hconj, om_zpow_eq, ← mul_assoc, ← Complex.exp_add]
        congr 2
        rw [hα]
        push_cast
        ring
      · rw [hσ, add_sub_cancel, om]
      · rw [add_sub_cancel]
        have : 2 * Real.pi / m / 2 ≤ 2 * Real.pi / k := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (by positivity) hkR (by linarith)
        gcongr

/-- The upper bound for a set with at least half of its points in one orbit. -/
theorem share_le_of_orbit {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {p : Fin n → ℝ × ℝ} (hp : Function.Injective p)
    {σ τ : Equiv.Perm (Fin n)} (hσ : ∀ i, toC (p (σ i)) = om m * toC (p i))
    (hτ : ∀ i, toC (p (τ i)) = (starRingEnd ℂ) (toC (p i))) {z : ℂ} (S : Finset (Fin n))
    (hS : ∀ i ∈ S, toC (p i) ∈ orbit m z) (hc : n ≤ 2 * S.card) {s : ℝ} (hs0 : 0 < s) (hs : Feasible p s) :
    s * (n : ℝ) ^ 9 ≤ 1024 * (2 * Real.pi) ^ 6 := by
  have hm0 : 0 < m := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk : 0 < S.card := by omega
  have hkR : (0 : ℝ) < S.card := by exact_mod_cast hk
  have hnk : (n : ℝ) ≤ 2 * S.card := by exact_mod_cast hc
  obtain ⟨i₀, hi₀, h₀⟩ : ∃ i ∈ S, toC (p i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : S.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => hp (toC_injective ((hall i hi).trans (hall j hj).symm))
    omega
  have hS' : ∀ i ∈ S, toC (p i) ∈ orbit m (toC (p i₀)) := fun i hi =>
    orbit_trans hm0 (hS i hi) (orbit_symm hm0 (hS i₀ hi₀))
  obtain ⟨i, j, l, hij, hjl, hil, hd⟩ := exists_small hm hk hσ hτ h₀ (card_orbit_le hm0 hp hS')
    fun ⟨j, hj⟩ => card_orbit_le' hm0 hp hS' hj
  have hT := moment_le_total hm σ hσ S fun i hi => norm_of_mem_orbit (hS' i hi)
  have hf := feasible_any hs hij hjl hil
  have hR : 0 < ‖toC (p i₀)‖ ^ 2 := by positivity
  set R := ‖toC (p i₀)‖ ^ 2
  set k : ℝ := (S.card : ℝ)
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd2
  have h₁ := ((mul_le_mul_of_nonneg_left hT hs0.le).trans hf).trans hd2
  have hR2 : 0 < R ^ 2 := by positivity
  have h₂ : s * n * k ^ 8 ≤ 4 * (2 * Real.pi) ^ 6 := by
    have e₁ : s * (n * (k * R / 2) ^ 2) = s * n * k ^ 2 / 4 * R ^ 2 := by ring
    have e₂ : (R * (2 * Real.pi / k) ^ 3) ^ 2 = (2 * Real.pi) ^ 6 / k ^ 6 * R ^ 2 := by
      rw [div_pow]; ring
    rw [e₁, e₂] at h₁
    have h₃ := le_of_mul_le_mul_right h₁ hR2
    rw [le_div_iff₀ (by positivity)] at h₃
    linarith
  have h₄ : (n : ℝ) ^ 8 ≤ (2 * k) ^ 8 := pow_le_pow_left₀ hnR.le hnk 8
  have h₅ : s * n * (n : ℝ) ^ 8 ≤ s * n * (2 * k) ^ 8 := mul_le_mul_of_nonneg_left h₄ (by positivity)
  linarith

theorem symmetry_loses_large_proof {n : ℕ} (hn : 7938 ≤ n) (p : Fin n → ℝ × ℝ) (hp : TwoOrbits p) (s : ℝ)
    (h : Feasible p s) : s < C n := by
  classical
  have hnR : (7938 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine lt_of_lt_of_le ?_ (C_lower_proof (by omega : 3 ≤ n))
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans_lt (by positivity)
  have hinj : Function.Injective p := by
    by_contra hinj
    exact absurd (nonpos_of_not_injective (by omega) h hinj) (not_le.2 hs0)
  obtain ⟨m, z₁, z₂, hm, hr⟩ := hp
  have hm3 : 3 ≤ m := by have := le_four_mul hm hinj hr; omega
  obtain ⟨σ, hσ⟩ := two_orbits_rot hinj hr
  obtain ⟨τ, hτ⟩ := two_orbits_conj hm hinj hr
  have key : s * (n : ℝ) ^ 9 ≤ 1024 * (2 * Real.pi) ^ 6 := by
    have hcov : (Finset.univ : Finset (Fin n)).card ≤ _ := Finset.card_le_card (t := (Finset.univ.filter fun i =>
        toC (p i) ∈ orbit m z₁) ∪ Finset.univ.filter fun i => toC (p i) ∈ orbit m z₂) fun i _ => by
      have hi : toC (p i) ∈ orbit m z₁ ∪ orbit m z₂ := hr ▸ Set.mem_range_self i
      simpa using hi
    rw [Finset.card_univ, Fintype.card_fin] at hcov
    have hcov' := hcov.trans (Finset.card_union_le _ _)
    rcases le_total (Finset.univ.filter fun i => toC (p i) ∈ orbit m z₁).card
      (Finset.univ.filter fun i => toC (p i) ∈ orbit m z₂).card with hle | hle
    · exact share_le_of_orbit (by omega) hm3 hinj hσ hτ (Finset.univ.filter fun i => toC (p i) ∈ orbit m z₂)
        (fun i hi => (Finset.mem_filter.1 hi).2) (by omega) hs0 h
    · exact share_le_of_orbit (by omega) hm3 hinj hσ hτ (Finset.univ.filter fun i => toC (p i) ∈ orbit m z₁)
        (fun i hi => (Finset.mem_filter.1 hi).2) (by omega) hs0 h
  have h₁ : 1024 * (2 * Real.pi) ^ 6 < (n : ℝ) ^ 2 := by
    have h₂ : 32 * (2 * Real.pi) ^ 3 < 7938 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by linarith [Real.pi_lt_d4] : 2 * Real.pi ≤ 6.2832) 3
      linarith [(by norm_num : (32 : ℝ) * 6.2832 ^ 3 < 7938)]
    calc 1024 * (2 * Real.pi) ^ 6 = (32 * (2 * Real.pi) ^ 3) ^ 2 := by ring
      _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ (h₂.trans_le hnR) (by positivity) two_ne_zero
  rw [lt_div_iff₀ (by positivity)]
  have h₃ : s * (n : ℝ) ^ 7 * (n : ℝ) ^ 2 < 1 * (n : ℝ) ^ 2 := by
    rw [one_mul]
    calc s * (n : ℝ) ^ 7 * (n : ℝ) ^ 2 = s * (n : ℝ) ^ 9 := by ring
      _ < _ := key.trans_lt h₁
  exact lt_of_mul_lt_mul_right h₃ (by positivity)

end SymmetryLoss
