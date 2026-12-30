/-
ComplexWindow/Nonvacuous.lean: what can be said about the hypotheses `LowerD` and `UpperD` without proving them.

They are statements about the fixed sequence `D`, so an "example that satisfies them" is a proof of Theorem 1.1, which is
not given here. What is proved instead, unconditionally:
* the two transfer rules, of which the pinned theorems are the cases `b = 215/216` and `b = 7/12`, have true hypotheses at
  `b = 3` and `b = 1/2`;
* the inequality in `UpperD` holds for each `ε ≥ 1/12` and the one in `LowerD` for each `ε ≥ 433/216`; smaller `ε` stay open;
* any true exponents satisfy `1/2 ≤ b` (lower), `b ≤ 3` (upper), and upper `≤` lower. The pinned pair obeys all three, and the
  pair with the two numbers exchanged is contradictory;
* some other sequence with every property of `D` released so far has both pinned bounds, so those properties do not refute
  Theorem 1.1. This is a consistency check of the shapes; it does NOT satisfy the hypotheses, which are about `D`;
* the offset `3` and the factor `2` in the exponent rule cannot be improved in either direction.
-/
import ComplexWindow.Release

namespace ComplexWindow.Nonvacuous
open ComplexTriangle ComplexWindow ComplexWindow.Proof

/-! ### The shapes -/

theorem lowerD_shape : LowerD = LowerExp D (215 / 216) := rfl
theorem upperD_shape : UpperD = UpperExp D (7 / 12) := rfl

theorem LowerExp.mono {f : ℕ → ℝ} {a b : ℝ} (h : LowerExp f a) (hab : a ≤ b) : LowerExp f b := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := h ε hε
  exact ⟨c, hc, fun m hm => (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) hc.le).trans (h1 m hm)⟩

theorem UpperExp.anti {f : ℕ → ℝ} {a b : ℝ} (h : UpperExp f b) (hab : a ≤ b) : UpperExp f a := by
  intro ε hε
  obtain ⟨C, h1⟩ := h ε hε
  refine ⟨max C 0, fun m hm => (h1 m hm).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (cast_pos hm).le _)).trans
    (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) (le_max_right _ _))

/-- Bounds that both hold are in order. -/
theorem upper_le_lower {f : ℕ → ℝ} {a b : ℝ} (hl : LowerExp f a) (hu : UpperExp f b) : b ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, h1⟩ := hl ((b - a) / 4) (by linarith)
  obtain ⟨C, h2⟩ := hu ((b - a) / 4) (by linarith)
  have hd : 0 < (b - a) / 2 := by linarith
  have key : ∀ m : ℕ, 3 ≤ m → (m : ℝ) ^ ((b - a) / 2) ≤ C / c := fun m hm => by
    have hm0 := cast_pos hm
    have h3 := (h1 m hm).trans (h2 m hm)
    have e : (m : ℝ) ^ (-(a + (b - a) / 4)) = (m : ℝ) ^ ((b - a) / 2) * (m : ℝ) ^ (-(b - (b - a) / 4)) := by
      rw [← Real.rpow_add hm0]
      congr 1
      ring
    rw [e, ← mul_assoc] at h3
    rw [le_div_iff₀ hc, mul_comm]
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hm0 _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (max (C / c) 0 ^ (((b - a) / 2)⁻¹)))
  have hm3 : 3 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have h4 := Real.rpow_lt_rpow (Real.rpow_nonneg (le_max_right _ _) _) ((le_max_right _ _).trans_lt hm) hd
  rw [Real.rpow_inv_rpow (le_max_right _ _) hd.ne'] at h4
  exact absurd ((key m hm3).trans (le_max_left _ _)) (not_le.2 h4)

/-! ### True exponents for `D` and `M`, unconditionally -/

theorem D_ge_three (m : ℕ) (hm : 3 ≤ m) : 1 * (m : ℝ) ^ (-(3 : ℝ)) ≤ D m := by
  have h := ComplexTriangle.Proof.D_ge_cube hm
  have e : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (m : ℝ) 3
  rw [Real.rpow_neg (Nat.cast_nonneg m), one_mul, e, ← one_div]
  exact h

theorem D_le_half (m : ℕ) (hm : 3 ≤ m) : D m ≤ 28 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact ComplexTriangle.Proof.D_le_elementary hm

/-- The inequality of `LowerD` holds for each `ε ≥ 433/216`. Smaller `ε` are not covered. -/
theorem lowerD_large (ε : ℝ) (hε : 433 / 216 ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → c * (m : ℝ) ^ (-(215 / 216 + ε)) ≤ D m :=
  ⟨1, one_pos, fun m hm =>
    (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) zero_le_one).trans (D_ge_three m hm)⟩

/-- The inequality of `UpperD` holds for each `ε ≥ 1/12`. Smaller `ε` are not covered. -/
theorem upperD_large (ε : ℝ) (hε : 1 / 12 ≤ ε) :
    ∃ C : ℝ, ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-(7 / 12 - ε)) :=
  ⟨28, fun m hm => (D_le_half m hm).trans (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) (by norm_num))⟩

theorem lower_three : LowerExp D 3 := fun ε hε =>
  ⟨1, one_pos, fun m hm =>
    (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) zero_le_one).trans (D_ge_three m hm)⟩

theorem upper_half : UpperExp D (1 / 2) := fun ε hε =>
  ⟨28, fun m hm => (D_le_half m hm).trans (mul_le_mul_of_nonneg_left (rpow_neg_mono hm (by linarith)) (by norm_num))⟩

/-- The transfer rules applied to true hypotheses: an unconditional window `[4, 9]` for `M`. -/
theorem unconditional_window : LowerExp M 9 ∧ UpperExp M 4 := by
  have h1 := lower_transfer lower_three
  have h2 := upper_transfer upper_half
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The conclusion of `window_upper` holds without Theorem 1.1 for each `ε ≥ 1/6`. Smaller `ε` are not covered. -/
theorem window_upper_large (ε : ℝ) (hε : 1 / 6 ≤ ε) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C * (n : ℝ) ^ (-(25 / 6 - ε)) := by
  obtain ⟨C, h⟩ := ComplexTriangle.Proof.M_le_of_D_le (by norm_num) (by norm_num) D_le_half
  obtain ⟨C', h'⟩ := extend_to_three h
  refine ⟨max C' 0, fun n hn => (h' n hn).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (cast_pos hn).le _)).trans
    (mul_le_mul_of_nonneg_left (rpow_neg_mono hn (by linarith)) (le_max_right _ _))

/-- The conclusion of `window_lower` holds without Theorem 1.1 for each `ε ≥ 433/108`. Smaller `ε` are not covered. -/
theorem window_lower_large (ε : ℝ) (hε : 433 / 108 ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * (n : ℝ) ^ (-(539 / 108 + ε)) ≤ M n := by
  obtain ⟨c, hc, h⟩ := ComplexTriangle.Proof.M_ge_of_D_ge one_pos D_ge_three
  exact ⟨c, hc, fun n hn => (mul_le_mul_of_nonneg_left (rpow_neg_mono hn (by linarith)) hc.le).trans (h n hn)⟩

/-! ### Which exponents are possible -/

theorem half_le_of_lower {b : ℝ} (h : LowerExp D b) : 1 / 2 ≤ b := upper_le_lower h upper_half

theorem le_three_of_upper {b : ℝ} (h : UpperExp D b) : b ≤ 3 := upper_le_lower lower_three h

/-- The pinned pair passes the three necessary conditions. -/
theorem pinned_pair_in_order : (1 / 2 : ℝ) ≤ 215 / 216 ∧ (7 / 12 : ℝ) ≤ 3 ∧ (7 / 12 : ℝ) ≤ 215 / 216 := by norm_num

/-- With the two numbers exchanged the hypotheses contradict each other, and the corollary would be empty. -/
theorem exchanged_pair_fails : ¬ (LowerExp D (7 / 12) ∧ UpperExp D (215 / 216)) := by
  rintro ⟨h1, h2⟩
  have := upper_le_lower h1 h2
  norm_num at this

/-- If Theorem 1.1 holds, the window is a genuine interval and it lies inside the unconditional one. -/
theorem window_in_order : (4 : ℝ) ≤ 25 / 6 ∧ (25 / 6 : ℝ) ≤ 539 / 108 ∧ (539 / 108 : ℝ) ≤ 9 := by norm_num

/-! ### A model of the shapes (not of the hypotheses, which are about `D`) -/

/-- `m^(-3/4)` has both pinned bounds, and it is positive, decreasing, at least `1/m^3` and at most `28/√m`, like `D`. -/
theorem shape_model : ∃ f : ℕ → ℝ, LowerExp f (215 / 216) ∧ UpperExp f (7 / 12) ∧ (∀ m : ℕ, 3 ≤ m → 0 < f m) ∧
    (∀ a b : ℕ, 3 ≤ a → a ≤ b → f b ≤ f a) ∧ (∀ m : ℕ, 3 ≤ m → 1 / (m : ℝ) ^ 3 ≤ f m) ∧
    (∀ m : ℕ, 3 ≤ m → f m ≤ 28 / Real.sqrt m) := by
  refine ⟨fun m => (m : ℝ) ^ (-(3 / 4 : ℝ)), fun ε hε => ⟨1, one_pos, fun m hm => ?_⟩, fun ε hε => ⟨1, fun m hm => ?_⟩,
    fun m hm => Real.rpow_pos_of_pos (cast_pos hm) _, fun a b ha hab => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · rw [one_mul]
    exact rpow_neg_mono hm (by linarith)
  · rw [one_mul]
    exact rpow_neg_mono hm (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos (cast_pos ha) (by exact_mod_cast hab) (by norm_num)
  · have e : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (m : ℝ) 3
    rw [one_div, ← e, ← Real.rpow_neg (Nat.cast_nonneg m)]
    exact rpow_neg_mono hm (by norm_num)
  · show (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ _
    have e : 28 / Real.sqrt m = 28 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    rw [e]
    have h1 := rpow_neg_mono hm (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have h2 : 0 < (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (cast_pos hm) _
    linarith

/-! ### The exponent rule is exact -/

/-- For no `δ > 0` does a bound with exponent `b` on `D` always give `3 + 2 b + δ` on `M`. -/
theorem upper_rule_exact (δ : ℝ) (hδ : 0 < δ) : ¬ ∀ b : ℝ, UpperExp D b → UpperExp M (3 + 2 * b + δ) := by
  intro H
  have step : ∀ b : ℝ, UpperExp D b → UpperExp D (b + δ / 2) := fun b hb =>
    upper_transfer_back (by rw [show 3 + 2 * (b + δ / 2) = 3 + 2 * b + δ by ring]; exact H b hb)
  have all : ∀ k : ℕ, UpperExp D (1 / 2 + k * (δ / 2)) := fun k => by
    induction k with
    | zero => simpa using upper_half
    | succ k ih =>
      have := step _ ih
      rwa [show 1 / 2 + (k : ℝ) * (δ / 2) + δ / 2 = 1 / 2 + ((k + 1 : ℕ) : ℝ) * (δ / 2) by push_cast; ring] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (δ / 2))
  have h1 := le_three_of_upper (all k)
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith

/-- For no `δ > 0` does a bound with exponent `b` on `D` always give `3 + 2 b - δ` on `M`. -/
theorem lower_rule_exact (δ : ℝ) (hδ : 0 < δ) : ¬ ∀ b : ℝ, LowerExp D b → LowerExp M (3 + 2 * b - δ) := by
  intro H
  have step : ∀ b : ℝ, LowerExp D b → LowerExp D (b - δ / 2) := fun b hb =>
    lower_transfer_back (by rw [show 3 + 2 * (b - δ / 2) = 3 + 2 * b - δ by ring]; exact H b hb)
  have all : ∀ k : ℕ, LowerExp D (3 - k * (δ / 2)) := fun k => by
    induction k with
    | zero => simpa using lower_three
    | succ k ih =>
      have := step _ ih
      rwa [show 3 - (k : ℝ) * (δ / 2) - δ / 2 = 3 - ((k + 1 : ℕ) : ℝ) * (δ / 2) by push_cast; ring] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (δ / 2))
  have h1 := half_le_of_lower (all k)
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith

end ComplexWindow.Nonvacuous
