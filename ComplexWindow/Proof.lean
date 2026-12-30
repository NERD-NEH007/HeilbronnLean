/-
ComplexWindow/Proof.lean: proofs for the theorems pinned in `ComplexWindow/Statement.lean`.

`LowerExp f b` and `UpperExp f b` are the pinned hypothesis and conclusion shapes for a general sequence `f` and a general
exponent `b`. For `D` and `M` the shapes transfer in both directions, `b ↔ 3 + 2 b`, for every real `b`. The two pinned
theorems are the cases `b = 215/216` and `b = 7/12`; Theorem 1.1 is their hypothesis and is not proved here.
-/
import ComplexWindow.Statement
import ComplexTriangle.Proof

namespace ComplexWindow.Proof
open ComplexTriangle

/-- `f m >_ε m^(-b - ε)`. -/
def LowerExp (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → c * (m : ℝ) ^ (-(b + ε)) ≤ f m

/-- `f m <_ε m^(-b + ε)`. -/
def UpperExp (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, 3 ≤ m → f m ≤ C * (m : ℝ) ^ (-(b - ε))

/-! ### Preliminaries -/

theorem cast_pos {m : ℕ} (h : 3 ≤ m) : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)

theorem one_le_cast {m : ℕ} (h : 3 ≤ m) : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)

/-- A larger exponent gives a smaller power. -/
theorem rpow_neg_mono {m : ℕ} (h : 3 ≤ m) {a b : ℝ} (hab : a ≤ b) : (m : ℝ) ^ (-b) ≤ (m : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_cast h) (by linarith)

theorem rpow_neg_sq {x a : ℝ} (hx : 0 < x) : (x ^ (-a)) ^ 2 = x ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

/-- `M n ≤ 1`, since `1` bounds every floor. -/
theorem M_le_one {n : ℕ} (h : 3 ≤ n) : M n ≤ 1 := by
  obtain ⟨t, _, ht⟩ := ComplexTriangle.Proof.M_nonempty h
  exact csSup_le ⟨t, ht⟩ fun _ hs => ComplexTriangle.Proof.minorFloor_le_one h hs

/-! ### The transfer from `D` to `M` -/

theorem lower_transfer {b : ℝ} (h : LowerExp D b) : LowerExp M (3 + 2 * b) := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := h (ε / 2) (by linarith)
  obtain ⟨c', hc', h2⟩ := ComplexTriangle.Proof.M_ge_of_D_ge hc h1
  refine ⟨c', hc', fun n hn => ?_⟩
  have e : 3 + 2 * b + ε = 3 + 2 * (b + ε / 2) := by ring
  rw [e]
  exact h2 n hn

/-- A bound for `n ≥ 18` extends to `n ≥ 3`, because `M n ≤ 1`. -/
theorem extend_to_three {C a : ℝ} (h : ∀ n : ℕ, 18 ≤ n → M n ≤ C * (n : ℝ) ^ (-a)) :
    ∃ C' : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C' * (n : ℝ) ^ (-a) := by
  refine ⟨max C ((18 : ℝ) ^ |a|), fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos (cast_pos hn) _
  rcases Nat.lt_or_ge n 18 with hlt | hge
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
    refine (M_le_one hn).trans ?_
    have h1 : (n : ℝ) ^ a ≤ (18 : ℝ) ^ |a| :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_cast hn) (le_abs_self a)).trans
        (Real.rpow_le_rpow (cast_pos hn).le (by exact_mod_cast hlt.le) (abs_nonneg a))
    calc (1 : ℝ) = (n : ℝ) ^ a * (n : ℝ) ^ (-a) := by rw [← Real.rpow_add (cast_pos hn), add_neg_cancel, Real.rpow_zero]
      _ ≤ (18 : ℝ) ^ |a| * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right h1 hp.le
  · exact (h n hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

theorem upper_transfer {b : ℝ} (h : UpperExp D b) : UpperExp M (3 + 2 * b) := by
  intro ε hε
  -- a bound on `D` with an exponent that is at least `b - ε / 2` and not negative
  obtain ⟨b', C, hb', hbb, hC, h1⟩ : ∃ b' C : ℝ, 0 ≤ b' ∧ b - ε / 2 ≤ b' ∧ 0 ≤ C ∧
      ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b') := by
    rcases le_total 0 (b - ε / 2) with hb | hb
    · obtain ⟨C, hC⟩ := h (ε / 2) (by linarith)
      exact ⟨b - ε / 2, max C 0, hb, le_rfl, le_max_right _ _, fun m hm =>
        (hC m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (cast_pos hm).le _))⟩
    · refine ⟨0, 28, le_rfl, hb, by norm_num, fun m hm => ?_⟩
      rw [neg_zero, Real.rpow_zero, mul_one]
      refine (ComplexTriangle.Proof.D_le_elementary hm).trans ?_
      rw [div_le_iff₀ (Real.sqrt_pos.2 (cast_pos hm))]
      have : 1 ≤ Real.sqrt m := Real.one_le_sqrt.2 (one_le_cast hm)
      linarith
  obtain ⟨C₁, h2⟩ := ComplexTriangle.Proof.M_le_of_D_le hC hb' h1
  obtain ⟨C₂, h3⟩ := extend_to_three h2
  refine ⟨max C₂ 0, fun n hn => (h3 n hn).trans ?_⟩
  have hp := rpow_neg_mono hn (by linarith : 3 + 2 * b - ε ≤ 3 + 2 * b')
  calc C₂ * (n : ℝ) ^ (-(3 + 2 * b')) ≤ max C₂ 0 * (n : ℝ) ^ (-(3 + 2 * b')) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (cast_pos hn).le _)
    _ ≤ max C₂ 0 * (n : ℝ) ^ (-(3 + 2 * b - ε)) := mul_le_mul_of_nonneg_left hp (le_max_right _ _)

/-! ### The transfer back from `M` to `D`: nothing is lost -/

theorem lower_transfer_back {b : ℝ} (h : LowerExp M (3 + 2 * b)) : LowerExp D b := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := h (2 * ε) (by linarith)
  have h6 : (0 : ℝ) < (6 : ℝ) ^ (-(3 + 2 * b + 2 * ε)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨Real.sqrt (c * (6 : ℝ) ^ (-(3 + 2 * b + 2 * ε)) / 16), Real.sqrt_pos.2 (by positivity), fun m hm => ?_⟩
  have hm0 := cast_pos hm
  have h2 := (h1 (6 * m) (by omega)).trans (ComplexTriangle.Proof.M_le (by omega))
  rw [Nat.mul_div_cancel_left m (by norm_num)] at h2
  push_cast at h2
  rw [Real.mul_rpow (by norm_num) hm0.le] at h2
  have e : (m : ℝ) ^ (-(3 + 2 * b + 2 * ε)) * (m : ℝ) ^ 3 = ((m : ℝ) ^ (-(b + ε))) ^ 2 := by
    rw [rpow_neg_sq hm0, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]
    congr 1
    push_cast
    ring
  have e2 : 16 * (6 / (6 * (m : ℝ))) ^ 3 * D m ^ 2 = 16 * D m ^ 2 / (m : ℝ) ^ 3 := by field_simp
  rw [e2, le_div_iff₀ (by positivity)] at h2
  refine le_of_sq_le_sq ?_ (ComplexTriangle.Proof.D_nonneg hm)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← e]
  linarith

theorem upper_transfer_back {b : ℝ} (h : UpperExp M (3 + 2 * b)) : UpperExp D b := by
  intro ε hε
  obtain ⟨C, h1⟩ := h (2 * ε) (by linarith)
  refine ⟨Real.sqrt (16 * max C 0), fun m hm => ?_⟩
  have hm0 := cast_pos hm
  have hp : 0 < (m : ℝ) ^ (-(b - ε)) := Real.rpow_pos_of_pos hm0 _
  have hq : 0 < (m : ℝ) ^ (-(3 + 2 * b - 2 * ε)) := Real.rpow_pos_of_pos hm0 _
  have hc : (0 : ℝ) < m.choose 3 := by exact_mod_cast Nat.choose_pos hm
  have hc' : (m.choose 3 : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow m 3
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have h2 : M m ≤ max C 0 * (m : ℝ) ^ (-(3 + 2 * b - 2 * ε)) :=
    (h1 m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
  have h3 := (ComplexTriangle.Proof.M_ge hm).trans h2
  rw [div_le_iff₀ (by positivity)] at h3
  have e : (m : ℝ) ^ (-(3 + 2 * b - 2 * ε)) * (m : ℝ) ^ 3 = ((m : ℝ) ^ (-(b - ε))) ^ 2 := by
    rw [rpow_neg_sq hm0, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]
    congr 1
    push_cast
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← e]
  calc D m ^ 2 ≤ max C 0 * (m : ℝ) ^ (-(3 + 2 * b - 2 * ε)) * (16 * (m.choose 3 : ℝ)) := h3
    _ ≤ max C 0 * (m : ℝ) ^ (-(3 + 2 * b - 2 * ε)) * (16 * (m : ℝ) ^ 3) := by gcongr
    _ = _ := by ring

theorem lower_iff (b : ℝ) : LowerExp D b ↔ LowerExp M (3 + 2 * b) := ⟨lower_transfer, lower_transfer_back⟩

theorem upper_iff (b : ℝ) : UpperExp D b ↔ UpperExp M (3 + 2 * b) := ⟨upper_transfer, upper_transfer_back⟩

/-! ### B1, B2, B3: the pinned theorems, conditional on Theorem 1.1 -/

theorem window_lower (h : LowerD) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * (n : ℝ) ^ (-(539 / 108 + ε)) ≤ M n := by
  have h1 : LowerExp M (3 + 2 * (215 / 216)) := lower_transfer h
  have e : (3 : ℝ) + 2 * (215 / 216) = 539 / 108 := by norm_num
  rw [e] at h1
  exact h1

theorem window_upper (h : UpperD) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C * (n : ℝ) ^ (-(25 / 6 - ε)) := by
  have h1 : UpperExp M (3 + 2 * (7 / 12)) := upper_transfer h
  have e : (3 : ℝ) + 2 * (7 / 12) = 25 / 6 := by norm_num
  rw [e] at h1
  exact h1

theorem exponents : (3 : ℚ) + 2 * (215 / 216) = 539 / 108 ∧ (3 : ℚ) + 2 * (7 / 12) = 25 / 6 := by norm_num

/-! ### The conclusions are equivalent to the hypotheses -/

theorem lowerD_iff :
    LowerD ↔ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * (n : ℝ) ^ (-(539 / 108 + ε)) ≤ M n := by
  refine ⟨window_lower, fun h => ?_⟩
  have e : (539 / 108 : ℝ) = 3 + 2 * (215 / 216) := by norm_num
  rw [e] at h
  exact lower_transfer_back h

theorem upperD_iff :
    UpperD ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → M n ≤ C * (n : ℝ) ^ (-(25 / 6 - ε)) := by
  refine ⟨window_upper, fun h => ?_⟩
  have e : (25 / 6 : ℝ) = 3 + 2 * (7 / 12) := by norm_num
  rw [e] at h
  exact upper_transfer_back h

end ComplexWindow.Proof
