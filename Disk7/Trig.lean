/-
Disk7/Trig.lean: the values `S n = sin (n π / 7)` and the facts the Disk7 and Disk8 proofs need:
the triple-sine identity, reflection `S (7 - n) = S n`, the shift `S (n + 7) = - S n`, monotonicity for `n ≤ 3`,
the lower bounds `S 1 ≤ S k` and `S 2 ≤ S k`, and `1 < 4 S 1 S 2` (for Disk8).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Disk7
open Real

/-- `S n = sin (n π / 7)`. -/
noncomputable def S (n : ℕ) : ℝ := Real.sin (n * π / 7)

/-- If `x + y + z = π`, then `sin 2x + sin 2y + sin 2z = 4 sin x sin y sin z`. -/
theorem sin_two_mul_add_three (x y z : ℝ) (h : x + y + z = π) :
    sin (2 * x) + sin (2 * y) + sin (2 * z) = 4 * sin x * sin y * sin z := by
  have hz : z = π - (x + y) := by linarith
  subst hz
  rw [sin_pi_sub, show 2 * (π - (x + y)) = 2 * π - (2 * x + 2 * y) by ring, sin_two_pi_sub,
    sin_add, sin_add, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
  linear_combination (-4 * sin x * cos x) * sin_sq_add_cos_sq y +
    (-4 * sin y * cos y) * sin_sq_add_cos_sq x

theorem S_reflect (n : ℕ) (h : n ≤ 7) : S (7 - n) = S n := by
  unfold S
  rw [Nat.cast_sub h, show ((7 : ℕ) : ℝ) = 7 by norm_num,
    show (7 - (n : ℝ)) * π / 7 = π - n * π / 7 by ring, sin_pi_sub]

theorem S_add_seven (n : ℕ) : S (n + 7) = - S n := by
  unfold S
  rw [Nat.cast_add, show ((7 : ℕ) : ℝ) = 7 by norm_num,
    show ((n : ℝ) + 7) * π / 7 = n * π / 7 + π by ring, sin_add_pi]

theorem S_mono {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 3) : S m ≤ S n := by
  unfold S
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  apply sin_le_sin_of_le_of_le_pi_div_two
  · have := pi_pos; nlinarith
  · have := pi_pos; nlinarith
  · have := pi_pos; apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

theorem S_one_pos : 0 < S 1 := by
  unfold S
  apply sin_pos_of_pos_of_lt_pi
  · have := pi_pos; norm_num; positivity
  · have := pi_pos; norm_num; linarith

theorem S_two_pos : 0 < S 2 := S_one_pos.trans_le (S_mono (by norm_num) (by norm_num))

theorem S_ge_one {k : ℕ} (h1 : 1 ≤ k) (h6 : k ≤ 6) : S 1 ≤ S k := by
  by_cases hk : k ≤ 3
  · exact S_mono h1 hk
  · rw [← S_reflect k (by omega)]
    exact S_mono (by omega) (by omega)

theorem S_ge_two {k : ℕ} (h2 : 2 ≤ k) (h5 : k ≤ 5) : S 2 ≤ S k := by
  by_cases hk : k ≤ 3
  · exact S_mono h2 hk
  · rw [← S_reflect k (by omega)]
    exact S_mono (by omega) (by omega)

theorem S_one_le_abs {n : ℕ} (h1 : 1 ≤ n) (h13 : n ≤ 13) (h7 : n ≠ 7) : S 1 ≤ |S n| := by
  by_cases hn : n ≤ 6
  · exact (S_ge_one h1 hn).trans (le_abs_self _)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [S_add_seven, abs_neg]
    exact (S_ge_one (by omega) (by omega)).trans (le_abs_self _)

/-- `2/5 < sin (π/7)` and `7/10 < sin (2π/7)`, from `x - x³/6 < sin x` and `3 < π < 3.15`. -/
theorem S_one_gt : 2 / 5 < S 1 := by
  have h3 := pi_gt_three
  have h4 := pi_lt_d2
  have hs := sin_gt_sub_cube (x := π / 7) (by positivity)
  have hx1 : 3 / 7 < π / 7 := by linarith
  have hx2 : π / 7 < 1 / 2 := by norm_num at h4; linarith
  have : 2 / 5 < π / 7 - (π / 7) ^ 3 / 6 := by nlinarith [sq_nonneg (π / 7)]
  unfold S; norm_num; linarith

theorem S_two_gt : 7 / 10 < S 2 := by
  have h3 := pi_gt_three
  have h4 := pi_lt_d2
  have hs := sin_gt_sub_cube (x := 2 * π / 7) (by positivity)
  have hx1 : 6 / 7 < 2 * π / 7 := by linarith
  have hx2 : 2 * π / 7 < 9 / 10 := by norm_num at h4; linarith
  have : 7 / 10 < 2 * π / 7 - (2 * π / 7) ^ 3 / 6 := by nlinarith [sq_nonneg (2 * π / 7)]
  unfold S; norm_num; linarith

/-- `1 < 4 sin (π/7) sin (2π/7)`. -/
theorem one_lt_four_S_one_S_two : 1 < 4 * S 1 * S 2 := by
  have := S_one_gt
  have := S_two_gt
  nlinarith

end Disk7
