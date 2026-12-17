/-
Disk10/Trig.lean: the values `S n = sin (n π / 9)` and the facts the proof needs about them:
the triple-sine identity, reflection `S (9 - n) = S n`, the shift `S (n + 9) = - S n`,
monotonicity for `n ≤ 4`, the lower bounds `S 1 ≤ S k` and `S 2 ≤ S k`, and `4 S 1 S 2 < 1`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Disk10
open Real

/-- `S n = sin (n π / 9)`. -/
noncomputable def S (n : ℕ) : ℝ := Real.sin (n * π / 9)

/-- If `x + y + z = π`, then `sin 2x + sin 2y + sin 2z = 4 sin x sin y sin z`. -/
theorem sin_two_mul_add_three (x y z : ℝ) (h : x + y + z = π) :
    sin (2 * x) + sin (2 * y) + sin (2 * z) = 4 * sin x * sin y * sin z := by
  have hz : z = π - (x + y) := by linarith
  subst hz
  rw [sin_pi_sub, show 2 * (π - (x + y)) = 2 * π - (2 * x + 2 * y) by ring, sin_two_pi_sub,
    sin_add, sin_add, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
  linear_combination (-4 * sin x * cos x) * sin_sq_add_cos_sq y +
    (-4 * sin y * cos y) * sin_sq_add_cos_sq x

theorem S_reflect (n : ℕ) (h : n ≤ 9) : S (9 - n) = S n := by
  unfold S
  rw [Nat.cast_sub h, show ((9 : ℕ) : ℝ) = 9 by norm_num,
    show (9 - (n : ℝ)) * π / 9 = π - n * π / 9 by ring, sin_pi_sub]

theorem S_add_nine (n : ℕ) : S (n + 9) = - S n := by
  unfold S
  rw [Nat.cast_add, show ((9 : ℕ) : ℝ) = 9 by norm_num,
    show ((n : ℝ) + 9) * π / 9 = n * π / 9 + π by ring, sin_add_pi]

theorem S_mono {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 4) : S m ≤ S n := by
  unfold S
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  apply sin_le_sin_of_le_of_le_pi_div_two
  · have := pi_pos; nlinarith
  · have := pi_pos; nlinarith
  · have := pi_pos; apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

theorem S_one_pos : 0 < S 1 := by
  unfold S
  apply sin_pos_of_pos_of_lt_pi
  · have := pi_pos; norm_num; positivity
  · have := pi_pos; norm_num; linarith

theorem S_ge_one {k : ℕ} (h1 : 1 ≤ k) (h8 : k ≤ 8) : S 1 ≤ S k := by
  by_cases hk : k ≤ 4
  · exact S_mono h1 hk
  · rw [← S_reflect k (by omega)]
    exact S_mono (by omega) (by omega)

theorem S_ge_two {k : ℕ} (h2 : 2 ≤ k) (h7 : k ≤ 7) : S 2 ≤ S k := by
  by_cases hk : k ≤ 4
  · exact S_mono h2 hk
  · rw [← S_reflect k (by omega)]
    exact S_mono (by omega) (by omega)

theorem S_one_le_abs {n : ℕ} (h1 : 1 ≤ n) (h17 : n ≤ 17) (h9 : n ≠ 9) : S 1 ≤ |S n| := by
  by_cases hn : n ≤ 8
  · exact (S_ge_one h1 hn).trans (le_abs_self _)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [S_add_nine, abs_neg]
    exact (S_ge_one (by omega) (by omega)).trans (le_abs_self _)

/-- `4 sin (π/9) sin (2π/9) < 1`, from `sin x < x` and `π < 3.15`. -/
theorem four_S_one_S_two_lt : 4 * S 1 * S 2 < 1 := by
  have hp := pi_pos
  have hpi := pi_lt_d2
  have h1 : S 1 < π / 9 := by
    have := sin_lt (show (0 : ℝ) < (1 : ℕ) * π / 9 by norm_num; positivity)
    unfold S; norm_num at this ⊢; linarith
  have h2 : S 2 < 2 * π / 9 := by
    have := sin_lt (show (0 : ℝ) < (2 : ℕ) * π / 9 by norm_num; positivity)
    unfold S; norm_num at this ⊢; linarith
  have h1p := S_one_pos
  have h2p : 0 < S 2 := lt_of_lt_of_le h1p (S_mono (by norm_num) (by norm_num))
  have : S 1 * S 2 < (π / 9) * (2 * π / 9) := mul_lt_mul'' h1 h2 h1p.le h2p.le
  nlinarith

end Disk10

