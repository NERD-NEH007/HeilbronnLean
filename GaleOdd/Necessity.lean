import GaleOdd.Release
import Mathlib.Tactic.IntervalCases

/-! Which hypotheses are needed.
* `Odd n` and `5 ≤ n` are not: `least_ear_all`, `least_ear_equality_all`. For `regular_attains`, `3 ≤ n` is enough.
* `2 ≤ n` in `gm_bound` follows from `1 ≤ k < n`: `gm_bound_all`.
* `CCW` is: one closed star of five integer vectors breaks all three theorems without it. -/
namespace GaleOdd.Necessity
open Real Finset

theorem gm_bound_all (v : ℕ → ℝ × ℝ) (n : ℕ) (hv : CCW v n)
    (h1 : 1 ≤ ∏ i ∈ range n, D v n i 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (sin (k * π / n) / sin (π / n)) ^ n ≤ ∏ i ∈ range n, D v n i k :=
  Release.gm_bound v n (by omega) hv h1 k hk1 hkn

theorem least_ear_all (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i) :
    δ * (n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2) ≤ areaA v n + areaE v s n :=
  Pf.ear_main v s n hv hs δ hδ

theorem least_ear_equality_all (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i)
    (heq : areaA v n + areaE v s n = δ * (n / sin (π / n) ^ 2)) :
    bcount s n = 0 ∧ ∃ a b c e : ℝ, ∀ i < n,
      v i = (a * cos (i * π / n) + b * sin (i * π / n), c * cos (i * π / n) + e * sin (i * π / n)) :=
  Pf.equality_main v s n hv hs δ hδ heq

/-- A closed star: the edges of a convex pentagon run clockwise, with alternating signs. -/
def star : ℕ → ℝ × ℝ
  | 0 => (1, 0) | 1 => (-1, 1) | 2 => (-1, -1) | 3 => (1, 0) | 4 => (0, 2) | _ => 0

def sg (i : ℕ) : ℝ := (-1) ^ i

lemma star_closed : Closed star sg 5 := by
  refine ⟨fun i _ => neg_one_pow_eq_or ℝ i, ?_⟩
  ext <;> simp [sum_range_succ, star, sg] <;> norm_num

lemma star_d : ∀ i < 5, 1 ≤ d star 5 i := by
  intro i hi
  interval_cases i <;> norm_num [d, D, vext, cross, star]

lemma star_area : areaA star 5 + areaE star sg 5 = 8 := by
  norm_num [areaA, areaE, sum_range_succ, cross, star, sg]

lemma sin_sq_le : sin (π / 5) ^ 2 ≤ 1 / 2 := by
  have h : sin (π / 5) ≤ sin (π / 4) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  have h0 : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h4 : sin (π / 4) ^ 2 = 1 / 2 := by rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  nlinarith

lemma sin_pos5 : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- `gm_bound` fails without `CCW`. -/
theorem gm_bound_needs_ccw : ∃ v : ℕ → ℝ × ℝ, 1 ≤ ∏ i ∈ range 5, D v 5 i 1 ∧
    ¬ (sin ((2 : ℕ) * π / (5 : ℕ)) / sin (π / (5 : ℕ))) ^ 5 ≤ ∏ i ∈ range 5, D v 5 i 2 := by
  refine ⟨star, by norm_num [prod_range_succ, D, vext, cross, star], ?_⟩
  have h : ∏ i ∈ range 5, D star 5 i 2 = 0 := by norm_num [prod_range_succ, D, vext, cross, star]
  rw [h, not_le]
  have h2 : 0 < sin (((2 : ℕ) : ℝ) * π / (5 : ℕ)) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by push_cast; linarith [pi_pos])
  have := sin_pos5
  push_cast at h2 ⊢
  positivity

/-- `least_ear` fails without `CCW`. -/
theorem least_ear_needs_ccw : ∃ (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (δ : ℝ), Closed v s 5 ∧ (∀ i < 5, δ ≤ d v 5 i) ∧
    ¬ δ * ((5 : ℕ) / sin (π / (5 : ℕ)) ^ 2 + 4 * (bcount s 5 : ℝ) / (4 * cos (π / (5 : ℕ) / 2) ^ 2) ^ 2)
      ≤ areaA v 5 + areaE v s 5 := by
  refine ⟨star, sg, 1, star_closed, star_d, ?_⟩
  rw [star_area, one_mul, not_le]
  have h := sin_sq_le
  have h0 : 0 < sin (π / 5) ^ 2 := pow_pos sin_pos5 2
  have h1 : 10 ≤ 5 / sin (π / 5) ^ 2 := by rw [le_div_iff₀ h0]; linarith
  have h2 : 0 ≤ 4 * (bcount sg 5 : ℝ) / (4 * cos (π / 5 / 2) ^ 2) ^ 2 := by positivity
  push_cast
  linarith

/-- `least_ear_equality` fails without `CCW`. -/
theorem least_ear_equality_needs_ccw : ∃ (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (δ : ℝ), Closed v s 5 ∧
    (∀ i < 5, δ ≤ d v 5 i) ∧ areaA v 5 + areaE v s 5 = δ * ((5 : ℕ) / sin (π / (5 : ℕ)) ^ 2) ∧
    ¬ ∃ a b c e : ℝ, ∀ i < 5, v i = (a * cos (i * π / (5 : ℕ)) + b * sin (i * π / (5 : ℕ)),
      c * cos (i * π / (5 : ℕ)) + e * sin (i * π / (5 : ℕ))) := by
  have h := sin_sq_le
  have h0 : 0 < sin (π / 5) ^ 2 := pow_pos sin_pos5 2
  refine ⟨star, sg, 8 * sin (π / 5) ^ 2 / 5, star_closed, fun i hi => ?_, ?_, ?_⟩
  · exact le_trans (by linarith) (star_d i hi)
  · have := sin_pos5.ne'
    rw [star_area]; push_cast; field_simp
  · rintro ⟨a, b, c, e, H⟩
    have H0 := H 0 (by norm_num)
    have H1 := H 1 (by norm_num)
    have H2 := H 2 (by norm_num)
    have k1 : cross (star 0) (star 1) = (a * e - b * c) * sin (π / 5) := by
      rw [H0, H1]; simp [cross]; ring
    have k2 : cross (star 0) (star 2) = (a * e - b * c) * sin (2 * π / 5) := by
      rw [H0, H2]; simp [cross]; ring
    have s2 : 0 < sin (2 * π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have s1 := sin_pos5
    have e1 : cross (star 0) (star 1) = 1 := by norm_num [cross, star]
    have e2 : cross (star 0) (star 2) = -1 := by norm_num [cross, star]
    rw [e1] at k1
    rw [e2] at k2
    have hd : 0 < a * e - b * c := by
      by_contra hn
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) s1.le]
    nlinarith [mul_pos hd s2]

end GaleOdd.Necessity
