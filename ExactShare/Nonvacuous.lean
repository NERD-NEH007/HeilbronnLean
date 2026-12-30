/-
ExactShare/Nonvacuous.lean: no theorem of this module holds for an empty reason. Every hypothesis bundle has an example
that satisfies it, every bound is met with equality where it claims to be sharp, and the next constants fail.
-/
import ExactShare.Release

namespace AreaShare.ExactNonvacuous
open AreaShare

/-! Bundle `Feasible p 1` at three points and `Feasible p (1 / 4)` at four points (the attaining sets) -/

theorem three_bundle : Feasible (ofInt ![(0, 0), (1, 0), (0, 1)]) 1 := (attained_three _).2 (by simp [dbl, ofInt])
theorem four_bundle : Feasible (ofInt sq4) (1 / 4) := sq4_feasible

/-- A kite that is not a parallelogram does not attain `1 / 4`. -/
theorem four_other : ¬ Feasible (ofInt ![(0, 0), (1, 0), (2, 2), (0, 1)]) (1 / 4) := by
  rw [attained_four]
  rintro ⟨_, h | h | h⟩ <;> · have := congrArg Prod.fst h; simp [ofInt] at this; try norm_num at this

/-! Bundle `0 < s`, `Feasible p s` at five points (`five_bound`), convex and nonconvex -/

theorem five_value_pos : 0 < 4 / 25 * Real.sin (Real.pi / 5) ^ 2 := by
  have h := five_value
  by_contra hc
  have h1 : 0 < 5 * (1 + g ^ 2) := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 hc)]

/-- Satisfied with equality by the affinely regular pentagon. -/
theorem five_bundle : 0 < 4 / 25 * Real.sin (Real.pi / 5) ^ 2 ∧ Feasible pent (4 / 25 * Real.sin (Real.pi / 5) ^ 2) ∧
    5 * (1 + g ^ 2) * (4 / 25 * Real.sin (Real.pi / 5) ^ 2) = 1 := ⟨five_value_pos, pent_feasible, five_value⟩

/-- Five points with a triangle of the other orientation: no convex position in this order. -/
def nc5 : Fin 5 → ℤ × ℤ := ![(0, 6), (0, 4), (2, 0), (1, 4), (1, 6)]
theorem five_nonconvex_bundle : (0 : ℝ) < 1 / 39 ∧ Feasible (ofInt nc5) (1 / 39) :=
  ⟨by norm_num, feasible_of_int nc5 156 4 (by decide +kernel) (by norm_num) (by decide +kernel) _ (by norm_num)⟩

/-! Bundle `Feasible p s` at six points (`six_upper`) and `Feasible p (1 / 72)` (`six_unique`) -/

/-- The share of `hex` is exactly `1 / 72`. -/
theorem hex_exact (s : ℝ) : Feasible (ofInt hex) s ↔ s ≤ 1 / 72 := by
  rw [feasible_iff_of_int hex 72 1 (by decide +kernel) (by norm_num) (by decide +kernel)
    ⟨(0, 1, 2), by decide +kernel, by decide +kernel⟩]
  push_cast
  constructor <;> intro h <;> linarith

theorem hex_next : ¬ Feasible (ofInt hex) (1 / 71) := by rw [hex_exact]; norm_num
theorem hex_positive : (0 : ℝ) < 1 / 72 ∧ Feasible (ofInt hex) (1 / 72) := ⟨by norm_num, ExactRelease.hex_feasible⟩

/-- Bundle of `six_convex`, met with equality: `hex` with `m = 1`. -/
theorem convex_bundle : (0 : ℝ) < 1 ∧
    (∀ i j k : Fin 6, i < j → j < k → 1 ≤ dbl (ofInt hex i) (ofInt hex j) (ofInt hex k)) ∧
    total (ofInt hex) = 72 * 1 ^ 2 := by
  refine ⟨one_pos, fun i j k hij hjk => ?_, ?_⟩
  · have h : ∀ i j k : Fin 6, i < j → j < k → 1 ≤ dblZ (hex i) (hex j) (hex k) := by decide +kernel
    rw [dbl_ofInt]
    exact_mod_cast h i j k hij hjk
  · have h : totalZ hex = 72 := by decide +kernel
    rw [total_ofInt, h]; norm_num

/-- A sorted six-point set that is not in convex position, share `2 / 245`. -/
def nc6 : Fin 6 → ℤ × ℤ := ![(0, 0), (3, 1), (2, 2), (3, 4), (2, 4), (0, 1)]

theorem nonconvex_feasible : (0 : ℝ) < 2 / 245 ∧ Feasible (ofInt nc6) (2 / 245) :=
  ⟨by norm_num, feasible_of_int nc6 490 4 (by decide +kernel) (by norm_num) (by decide +kernel) _ (by norm_num)⟩

theorem area_nc6 (k : ℕ) : area (ofInt nc6) k = (dblZ (nc6 (tri6 k).1) (nc6 (tri6 k).2.1) (nc6 (tri6 k).2.2) : ℝ) :=
  dbl_ofInt _ _ _ _

/-- Bundle of `six_nonconvex` (and through it of `cert_sound`): `nc6` with `m = 2`. -/
theorem nonconvex_bundle : (0 : ℝ) < 2 ∧ (∀ k < 10, 0 < area (ofInt nc6) k) ∧ (∀ k < 20, 2 ≤ |area (ofInt nc6) k|) ∧
    word (ofInt nc6) ≠ 0 := by
  have h1 : ∀ k < 10, 0 < dblZ (nc6 (tri6 k).1) (nc6 (tri6 k).2.1) (nc6 (tri6 k).2.2) := by decide +kernel
  have h2 : ∀ k < 20, 2 ≤ (dblZ (nc6 (tri6 k).1) (nc6 (tri6 k).2.1) (nc6 (tri6 k).2.2)).natAbs := by decide +kernel
  have h3 : dblZ (nc6 (tri6 10).1) (nc6 (tri6 10).2.1) (nc6 (tri6 10).2.2) < 0 := by decide +kernel
  refine ⟨two_pos, fun k hk => by rw [area_nc6]; exact_mod_cast h1 k hk, fun k hk => ?_, fun hw => ?_⟩
  · rw [area_nc6, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h2 k hk
  · have hb : (word (ofInt nc6)).testBit 0 = decide (area (ofInt nc6) (10 + 0) < 0) := by
      rw [word, Nat.testBit_ofBits_lt _ _ (by norm_num)]
    rw [hw, Nat.zero_testBit, area_nc6] at hb
    exact of_decide_eq_false hb.symm (by exact_mod_cast h3)

/-- Bundle of `ears`, met with equality. -/
theorem ears_bundle : (3 : ℝ) * 1 ≤ 3 :=
  ears (m := 1) (T := 3) (a := 1) (b := 1) (c := 1) (a1 := 2) (a2 := 2) (b1 := 2) (b2 := 2) (c1 := 2) (c2 := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `sSup` is over a nonempty bounded set at every `n` used, so no value is the default `0`. -/
theorem values_pos : 0 < C 3 ∧ 0 < C 4 ∧ 0 < C 5 ∧ 0 < C 6 := by
  rw [ExactRelease.C_three, ExactRelease.C_four, ExactRelease.C_five, ExactRelease.C_six]
  exact ⟨by norm_num, by norm_num, five_value_pos, by norm_num⟩

end AreaShare.ExactNonvacuous
