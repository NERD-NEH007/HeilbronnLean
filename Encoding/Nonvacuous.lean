/-
Encoding/Nonvacuous.lean: every hypothesis bundle of the released theorems is satisfied by an explicit example, and all of
them hold together in the fields used later, `ℤ[i]` modulo a prime `r ≡ 7 (mod 12)`.
-/
import Encoding.Release
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace Encoding.Nonvacuous
open Encoding

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ### G1 -/

/-- The bundle of `encoding` over `ℚ`; the common value at the labels 1, 2, 3 is 1/27. -/
theorem encoding_bundle : (30 : ℚ) ≠ 0 ∧ (∀ i, (![1, 2, 3] : Fin 3 → ℚ) i ≠ 0) ∧ nv (![1, 2, 3] : Fin 3 → ℚ) ^ 3 = 1 / 27 := by
  refine ⟨by norm_num, fun i => by fin_cases i <;> norm_num, ?_⟩
  simp only [nv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The same bundle over the field with seven elements, where the common value is also nonzero. -/
theorem encoding_bundle_seven :
    (30 : ZMod 7) ≠ 0 ∧ (∀ i, (![1, 2, 3] : Fin 3 → ZMod 7) i ≠ 0) ∧ nv (![1, 2, 3] : Fin 3 → ZMod 7) ^ 3 ≠ 0 := by
  have hz : ∀ i, (![1, 2, 3] : Fin 3 → ZMod 7) i ≠ 0 := by decide
  exact ⟨by decide, hz, pow_ne_zero _ fun h => absurd ((Proof.nv_eq_zero_iff _ hz).mp h) (by unfold Repeats; decide)⟩

/-! ### G2 -/

/-- The bundle of `both_repeat_iff`, `l = 2` in the field with seven elements, with both sides true: the labels `x` and `y`
repeat at different pairs. -/
theorem both_repeat_true : (∀ t : ZMod 7, t ^ 3 ≠ 2) ∧ (∀ i, (![1, 1, 2] : Fin 3 → ZMod 7) i ≠ 0) ∧
    (∀ i, (![3, 4, 3] : Fin 3 → ZMod 7) i ≠ 0) ∧ Repeats (![1, 1, 2] : Fin 3 → ZMod 7) ∧
    Repeats (![3, 4, 3] : Fin 3 → ZMod 7) := by
  unfold Repeats
  decide

/-- The same bundle with both sides false, although one of the two labels repeats. -/
theorem both_repeat_false : (∀ t : ZMod 7, t ^ 3 ≠ 2) ∧ (∀ i, (![1, 1, 2] : Fin 3 → ZMod 7) i ≠ 0) ∧
    (∀ i, (![1, 2, 3] : Fin 3 → ZMod 7) i ≠ 0) ∧
    nv (![1, 1, 2] : Fin 3 → ZMod 7) ^ 3 + 2 * nv (![1, 2, 3] : Fin 3 → ZMod 7) ^ 3 ≠ 0 ∧
    ¬ Repeats (![1, 2, 3] : Fin 3 → ZMod 7) := by
  have hx : ∀ i, (![1, 1, 2] : Fin 3 → ZMod 7) i ≠ 0 := by decide
  have h0 : nv (![1, 1, 2] : Fin 3 → ZMod 7) = 0 := (Proof.nv_eq_zero_iff _ hx).mpr (by unfold Repeats; decide)
  refine ⟨by decide, hx, encoding_bundle_seven.2.1, ?_, by unfold Repeats; decide⟩
  rw [h0, zero_pow (by norm_num), zero_add]
  exact mul_ne_zero (by decide) encoding_bundle_seven.2.2

theorem noncube_bundle : Fintype.card (ZMod 7) % 3 = 1 := by rw [ZMod.card]

/-! ### G3 -/

theorem labels_bundle : (30 : ZMod 7) ≠ 0 := by decide

/-! ### G4 -/

theorem quotient_bundle : (Nat.Prime 7 ∧ 7 % 12 = 7) ∧ (Nat.Prime 19 ∧ 19 % 12 = 7) ∧ (Nat.Prime 31 ∧ 31 % 12 = 7) := by
  norm_num

/-- For every prime `r ≡ 7 (mod 12)` the quotient is a field in which the hypotheses of `encoding`, `both_repeat_iff`,
`exists_noncube` and `exists_labels` hold together: it has a noncube, 30 is not zero, and the label set has at least
`(r ^ 2 - 1) / 14` elements. -/
theorem all_together (r : ℕ) (hr : r.Prime) (h : r % 12 = 7) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = r ^ 2 ∧ (30 : K) ≠ 0 ∧ (∃ l : K, ∀ t : K, t ^ 3 ≠ l) ∧
      ∃ S : Finset K, (∀ z ∈ S, z ≠ 0) ∧ r ^ 2 ≤ 14 * S.card + 1 := by
  obtain ⟨hmax, hcard, h3, h30⟩ := Encoding.Release.gaussian_quotient r hr h
  let _ : Field (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) := Ideal.Quotient.field _
  have : Finite (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hr.ne_zero)
  let _ := Fintype.ofFinite (GaussianInt ⧸ Ideal.span {(r : GaussianInt)})
  have hc : Fintype.card (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) = r ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨S, h0, hS, _⟩ := Encoding.Release.exists_labels h30
  exact ⟨_, inferInstance, inferInstance, hc, h30, Encoding.Release.exists_noncube (by rw [hc, h3]), S, h0, hc ▸ hS⟩

/-! ### G5 -/

/-- The bundle of `small_representative` at `L = 100`, `s = t = 3 + 4i`. -/
theorem small_bundle : 0 < 100 ∧ 16 * (⟨3, 4⟩ : GaussianInt).norm < ((100 : ℕ) : ℤ) ^ 2 ∧
    4 * (⟨3, 4⟩ : GaussianInt).norm ≤ ((100 : ℕ) : ℤ) ^ 2 ∧
    ((100 : ℕ) : GaussianInt) ∣ (⟨3, 4⟩ : GaussianInt) - ⟨3, 4⟩ := by
  refine ⟨by norm_num, by norm_num [Zsqrtd.norm_def], by norm_num [Zsqrtd.norm_def], ?_⟩
  rw [sub_self]
  exact dvd_zero _

/-- Divisibility is needed: at `L = 100` the numbers `3 + 4i` and `5` satisfy the two size hypotheses and differ. -/
theorem small_needs_dvd : 16 * (⟨3, 4⟩ : GaussianInt).norm < ((100 : ℕ) : ℤ) ^ 2 ∧
    4 * (⟨5, 0⟩ : GaussianInt).norm ≤ ((100 : ℕ) : ℤ) ^ 2 ∧ (⟨5, 0⟩ : GaussianInt) ≠ ⟨3, 4⟩ := by
  refine ⟨by norm_num [Zsqrtd.norm_def], by norm_num [Zsqrtd.norm_def], by decide⟩

end Encoding.Nonvacuous
