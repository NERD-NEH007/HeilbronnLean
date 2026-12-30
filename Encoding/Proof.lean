import Encoding.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Roots

/-!
Proofs of the statements pinned in `Statement.lean`. Nothing here uses a theorem of that file: only its definitions.
-/
namespace Encoding
namespace Proof

variable {K : Type*} [Field K]

/-! ### G1 -/

lemma ne_two (h30 : (30 : K) ≠ 0) : (2 : K) ≠ 0 := fun h => h30 (by linear_combination 15 * h)
lemma ne_three (h30 : (30 : K) ≠ 0) : (3 : K) ≠ 0 := fun h => h30 (by linear_combination 10 * h)
lemma ne_five (h30 : (30 : K) ≠ 0) : (5 : K) ≠ 0 := fun h => h30 (by linear_combination 6 * h)

lemma det3_eq (u v w : Fin 3 → K) :
    det3 u v w = u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 + w 0 * u 1 * v 2
      - w 0 * v 1 * u 2 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem encoding (h30 : (30 : K) ≠ 0) (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) :
    det3 (colA (z 0)) (colA (z 1)) (colA (z 2)) + det3 (colB (z 0)) (colB (z 1)) (colB (z 2))
      - det3 (colC (z 0)) (colC (z 1)) (colC (z 2)) / 30 - 3 * det3 (colD (z 0)) (colD (z 1)) (colD (z 2)) = nv z ^ 3 := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := ne_three h30
  simp only [det3_eq, colA, colB, colC, colD, nv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize z 0 = a at *
  generalize z 1 = b at *
  generalize z 2 = c at *
  field_simp
  ring

/-! ### G2 -/

lemma nv_eq_zero_iff (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) : nv z = 0 ↔ Repeats z := by
  have h : z 0 * z 1 * z 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hz 0) (hz 1)) (hz 2)
  simp only [nv, Repeats, div_eq_zero_iff, h, or_false, mul_eq_zero, sub_eq_zero, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

theorem both_repeat_iff (l : K) (hl : ∀ t : K, t ^ 3 ≠ l) (x y : Fin 3 → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    nv x ^ 3 + l * nv y ^ 3 = 0 ↔ Repeats x ∧ Repeats y := by
  rw [← nv_eq_zero_iff x hx, ← nv_eq_zero_iff y hy]
  constructor
  · intro h
    have hy0 : nv y = 0 := by
      by_contra hne
      apply hl (-(nv x) / nv y)
      field_simp
      linear_combination -h
    refine ⟨?_, hy0⟩
    rw [hy0] at h
    have h' : nv x ^ 3 = 0 := by linear_combination h
    exact pow_eq_zero_iff (by norm_num) |>.mp h'
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

theorem exists_noncube [Fintype K] (h : Fintype.card K % 3 = 1) : ∃ l : K, ∀ t : K, t ^ 3 ≠ l := by
  classical
  by_contra hcon
  push Not at hcon
  have hsurj : Function.Surjective (fun t : K => t ^ 3) := hcon
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hdvd : 3 ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have h3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have h1 : (g : K) = 1 := hinj (by
    show (g : K) ^ 3 = 1 ^ 3
    rw [one_pow, ← Units.val_pow_eq_pow_val, h3, Units.val_one])
  have : g = 1 := Units.ext h1
  rw [this, orderOf_one] at hg
  norm_num at hg

/-! ### G3 -/

section Labels
open Polynomial

/-- The two functions whose fibers control all four ratios agree at `z` and `w` only if they are "in conflict". -/
def Conflict (w z : K) : Prop := -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = -(w⁻¹) ^ 3 - (w⁻¹) ^ 2 ∨ z ^ 5 = w ^ 5

lemma card_fiber_cubic [Fintype K] [DecidableEq K] (c : K) :
    (Finset.univ.filter fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = c).card ≤ 3 := by
  set p : K[X] := X ^ 3 + X ^ 2 + C c with hp
  have hdeg : p.natDegree = 3 := by rw [hp]; compute_degree!
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hsub : (Finset.univ.filter fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = c).image (fun z => z⁻¹) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots hp0]
    simp only [hp, IsRoot.def, eval_add, eval_pow, eval_X, eval_C]
    linear_combination -hz
  calc _ = _ := (Finset.card_image_of_injective _ inv_injective).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ = 3 := hdeg

lemma card_fiber_quintic [Fintype K] [DecidableEq K] (c : K) :
    (Finset.univ.filter fun z : K => z ^ 5 = c).card ≤ 5 := by
  have hsub : (Finset.univ.filter fun z : K => z ^ 5 = c) ⊆ (nthRoots 5 c).toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Multiset.mem_toFinset, mem_nthRoots (by norm_num)]
    exact hz
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ Multiset.card (nthRoots 5 c) := Multiset.toFinset_card_le _
    _ ≤ 5 := card_nthRoots 5 c

open Classical in
/-- One label is in conflict with at most seven elements, itself included. -/
lemma card_conflict [Fintype K] (w : K) : (Finset.univ.filter fun z : K => Conflict w z).card ≤ 7 := by
  have h1 := card_fiber_cubic (-(w⁻¹) ^ 3 - (w⁻¹) ^ 2)
  have h2 := card_fiber_quintic (w ^ 5)
  have h3 : 1 ≤ ((Finset.univ.filter fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = -(w⁻¹) ^ 3 - (w⁻¹) ^ 2) ∩
      (Finset.univ.filter fun z : K => z ^ 5 = w ^ 5)).card :=
    Finset.card_pos.mpr ⟨w, by simp⟩
  have h4 := Finset.card_union_add_card_inter
    (Finset.univ.filter fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = -(w⁻¹) ^ 3 - (w⁻¹) ^ 2)
    (Finset.univ.filter fun z : K => z ^ 5 = w ^ 5)
  have h5 : (Finset.univ.filter fun z : K => Conflict w z) =
      (Finset.univ.filter fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2 = -(w⁻¹) ^ 3 - (w⁻¹) ^ 2) ∪
      (Finset.univ.filter fun z : K => z ^ 5 = w ^ 5) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [h5]
  omega

/-- The labels, with the constant 7 in place of 14. -/
theorem exists_labels_seven [Fintype K] (h30 : (30 : K) ≠ 0) :
    ∃ S : Finset K, (∀ z ∈ S, z ≠ 0) ∧ Fintype.card K ≤ 7 * S.card + 1 ∧
      Set.InjOn (fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2) S ∧ Set.InjOn (fun z : K => -15 * z) S ∧
      Set.InjOn (fun z : K => -6 * z ^ 5) S ∧ Set.InjOn (fun z : K => (z⁻¹) ^ 5) S := by
  classical
  have h2 := ne_two h30
  have h3 := ne_three h30
  have h5 := ne_five h30
  -- a largest set of nonzero elements without conflicts
  let good : Finset (Finset K) := Finset.univ.filter fun S =>
    (∀ z ∈ S, z ≠ 0) ∧ ∀ w ∈ S, ∀ z ∈ S, Conflict w z → z = w
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card hne
  obtain ⟨hS0, hSc⟩ : (∀ z ∈ S, z ≠ 0) ∧ ∀ w ∈ S, ∀ z ∈ S, Conflict w z → z = w := by
    simpa [good] using hS
  have hsymm : ∀ w z : K, Conflict w z → Conflict z w := by
    rintro w z (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hcover : (Finset.univ : Finset K).erase 0 ⊆ S.biUnion fun w => Finset.univ.filter fun z => Conflict w z := by
    intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    by_contra hcon
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hcon
    have hzS : z ∉ S := fun h => hcon z h (Or.inr rfl)
    have hin : insert z S ∈ good := by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro y (rfl | hy)
        · exact hz0
        · exact hS0 y hy
      · rintro w (rfl | hw) y (rfl | hy) hc
        · rfl
        · exact absurd (hsymm _ _ hc) (hcon y hy)
        · exact absurd hc (hcon w hw)
        · exact hSc w hw y hy hc
    have := hmax _ hin
    rw [Finset.card_insert_of_notMem hzS] at this
    omega
  have hcard : Fintype.card K - 1 ≤ S.card * 7 := by
    calc Fintype.card K - 1 = ((Finset.univ : Finset K).erase 0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ S.card * 7 := Finset.card_biUnion_le_card_mul _ _ _ fun w _ => card_conflict w
  refine ⟨S, hS0, by omega, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw h
    exact hSc w hw z hz (Or.inl h)
  · intro z _ w _ h
    have h15 : (-15 : K) ≠ 0 := fun h => h30 (by linear_combination -2 * h)
    exact mul_left_cancel₀ h15 h
  · intro z hz w hw h
    have h6 : (-6 : K) ≠ 0 := fun h => h30 (by linear_combination -5 * h)
    exact hSc w hw z hz (Or.inr (mul_left_cancel₀ h6 h))
  · intro z hz w hw h
    refine hSc w hw z hz (Or.inr ?_)
    have h' : (z ^ 5)⁻¹ = (w ^ 5)⁻¹ := by simpa only [inv_pow] using h
    exact inv_injective h'

theorem exists_labels [Fintype K] (h30 : (30 : K) ≠ 0) :
    ∃ S : Finset K, (∀ z ∈ S, z ≠ 0) ∧ Fintype.card K ≤ 14 * S.card + 1 ∧
      Set.InjOn (fun z : K => -(z⁻¹) ^ 3 - (z⁻¹) ^ 2) S ∧ Set.InjOn (fun z : K => -15 * z) S ∧
      Set.InjOn (fun z : K => -6 * z ^ 5) S ∧ Set.InjOn (fun z : K => (z⁻¹) ^ 5) S := by
  obtain ⟨S, h0, hc, h⟩ := exists_labels_seven h30
  exact ⟨S, h0, by omega, h⟩

end Labels

/-! ### G4 -/

lemma natCast_dvd_iff (r : ℕ) (a : GaussianInt) : (r : GaussianInt) ∣ a ↔ (r : ℤ) ∣ a.re ∧ (r : ℤ) ∣ a.im := by
  have := Zsqrtd.intCast_dvd (d := -1) (r : ℤ) a
  rwa [Int.cast_natCast] at this

/-- Residues modulo a positive integer: `r ^ 2` of them. -/
lemma card_quotient (r : ℕ) (hr : 0 < r) : Nat.card (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) = r ^ 2 := by
  let f : Fin r × Fin r → GaussianInt ⧸ Ideal.span {(r : GaussianInt)} := fun p =>
    Ideal.Quotient.mk _ ⟨((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have h' := (natCast_dvd_iff r _).mp (Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq).mp h))
      obtain ⟨h1, h2⟩ := h'
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub] at h1 h2
      have e1 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
      have e2 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
      ext <;> simp only <;> omega
    · intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hr' : (0 : ℤ) < r := by exact_mod_cast hr
      have p1 := Int.emod_nonneg a.re hr'.ne'
      have p2 := Int.emod_nonneg a.im hr'.ne'
      have q1 := Int.emod_lt_of_pos a.re hr'
      have q2 := Int.emod_lt_of_pos a.im hr'
      refine ⟨(⟨(a.re % r).toNat, by omega⟩, ⟨(a.im % r).toNat, by omega⟩), ?_⟩
      apply (Ideal.Quotient.eq).mpr
      rw [Ideal.mem_span_singleton, natCast_dvd_iff]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p2]
      exact ⟨⟨-(a.re / r), by rw [Int.emod_def]; ring⟩, ⟨-(a.im / r), by rw [Int.emod_def]; ring⟩⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, sq]

theorem gaussian_quotient (r : ℕ) (hr : r.Prime) (h : r % 12 = 7) :
    (Ideal.span {(r : GaussianInt)}).IsMaximal ∧ Nat.card (GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) = r ^ 2 ∧
      r ^ 2 % 3 = 1 ∧ (30 : GaussianInt ⧸ Ideal.span {(r : GaussianInt)}) ≠ 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have hp : Prime (r : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three r (by omega)
  refine ⟨PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible, card_quotient r hr.pos, ?_, ?_⟩
  · have h3 : r % 3 = 1 := by omega
    rw [Nat.pow_mod, h3]
  · intro h0
    have h1 : Ideal.Quotient.mk (Ideal.span {(r : GaussianInt)}) ((30 : ℕ) : GaussianInt) = 0 := by
      rw [map_natCast]
      exact_mod_cast h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, natCast_dvd_iff] at h1
    have h2 := h1.1
    rw [Zsqrtd.re_natCast] at h2
    have h3 : r ∣ 30 := by exact_mod_cast h2
    have h4 := Nat.le_of_dvd (by norm_num) h3
    interval_cases r <;> omega

/-! ### G5 -/

lemma norm_sub_le (s t : GaussianInt) : (t - s).norm ≤ 2 * t.norm + 2 * s.norm := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub]
  nlinarith [sq_nonneg (t.re + s.re), sq_nonneg (t.im + s.im)]

/-- `|s| < L / 2` is enough, and `L > 0` follows from it. -/
theorem small_representative_half (L : ℕ) (s t : GaussianInt) (hs : 4 * s.norm < (L : ℤ) ^ 2)
    (ht : 4 * t.norm ≤ (L : ℤ) ^ 2) (hd : (L : GaussianInt) ∣ t - s) : t = s := by
  obtain ⟨k, hk⟩ := hd
  have h1 := norm_sub_le s t
  have h2 : (t - s).norm = (L : ℤ) ^ 2 * k.norm := by
    rw [hk, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, sq]
  by_contra hne
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by rw [hk, mul_zero]))
  have h3 : 1 ≤ k.norm := GaussianInt.norm_pos.mpr hk0
  nlinarith [sq_nonneg (L : ℤ)]

theorem small_representative (L : ℕ) (_hL : 0 < L) (s t : GaussianInt) (hs : 16 * s.norm < (L : ℤ) ^ 2)
    (ht : 4 * t.norm ≤ (L : ℤ) ^ 2) (hd : (L : GaussianInt) ∣ t - s) : t = s :=
  small_representative_half L s t (by linarith [GaussianInt.norm_nonneg s]) ht hd

end Proof
end Encoding
