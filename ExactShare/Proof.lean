/-
ExactShare/Proof.lean: proofs of the pinned statements of `ExactShare/Statement.lean`.

* Y1 (three and four points): the averaging bound of `AreaShare` is attained; `attained_three`, `attained_four` give all
  attaining sets.
* Y2 (five points): sort the points by angle about an extreme one. The five Plücker relations among the ten areas are
  those of the complementary 2 x 5 minors; the concavity of the logarithm on their five-cycle gives the bound.
* Y3 (six points): sort in the same way. Of the 1024 sign words of the ten remaining areas, 962 violate a relation and 61
  nonconvex words have a rational certificate for `total ≥ 73 m ^ 2`, checked by the kernel. The convex word follows from
  `total ≥ 2 h ^ 2` and the smallest-ear inequality `h ≥ 6 m`, both proved here.
* Y4 (uniqueness): the nonconvex words are excluded by `73 > 72`; for the convex word every inequality is an equality.
-/
import ExactShare.Statement
import AreaShare.Proof
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import ExactShare.CertsCheck1
import ExactShare.CertsCheck2
import ExactShare.CertsCheck3
import ExactShare.CertsCheck4
import Batteries.Data.Nat.Lemmas

namespace AreaShare

/-! ### Relabeling and sorting -/

theorem total_perm {n : ℕ} (p : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) : total (fun i => p (σ i)) = total p := by
  rw [total_eq_scatter_proof, total_eq_scatter_proof, Equiv.sum_comp σ (fun i => (p i).1), Equiv.sum_comp σ (fun i => (p i).2),
    Equiv.sum_comp σ (fun i => (p i).1 ^ 2), Equiv.sum_comp σ (fun i => (p i).2 ^ 2),
    Equiv.sum_comp σ (fun i => (p i).1 * (p i).2)]

/-- A feasible bound holds for every triple of distinct indices, in any order. -/
theorem Feasible.le_dbl {n : ℕ} {p : Fin n → ℝ × ℝ} {s : ℝ} (h : Feasible p s) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : s * total p ≤ dbl (p i) (p j) (p k) ^ 2 := by
  have key : ∀ a b c : Fin n, a < b → b < c → s * total p ≤ dbl (p a) (p b) (p c) ^ 2 := fun a b c hab hbc =>
    h.2 (a, b, c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hbc⟩)
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · exact key i j k h1 h2
  · exact absurd (h1.trans h2) h3.not_gt
  · refine (key i k j h3 h2).trans (le_of_eq ?_); simp only [dbl]; ring
  · refine (key k i j h3 h1).trans (le_of_eq ?_); simp only [dbl]; ring
  · refine (key j i k h1 h3).trans (le_of_eq ?_); simp only [dbl]; ring
  · refine (key j k i h2 h3).trans (le_of_eq ?_); simp only [dbl]; ring
  · exact absurd (h2.trans h1) h3.not_gt
  · refine (key k j i h2 h1).trans (le_of_eq ?_); simp only [dbl]; ring

/-- Points with no three on a line can be relabeled so that every triangle `0 i j` with `0 < i < j` is positively
oriented: point `0` is extreme and the others are sorted by angle about it. -/
theorem exists_sorted {n : ℕ} (p : Fin (n + 3) → ℝ × ℝ)
    (h : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → dbl (p i) (p j) (p k) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (n + 3)), ∀ i j, 0 < i → i < j → 0 < dbl (p (σ 0)) (p (σ i)) (p (σ j)) := by
  -- a shear makes the first coordinates distinct
  have hinj : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j hij he
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 3), k ∉ ({i, j} : Finset (Fin (n + 3))) := by
      by_contra hc
      push Not at hc
      have h1 : (Finset.univ : Finset (Fin (n + 3))).card ≤ ({i, j} : Finset (Fin (n + 3))).card :=
        Finset.card_le_card fun x _ => hc x
      have h2 := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine h i j k hij (Ne.symm hk.2) (Ne.symm hk.1) ?_
    rw [he]; simp only [dbl]; ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i j, i ≠ j → (p i).1 + t * (p i).2 ≠ (p j).1 + t * (p j).2 := by
    have hfin : (⋃ q : Fin (n + 3) × Fin (n + 3),
        {t : ℝ | q.1 ≠ q.2 ∧ (p q.1).1 + t * (p q.1).2 = (p q.2).1 + t * (p q.2).2}).Finite := by
      refine Set.finite_iUnion fun q => Set.Subsingleton.finite ?_
      rintro a ⟨hq, ha⟩ b ⟨_, hb⟩
      by_contra hab
      have h1 : (a - b) * ((p q.1).2 - (p q.2).2) = 0 := by linear_combination ha - hb
      have h2 : (p q.1).2 = (p q.2).2 := by
        rcases mul_eq_zero.1 h1 with h3 | h3
        · exact absurd (sub_eq_zero.1 h3) hab
        · exact sub_eq_zero.1 h3
      exact hinj _ _ hq (Prod.ext (by rw [h2] at ha; linarith) h2)
    obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
    refine ⟨t, fun i j hij he => ht (Set.mem_iUnion.2 ⟨(i, j), hij, he⟩)⟩
  let X : Fin (n + 3) → ℝ := fun i => (p i).1 + t * (p i).2
  obtain ⟨a, ha⟩ := Finite.exists_min X
  have hX : ∀ i, i ≠ a → 0 < X i - X a := fun i hi =>
    sub_pos.2 (lt_of_le_of_ne (ha i) fun he => ht a i (Ne.symm hi) he)
  let f : Fin (n + 3) → WithBot ℝ := fun i => if i = a then ⊥ else (((p i).2 - (p a).2) / (X i - X a) : ℝ)
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  refine ⟨Tuple.sort f, ?_⟩
  have h0 : Tuple.sort f 0 = a := by
    obtain ⟨k, hk⟩ := (Tuple.sort f).surjective a
    have h1 : f (Tuple.sort f 0) ≤ f (Tuple.sort f k) := hmono (Fin.zero_le k)
    rw [hk] at h1
    by_contra hc
    simp only [f, if_neg hc, if_true, le_bot_iff, WithBot.coe_ne_bot] at h1
  intro i j hi hij
  have hia : Tuple.sort f i ≠ a := fun he => hi.ne' ((Tuple.sort f).injective (he.trans h0.symm))
  have hja : Tuple.sort f j ≠ a := fun he => (hi.trans hij).ne' ((Tuple.sort f).injective (he.trans h0.symm))
  have hne : Tuple.sort f i ≠ Tuple.sort f j := fun he => hij.ne ((Tuple.sort f).injective he)
  have h1 : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := hmono hij.le
  simp only [f, if_neg hia, if_neg hja, WithBot.coe_le_coe] at h1
  rw [h0]
  generalize Tuple.sort f i = u at *
  generalize Tuple.sort f j = v at *
  rw [div_le_div_iff₀ (hX u hia) (hX v hja)] at h1
  refine lt_of_le_of_ne ?_ (Ne.symm (h a u v (Ne.symm hia) hne (Ne.symm hja)))
  simp only [X] at h1
  simp only [dbl]
  linarith

/-- The common start of the upper bounds: relabel, and pass from the share `s` to a least area `m`. -/
theorem reduce {n : ℕ} (p : Fin (n + 3) → ℝ × ℝ) (s : ℝ) (hs : 0 < s) (h : Feasible p s) :
    ∃ (σ : Equiv.Perm (Fin (n + 3))) (m : ℝ), 0 < m ∧ m ^ 2 = s * total p ∧ total (fun i => p (σ i)) = total p ∧
      (∀ i j, 0 < i → i < j → 0 < dbl (p (σ 0)) (p (σ i)) (p (σ j))) ∧
      ∀ i j k, i < j → j < k → m ≤ |dbl (p (σ i)) (p (σ j)) (p (σ k))| := by
  have hpos : 0 < s * total p := mul_pos hs h.1
  have hne : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → dbl (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk hik h0
    have h1 := h.le_dbl hij hjk hik
    rw [h0] at h1
    linarith
  obtain ⟨σ, hσ⟩ := exists_sorted p hne
  refine ⟨σ, √(s * total p), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le, total_perm p σ, hσ, fun i j k hij hjk => ?_⟩
  exact Real.sqrt_le_iff.2 ⟨abs_nonneg _, by
    rw [sq_abs]
    exact h.le_dbl (σ.injective.ne hij.ne) (σ.injective.ne hjk.ne) (σ.injective.ne (hij.trans hjk).ne)⟩

/-- A constant that is feasible somewhere and bounds every share is the value of `C`. -/
theorem C_eq_of {n : ℕ} {c : ℝ} (hc : ∃ p : Fin n → ℝ × ℝ, Feasible p c) (hu : ∀ (p : Fin n → ℝ × ℝ) s, Feasible p s → s ≤ c) :
    C n = c :=
  IsGreatest.csSup_eq ⟨hc, fun s ⟨p, hp⟩ => hu p s hp⟩

/-! ### Y1: three and four points -/

theorem triples_three : triples 3 = {(0, 1, 2)} := by decide
theorem triples_four : triples 4 = {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} := by decide

theorem total_three (p : Fin 3 → ℝ × ℝ) : total p = dbl (p 0) (p 1) (p 2) ^ 2 := by
  rw [total, triples_three, Finset.sum_singleton]

theorem total_four (p : Fin 4 → ℝ × ℝ) : total p = dbl (p 0) (p 1) (p 2) ^ 2 + dbl (p 0) (p 1) (p 3) ^ 2
    + dbl (p 0) (p 2) (p 3) ^ 2 + dbl (p 1) (p 2) (p 3) ^ 2 := by
  rw [total, triples_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- Three points attain `C 3 = 1` exactly when they are not collinear. -/
theorem attained_three (p : Fin 3 → ℝ × ℝ) : Feasible p 1 ↔ dbl (p 0) (p 1) (p 2) ≠ 0 := by
  constructor
  · intro h h0
    have := h.1
    rw [total_three, h0] at this
    norm_num at this
  · intro h
    refine ⟨by rw [total_three]; positivity, fun t ht => ?_⟩
    rw [triples_three, Finset.mem_singleton] at ht
    rw [ht, total_three, one_mul]

/-- The unit square. -/
def sq4 : Fin 4 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

theorem sq4_feasible : Feasible (ofInt sq4) (1 / 4) :=
  feasible_of_int sq4 4 1 (by decide +kernel) (by norm_num) (by decide +kernel) _ (by norm_num)

theorem C_three_proof : C 3 = 1 := by
  refine C_eq_of ⟨ofInt ![(0, 0), (1, 0), (0, 1)], (attained_three _).2 (by simp [dbl, ofInt])⟩ fun p s hp => ?_
  have h := feasible_le_average_proof le_rfl p s hp
  norm_num at h
  exact h

theorem C_four_proof : C 4 = 1 / 4 := by
  refine C_eq_of ⟨_, sq4_feasible⟩ fun p s hp => ?_
  have h := feasible_le_average_proof (by norm_num) p s hp
  have hc : ((4).choose 3 : ℝ) = 4 := by norm_num [Nat.choose]
  rw [hc] at h
  linarith

/-- Four points attain `C 4 = 1 / 4` exactly when they are the vertices of a parallelogram, in some order. -/
theorem attained_four (p : Fin 4 → ℝ × ℝ) : Feasible p (1 / 4) ↔
    dbl (p 0) (p 1) (p 2) ≠ 0 ∧ (p 0 + p 1 = p 2 + p 3 ∨ p 0 + p 2 = p 1 + p 3 ∨ p 0 + p 3 = p 1 + p 2) := by
  have ht := total_four p
  constructor
  · intro h
    have h1 := h.le_dbl (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    have h2 := h.le_dbl (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
    have h3 := h.le_dbl (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    have h4 := h.le_dbl (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    have h0 := h.1
    have e2 : dbl (p 0) (p 1) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2 := by linarith
    have e3 : dbl (p 0) (p 2) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2 := by linarith
    have e4 : dbl (p 1) (p 2) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2 := by linarith
    have hne : dbl (p 0) (p 1) (p 2) ≠ 0 := by
      intro hz
      rw [hz] at e2 e3 e4 ht
      rw [e2, e3, e4] at ht
      norm_num at ht
      linarith
    refine ⟨hne, ?_⟩
    have l0 : dbl (p 1) (p 2) (p 3) - dbl (p 0) (p 2) (p 3) + dbl (p 0) (p 1) (p 3) - dbl (p 0) (p 1) (p 2) = 0 := by
      simp only [dbl]; ring
    have l1 : dbl (p 0) (p 1) (p 2) * (p 3).1 = dbl (p 1) (p 2) (p 3) * (p 0).1 - dbl (p 0) (p 2) (p 3) * (p 1).1
        + dbl (p 0) (p 1) (p 3) * (p 2).1 := by simp only [dbl]; ring
    have l2 : dbl (p 0) (p 1) (p 2) * (p 3).2 = dbl (p 1) (p 2) (p 3) * (p 0).2 - dbl (p 0) (p 2) (p 3) * (p 1).2
        + dbl (p 0) (p 1) (p 3) * (p 2).2 := by simp only [dbl]; ring
    have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 e2
    have c3 := sq_eq_sq_iff_eq_or_eq_neg.1 e3
    have c4 := sq_eq_sq_iff_eq_or_eq_neg.1 e4
    generalize dbl (p 0) (p 1) (p 2) = a at *
    generalize dbl (p 0) (p 1) (p 3) = b at *
    generalize dbl (p 0) (p 2) (p 3) = c at *
    generalize dbl (p 1) (p 2) (p 3) = d at *
    rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> rcases c4 with rfl | rfl <;>
      first
      | exact absurd (by linarith) hne
      | exact Or.inl (Prod.ext (mul_left_cancel₀ hne (by simp only [Prod.fst_add]; linarith))
          (mul_left_cancel₀ hne (by simp only [Prod.snd_add]; linarith)))
      | exact Or.inr (Or.inl (Prod.ext (mul_left_cancel₀ hne (by simp only [Prod.fst_add]; linarith))
          (mul_left_cancel₀ hne (by simp only [Prod.snd_add]; linarith))))
      | exact Or.inr (Or.inr (Prod.ext (mul_left_cancel₀ hne (by simp only [Prod.fst_add]; linarith))
          (mul_left_cancel₀ hne (by simp only [Prod.snd_add]; linarith))))
  · rintro ⟨hne, hp⟩
    have hall : dbl (p 0) (p 1) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2 ∧ dbl (p 0) (p 2) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2
        ∧ dbl (p 1) (p 2) (p 3) ^ 2 = dbl (p 0) (p 1) (p 2) ^ 2 := by
      rcases hp with hp | hp | hp
      · have : p 3 = p 0 + p 1 - p 2 := by rw [hp]; abel
        rw [this]; refine ⟨?_, ?_, ?_⟩ <;> simp only [dbl, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      · have : p 3 = p 0 + p 2 - p 1 := by rw [hp]; abel
        rw [this]; refine ⟨?_, ?_, ?_⟩ <;> simp only [dbl, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      · have : p 3 = p 1 + p 2 - p 0 := by rw [← hp]; abel
        rw [this]; refine ⟨?_, ?_, ?_⟩ <;> simp only [dbl, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hall.1, hall.2.1, hall.2.2] at ht
    refine ⟨by rw [ht]; positivity, fun t hm => ?_⟩
    rw [triples_four] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp only [hall.1, hall.2.1, hall.2.2] <;> linarith

/-! ### Y2: five points

Sorted about an extreme point, the ten signed areas satisfy the five Plücker relations (one for each pivot). In absolute
value every relation reads `d * d' = s * s' + s'' * d''`: this is the statement that the complementary `2 x 5` minors
come from five plane vectors, whose five "diagonal" minors `d` are arranged in a cycle. The concavity of the logarithm
then gives `∑ d ^ 2 ≥ 5 g ^ 2 m ^ 2` with the golden ratio `g`. -/

/-- The golden ratio. -/
noncomputable def g : ℝ := (1 + √5) / 2

theorem g_sq : g ^ 2 = g + 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold g
  linear_combination (1 / 4) * h

theorem g_gt : 1 < g := by
  have h : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold g
  linarith

/-- Concavity of the logarithm between `1` and `y`. -/
theorem log_concave {l y : ℝ} (h0 : 0 < l) (h1 : l < 1) (hy : 0 < y) : l * Real.log y ≤ Real.log (1 - l + l * y) := by
  have hz : 0 < 1 - l + l * y := by nlinarith [mul_pos h0 hy]
  have a1 := Real.log_le_sub_one_of_pos (div_pos hy hz)
  have a2 := Real.log_le_sub_one_of_pos (div_pos one_pos hz)
  rw [Real.log_div hy.ne' hz.ne'] at a1
  rw [Real.log_div one_ne_zero hz.ne', Real.log_one] at a2
  have e : l * (y / (1 - l + l * y)) + (1 - l) * (1 / (1 - l + l * y)) = 1 := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left a1 h0.le, mul_le_mul_of_nonneg_left a2 (sub_pos.2 h1).le]

/-- Five positive numbers in a cycle with `y_i * y_{i+1} ≥ 1 - l + l * y_{i+3}` have square sum at least `5`. -/
theorem penta_one {l y0 y1 y2 y3 y4 : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (h3 : 0 < y3) (h4 : 0 < y4) (r0 : 1 - l + l * y3 ≤ y0 * y1) (r1 : 1 - l + l * y4 ≤ y1 * y2)
    (r2 : 1 - l + l * y0 ≤ y2 * y3) (r3 : 1 - l + l * y1 ≤ y3 * y4) (r4 : 1 - l + l * y2 ≤ y4 * y0) :
    5 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 := by
  have key : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w → 1 - l + l * w ≤ u * v →
      l * Real.log w ≤ Real.log u + Real.log v := by
    intro u v w hu hv hw h
    rw [← Real.log_mul hu.ne' hv.ne']
    exact (log_concave hl0 hl1 hw).trans (Real.log_le_log (by nlinarith [mul_pos hl0 hw]) h)
  have sq : ∀ {u : ℝ}, 0 < u → 2 * Real.log u ≤ u ^ 2 - 1 := by
    intro u hu
    have := Real.log_le_sub_one_of_pos (pow_pos hu 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have k0 := key h0 h1 h3 r0
  have k1 := key h1 h2 h4 r1
  have k2 := key h2 h3 h0 r2
  have k3 := key h3 h4 h1 r3
  have k4 := key h4 h0 h2 r4
  have hsum : 0 ≤ Real.log y0 + Real.log y1 + Real.log y2 + Real.log y3 + Real.log y4 := by nlinarith
  linarith [sq h0, sq h1, sq h2, sq h3, sq h4]

/-- The five diagonals, each at least `m`, with the relations of the pentagon. -/
theorem penta {m e0 e1 e2 e3 e4 : ℝ} (hm : 0 < m) (h0 : m ≤ e0) (h1 : m ≤ e1) (h2 : m ≤ e2) (h3 : m ≤ e3) (h4 : m ≤ e4)
    (r0 : m ^ 2 + m * e3 ≤ e0 * e1) (r1 : m ^ 2 + m * e4 ≤ e1 * e2) (r2 : m ^ 2 + m * e0 ≤ e2 * e3)
    (r3 : m ^ 2 + m * e1 ≤ e3 * e4) (r4 : m ^ 2 + m * e2 ≤ e4 * e0) :
    5 * g ^ 2 * m ^ 2 ≤ e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2 := by
  have hg := g_gt
  have hg0 : 0 < g := by linarith
  have hgm : 0 < g * m := mul_pos hg0 hm
  have pos : ∀ {e : ℝ}, m ≤ e → 0 < e / (g * m) := fun h => div_pos (hm.trans_le h) hgm
  have rel : ∀ {u v w : ℝ}, m ^ 2 + m * w ≤ u * v → 1 - 1 / g + 1 / g * (w / (g * m)) ≤ u / (g * m) * (v / (g * m)) := by
    intro u v w h
    have e1 : 1 - 1 / g + 1 / g * (w / (g * m)) = (m ^ 2 + m * w) / (g * m) ^ 2 := by
      field_simp
      linear_combination m * g_sq
    have e2 : u / (g * m) * (v / (g * m)) = u * v / (g * m) ^ 2 := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h (by positivity)
  have h := penta_one (div_pos one_pos hg0) ((div_lt_one hg0).2 hg) (pos h0) (pos h1) (pos h2) (pos h3) (pos h4)
    (rel r0) (rel r1) (rel r2) (rel r3) (rel r4)
  have e : (e0 / (g * m)) ^ 2 + (e1 / (g * m)) ^ 2 + (e2 / (g * m)) ^ 2 + (e3 / (g * m)) ^ 2 + (e4 / (g * m)) ^ 2
      = (e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2) / (g * m) ^ 2 := by
    simp only [div_pow, add_div]
  rw [e, le_div_iff₀ (by positivity)] at h
  linarith

/-- One relation `B = s * s' + s'' * d` with all four factors at least `m`. -/
theorem rel {m B s s' s'' d : ℝ} (hm : 0 < m) (h1 : m ≤ s) (h2 : m ≤ s') (h3 : m ≤ s'') (h4 : m ≤ d)
    (h : B = s * s' + s'' * d) : m ^ 2 + m * d ≤ B := by
  have a1 := mul_le_mul h1 h2 hm.le (hm.le.trans h1)
  have a2 := mul_le_mul_of_nonneg_right h3 (hm.le.trans h4)
  linarith [sq m]

theorem sq_le {m s : ℝ} (hm : 0 < m) (h : m ≤ s) : m ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hm.le h 2

/-- The bound for ten numbers with the sign pattern and the five Plücker relations of a sorted five-point set. -/
theorem five_core {m T a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ} (hm : 0 < m)
    (h0 : m ≤ a0) (h1 : m ≤ a1) (h2 : m ≤ a2) (h3 : m ≤ a3) (h4 : m ≤ a4) (h5 : m ≤ a5)
    (h6 : m ≤ |a6|) (h7 : m ≤ |a7|) (h8 : m ≤ |a8|) (h9 : m ≤ |a9|)
    (g0 : a0 * a5 - a1 * a4 + a2 * a3 = 0)
    (g1 : -(a0 * a8) + a1 * a7 - a2 * a6 = 0)
    (g2 : a0 * a9 - a3 * a7 + a4 * a6 = 0)
    (g3 : -(a1 * a9) + a3 * a8 - a5 * a6 = 0)
    (g4 : a2 * a9 - a4 * a8 + a5 * a7 = 0)
    (ht : T = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2 + a9 ^ 2) :
    5 * (1 + g ^ 2) * m ^ 2 ≤ T := by
  rcases le_abs.1 h6 with h6 | h6 <;> rcases le_abs.1 h7 with h7 | h7 <;> rcases le_abs.1 h8 with h8 | h8 <;>
    rcases le_abs.1 h9 with h9 | h9
  · -- signs + + + +
    have := penta hm h1 h4 h8 h3 h7
      (rel hm h0 h5 h2 h3 (by linear_combination (-1) * g0))
      (rel hm h2 h9 h5 h7 (by linear_combination (-1) * g4))
      (rel hm h5 h6 h9 h1 (by linear_combination (1) * g3))
      (rel hm h0 h9 h6 h4 (by linear_combination (-1) * g2))
      (rel hm h2 h6 h0 h8 (by linear_combination (1) * g1))
    linarith only [this, ht, sq_le hm h0, sq_le hm h2, sq_le hm h5, sq_le hm h6, sq_le hm h9]
  · -- signs + + + -
    have := penta hm h1 h4 h6 h5 h7
      (rel hm h2 h3 h0 h5 (by linear_combination (-1) * g0))
      (rel hm h0 h9 h3 h7 (by linear_combination (1) * g2))
      (rel hm h3 h8 h9 h1 (by linear_combination (-1) * g3))
      (rel hm h2 h9 h8 h4 (by linear_combination (1) * g4))
      (rel hm h0 h8 h2 h6 (by linear_combination (1) * g1))
    linarith only [this, ht, sq_le hm h0, sq_le hm h2, sq_le hm h3, sq_le hm h8, sq_le hm h9]
  · -- signs + + - +
    refine absurd g3 ?_
    nlinarith only [mul_pos (hm.trans_le h1) (hm.trans_le h9), mul_pos (hm.trans_le h3) (hm.trans_le h8),
      mul_pos (hm.trans_le h5) (hm.trans_le h6)]
  · -- signs + + - -
    have := penta hm h1 h4 h6 h2 h9
      (rel hm h0 h5 h3 h2 (by linear_combination (-1) * g0))
      (rel hm h3 h7 h0 h9 (by linear_combination (1) * g2))
      (rel hm h0 h8 h7 h1 (by linear_combination (-1) * g1))
      (rel hm h5 h7 h8 h4 (by linear_combination (-1) * g4))
      (rel hm h3 h8 h5 h6 (by linear_combination (1) * g3))
    linarith only [this, ht, sq_le hm h0, sq_le hm h3, sq_le hm h5, sq_le hm h7, sq_le hm h8]
  · -- signs + - + +
    refine absurd g1 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h8), mul_pos (hm.trans_le h1) (hm.trans_le h7),
      mul_pos (hm.trans_le h2) (hm.trans_le h6)]
  · -- signs + - + -
    refine absurd g1 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h8), mul_pos (hm.trans_le h1) (hm.trans_le h7),
      mul_pos (hm.trans_le h2) (hm.trans_le h6)]
  · -- signs + - - +
    refine absurd g2 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h9), mul_pos (hm.trans_le h3) (hm.trans_le h7),
      mul_pos (hm.trans_le h4) (hm.trans_le h6)]
  · -- signs + - - -
    have := penta hm h1 h4 h8 h0 h9
      (rel hm h2 h3 h5 h0 (by linear_combination (-1) * g0))
      (rel hm h5 h7 h2 h9 (by linear_combination (1) * g4))
      (rel hm h2 h6 h7 h1 (by linear_combination (1) * g1))
      (rel hm h3 h7 h6 h4 (by linear_combination (-1) * g2))
      (rel hm h5 h6 h3 h8 (by linear_combination (1) * g3))
    linarith only [this, ht, sq_le hm h2, sq_le hm h3, sq_le hm h5, sq_le hm h6, sq_le hm h7]
  · -- signs - + + +
    have := penta hm h1 h4 h8 h0 h9
      (rel hm h2 h3 h5 h0 (by linear_combination (-1) * g0))
      (rel hm h5 h7 h2 h9 (by linear_combination (-1) * g4))
      (rel hm h2 h6 h7 h1 (by linear_combination (-1) * g1))
      (rel hm h3 h7 h6 h4 (by linear_combination (1) * g2))
      (rel hm h5 h6 h3 h8 (by linear_combination (-1) * g3))
    linarith only [this, ht, sq_le hm h2, sq_le hm h3, sq_le hm h5, sq_le hm h6, sq_le hm h7]
  · -- signs - + + -
    refine absurd g2 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h9), mul_pos (hm.trans_le h3) (hm.trans_le h7),
      mul_pos (hm.trans_le h4) (hm.trans_le h6)]
  · -- signs - + - +
    refine absurd g1 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h8), mul_pos (hm.trans_le h1) (hm.trans_le h7),
      mul_pos (hm.trans_le h2) (hm.trans_le h6)]
  · -- signs - + - -
    refine absurd g1 ?_
    nlinarith only [mul_pos (hm.trans_le h0) (hm.trans_le h8), mul_pos (hm.trans_le h1) (hm.trans_le h7),
      mul_pos (hm.trans_le h2) (hm.trans_le h6)]
  · -- signs - - + +
    have := penta hm h1 h4 h6 h2 h9
      (rel hm h0 h5 h3 h2 (by linear_combination (-1) * g0))
      (rel hm h3 h7 h0 h9 (by linear_combination (-1) * g2))
      (rel hm h0 h8 h7 h1 (by linear_combination (1) * g1))
      (rel hm h5 h7 h8 h4 (by linear_combination (1) * g4))
      (rel hm h3 h8 h5 h6 (by linear_combination (-1) * g3))
    linarith only [this, ht, sq_le hm h0, sq_le hm h3, sq_le hm h5, sq_le hm h7, sq_le hm h8]
  · -- signs - - + -
    refine absurd g3 ?_
    nlinarith only [mul_pos (hm.trans_le h1) (hm.trans_le h9), mul_pos (hm.trans_le h3) (hm.trans_le h8),
      mul_pos (hm.trans_le h5) (hm.trans_le h6)]
  · -- signs - - - +
    have := penta hm h1 h4 h6 h5 h7
      (rel hm h2 h3 h0 h5 (by linear_combination (-1) * g0))
      (rel hm h0 h9 h3 h7 (by linear_combination (-1) * g2))
      (rel hm h3 h8 h9 h1 (by linear_combination (1) * g3))
      (rel hm h2 h9 h8 h4 (by linear_combination (-1) * g4))
      (rel hm h0 h8 h2 h6 (by linear_combination (-1) * g1))
    linarith only [this, ht, sq_le hm h0, sq_le hm h2, sq_le hm h3, sq_le hm h8, sq_le hm h9]
  · -- signs - - - -
    have := penta hm h1 h4 h8 h3 h7
      (rel hm h0 h5 h2 h3 (by linear_combination (-1) * g0))
      (rel hm h2 h9 h5 h7 (by linear_combination (1) * g4))
      (rel hm h5 h6 h9 h1 (by linear_combination (-1) * g3))
      (rel hm h0 h9 h6 h4 (by linear_combination (1) * g2))
      (rel hm h2 h6 h0 h8 (by linear_combination (-1) * g1))
    linarith only [this, ht, sq_le hm h0, sq_le hm h2, sq_le hm h5, sq_le hm h6, sq_le hm h9]

theorem triples_five : triples 5 = {(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4),
    (1, 3, 4), (2, 3, 4)} := by decide

theorem total_five (p : Fin 5 → ℝ × ℝ) : total p = dbl (p 0) (p 1) (p 2) ^ 2 + dbl (p 0) (p 1) (p 3) ^ 2
    + dbl (p 0) (p 1) (p 4) ^ 2 + dbl (p 0) (p 2) (p 3) ^ 2 + dbl (p 0) (p 2) (p 4) ^ 2 + dbl (p 0) (p 3) (p 4) ^ 2
    + dbl (p 1) (p 2) (p 3) ^ 2 + dbl (p 1) (p 2) (p 4) ^ 2 + dbl (p 1) (p 3) (p 4) ^ 2 + dbl (p 2) (p 3) (p 4) ^ 2 := by
  rw [total, triples_five]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- Five points, convex or not: the total is at least `5 (1 + g ^ 2)` times the least squared doubled area. -/
theorem five_bound (p : Fin 5 → ℝ × ℝ) (s : ℝ) (hs : 0 < s) (h : Feasible p s) : 5 * (1 + g ^ 2) * s ≤ 1 := by
  obtain ⟨σ, m, hm, hm2, htot, hpos, hle⟩ := reduce p s hs h
  have lb : ∀ i j, 0 < i → i < j → m ≤ dbl (p (σ 0)) (p (σ i)) (p (σ j)) := fun i j hi hij => by
    have := hle 0 i j hi hij
    rwa [abs_of_pos (hpos i j hi hij)] at this
  have := five_core hm (lb 1 2 (by decide) (by decide)) (lb 1 3 (by decide) (by decide)) (lb 1 4 (by decide) (by decide))
    (lb 2 3 (by decide) (by decide)) (lb 2 4 (by decide) (by decide)) (lb 3 4 (by decide) (by decide))
    (hle 1 2 3 (by decide) (by decide)) (hle 1 2 4 (by decide) (by decide)) (hle 1 3 4 (by decide) (by decide))
    (hle 2 3 4 (by decide) (by decide)) (by simp only [dbl]; ring) (by simp only [dbl]; ring) (by simp only [dbl]; ring)
    (by simp only [dbl]; ring) (by simp only [dbl]; ring) (total_five fun i => p (σ i))
  rw [htot, hm2] at this
  have h1 : 5 * (1 + g ^ 2) * s * total p ≤ 1 * total p := by linarith
  exact le_of_mul_le_mul_right h1 h.1

/-- `4/25 sin²(π/5)` in terms of the golden ratio. -/
theorem five_value : 5 * (1 + g ^ 2) * (4 / 25 * Real.sin (Real.pi / 5) ^ 2) = 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.sin_sq, Real.cos_pi_div_five, g_sq]
  unfold g
  linear_combination (-(7 + √5) / 40) * h

/-- An affinely regular pentagon. -/
noncomputable def pent : Fin 5 → ℝ × ℝ := ![(0, 0), (1, 0), (g, 1), (1, g), (0, 1)]

theorem pent_total : total pent = 5 * (1 + g ^ 2) := by
  have h := g_sq
  rw [total_five]
  simp only [pent, dbl, Matrix.cons_val]
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * h
  have h4 : g ^ 4 = 3 * g + 2 := by linear_combination (g ^ 2 + g + 2) * h
  ring_nf
  linarith

theorem pent_feasible : Feasible pent (4 / 25 * Real.sin (Real.pi / 5) ^ 2) := by
  have hT : 0 < total pent := by rw [pent_total]; positivity
  refine ⟨hT, fun t ht => ?_⟩
  rw [pent_total, mul_comm, five_value]
  have h := g_sq
  have hg := g_gt
  have h1 : 1 ≤ g ^ 2 := by nlinarith
  rw [triples_five] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pent, dbl, Matrix.cons_val] <;> nlinarith

theorem C_five_proof : C 5 = 4 / 25 * Real.sin (Real.pi / 5) ^ 2 := by
  have hc : 0 < 5 * (1 + g ^ 2) := by positivity
  refine C_eq_of ⟨pent, pent_feasible⟩ fun p s hp => ?_
  refine le_of_mul_le_mul_left ?_ hc
  rw [five_value]
  rcases le_or_gt s 0 with hs | hs
  · nlinarith
  · exact five_bound p s hs hp

/-! ### Y3: six points, the meaning of a certificate -/

/-- Value of an integer linear form. -/
noncomputable def lin (v : ℕ → ℤ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range 11, (v i : ℝ) * x i

/-- Value of an integer matrix as a quadratic form. -/
noncomputable def quad (M : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (M i j : ℝ) * (x i * x j)

/-- Value of a list of weighted products. -/
noncomputable def val (T : List Term) (x : ℕ → ℝ) : ℝ := (T.map fun t => (t.1 : ℝ) * (lin t.2.1 x * lin t.2.2 x)).sum

theorem val_append (S T : List Term) (x : ℕ → ℝ) : val (S ++ T) x = val S x + val T x := by
  simp only [val, List.map_append, List.sum_append]

theorem quad_add (M M' : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : quad (fun i j => M i j + M' i j) x = quad M x + quad M' x := by
  simp only [quad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem quad_mul (N : ℤ) (M : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : quad (fun i j => N * M i j) x = N * quad M x := by
  simp only [quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem quad_prod (c : ℤ) (u v : ℕ → ℤ) (x : ℕ → ℝ) :
    quad (fun i j => c * (u i * v j + u j * v i)) x = 2 * (c * (lin u x * lin v x)) := by
  have h1 : lin u x * lin v x = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (u i * x i) * (v j * x j) := by
    rw [lin, lin, Finset.sum_mul_sum]
  have h2 : lin u x * lin v x = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (u j * x j) * (v i * x i) := by
    rw [h1, Finset.sum_comm]
  calc quad (fun i j => c * (u i * v j + u j * v i)) x
      = c * (∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (u i * x i) * (v j * x j))
        + c * ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (u j * x j) * (v i * x i) := by
        simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
    _ = 2 * (c * (lin u x * lin v x)) := by rw [← h1, ← h2]; ring

theorem quad_coef (T : List Term) (x : ℕ → ℝ) : quad (coef T) x = 2 * val T x := by
  induction T with
  | nil => simp [quad, coef, val]
  | cons t T ih =>
    have h : coef (t :: T) = fun i j => t.1 * (t.2.1 i * t.2.2 j + t.2.1 j * t.2.2 i) + coef T i j := by
      funext i j
      simp only [coef, List.map_cons, List.sum_cons]
    rw [h, quad_add, ih, quad_prod]
    simp only [val, List.map_cons, List.sum_cons]
    ring

theorem sum_nonpos_of_mem (L : List ℝ) (h : ∀ y ∈ L, y ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A symmetric diagonally dominant matrix has a nonnegative quadratic form. -/
theorem quad_nonneg_of_dominant (R : ℕ → ℕ → ℤ) (hsym : ∀ i j, R i j = R j i)
    (h : ∀ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (if j = i then 0 else ((R i j).natAbs : ℤ)) ≤ R i i) (x : ℕ → ℝ) :
    0 ≤ quad R x := by
  let a : ℕ → ℕ → ℝ := fun i j => if j = i then 0 else |(R i j : ℝ)|
  have hs : ∀ i j, a i j = a j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [a, if_neg hij, if_neg (Ne.symm hij), hsym i j]
  have hd : ∀ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, a i j ≤ R i i := by
    intro i hi
    have h1 : ((∑ j ∈ Finset.range 11, (if j = i then 0 else ((R i j).natAbs : ℤ)) : ℤ) : ℝ) ≤ (R i i : ℝ) := by
      exact_mod_cast h i hi
    refine le_trans (le_of_eq ?_) h1
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [a, hij]
    · simp [a, hij]
  have hpt : ∀ i j, (if j = i then (R i i : ℝ) * x i ^ 2 else 0) - a i j * x i ^ 2 / 2 - a j i * x j ^ 2 / 2
      ≤ (R i j : ℝ) * (x i * x j) := by
    intro i j
    rw [← hs i j]
    by_cases hij : j = i
    · subst hij; simp only [a, if_true]; linarith [sq (x j)]
    · simp only [a, if_neg hij]
      rcases abs_cases (R i j : ℝ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
        nlinarith [mul_nonneg (abs_nonneg (R i j : ℝ)) (sq_nonneg (x i + x j)),
          mul_nonneg (abs_nonneg (R i j : ℝ)) (sq_nonneg (x i - x j))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range 11) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.range 11) => hpt i j
  refine le_trans ?_ hsum
  have e1 : ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, a j i * x j ^ 2 / 2
      = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, a i j * x i ^ 2 / 2 := Finset.sum_comm
  have e2 : ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (if j = i then (R i i : ℝ) * x i ^ 2 else 0)
      = ∑ i ∈ Finset.range 11, (R i i : ℝ) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq' (Finset.range 11) i, if_pos hi]
  simp only [Finset.sum_sub_distrib]
  rw [e1, e2, sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  have h2 := mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg (x i))
  rw [Finset.sum_mul] at h2
  have h3 : ∑ j ∈ Finset.range 11, a i j * x i ^ 2 / 2 + ∑ j ∈ Finset.range 11, a i j * x i ^ 2 / 2
      = ∑ j ∈ Finset.range 11, a i j * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem lin_unit (a : ℕ) (ha : a < 11) (x : ℕ → ℝ) : lin (unitV a) x = x a := by
  simp only [lin, unitV]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.2 ha) h

/-- The Plücker part of a certificate has value zero. -/
theorem val_plu (x : ℕ → ℝ) (P : List (List (ℤ × ℕ × ℕ)))
    (hP : ∀ G ∈ P, (G.map fun t => (t.1 : ℝ) * (lin (unitV t.2.1) x * lin (unitV t.2.2) x)).sum = 0) (e : List ℤ) :
    val (List.zipWith (fun e G => G.map fun t : ℤ × ℕ × ℕ => ((-(e * t.1), unitV t.2.1, unitV t.2.2) : Term)) e P).flatten x
      = 0 := by
  induction P generalizing e with
  | nil => cases e <;> simp [val]
  | cons G P ih =>
    cases e with
    | nil => simp [val]
    | cons a e =>
      rw [List.zipWith_cons_cons, List.flatten_cons, val_append, ih (fun G' hG' => hP G' (List.mem_cons_of_mem _ hG'))]
      have h1 : val (G.map fun t : ℤ × ℕ × ℕ => ((-(a * t.1), unitV t.2.1, unitV t.2.2) : Term)) x
          = -a * (G.map fun t => (t.1 : ℝ) * (lin (unitV t.2.1) x * lin (unitV t.2.2) x)).sum := by
        rw [val, List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp]
        push_cast; ring
      rw [h1, hP G List.mem_cons_self]
      ring

/-- An accepted certificate gives the energy bound `73 m ^ 2` for every point `x` with nonnegative slacks on which the
Plücker relations hold (`m` is coordinate `10`). -/
theorem cert_sound (w : ℕ) (c : Cert) (hc : certOK w c = true) (x : ℕ → ℝ) (hs : ∀ k, 0 ≤ lin (slackV w k) x)
    (hP : ∀ G ∈ plu0, (G.map fun t => (t.1 : ℝ) * (lin (unitV t.2.1) x * lin (unitV t.2.2) x)).sum = 0) :
    73 * x 10 ^ 2 ≤ ∑ k ∈ Finset.range 20, lin (rowA k) x ^ 2 := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hN, hb⟩, hR⟩ := hc
  have hsymC : ∀ (T : List Term) i j, coef T i j = coef T j i := by
    intro T i j
    simp only [coef]
    congr 1
    exact List.map_congr_left fun t _ => by ring
  have hen : ∀ i ∈ Finset.range 11, ∀ j ∈ Finset.range 11, enM i j = coef enTerms i j := fun i hi j hj =>
    enM_eq i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
  let R : ℕ → ℕ → ℤ := fun i j => c.N * coef enTerms i j + coef (certTerms w c) i j
  have hq : 0 ≤ quad R x := by
    refine quad_nonneg_of_dominant R (fun i j => by simp only [R, hsymC _ i j]) (fun i hi => ?_) x
    have h1 := hR i (Finset.mem_range.1 hi)
    have hrem : ∀ j ∈ Finset.range 11, rem w c i j = R i j := fun j hj => by simp only [rem, R, hen i hi j hj]
    rw [hrem i hi] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl fun j hj => by rw [hrem j hj]
  have h2 : quad R x = c.N * (2 * val enTerms x) + 2 * val (certTerms w c) x := by
    simp only [R]
    rw [quad_add, quad_mul, quad_coef, quad_coef]
  have h3 : val enTerms x = -73 * x 10 ^ 2 + ∑ k ∈ Finset.range 20, lin (rowA k) x ^ 2 := by
    simp only [val, enTerms, List.map_cons, List.sum_cons, List.map_map]
    rw [lin_unit 10 (by norm_num), ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simp only [Function.comp, Int.cast_one, one_mul, sq]
    push_cast; ring
  have h4 : val (pairTerms w c) x ≤ 0 := by
    refine sum_nonpos_of_mem _ fun y hy => ?_
    simp only [pairTerms, List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have h5 : (0 : ℝ) ≤ t.2.2 := by exact_mod_cast hb t ht
    push_cast
    nlinarith [mul_nonneg h5 (mul_nonneg (hs t.1) (hs t.2.1))]
  have h5 : val (pluTerms c) x = 0 := val_plu x plu0 hP c.e
  have h6 : val (sqTerms c) x ≤ 0 := by
    refine sum_nonpos_of_mem _ fun y hy => ?_
    simp only [sqTerms, List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨t, _, rfl⟩ := hy
    push_cast
    nlinarith [mul_self_nonneg (lin (fun i => t.getD i 0) x)]
  rw [h2, h3, certTerms, val_append, val_append, h5] at hq
  have hN' : (0 : ℝ) < c.N := by exact_mod_cast hN
  have h7 : 0 ≤ (c.N : ℝ) * (-73 * x 10 ^ 2 + ∑ k ∈ Finset.range 20, lin (rowA k) x ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h7 hN']

/-- Every certificate in the list is accepted (each one is evaluated by the kernel in `CertsCheck1` to `CertsCheck4`). -/
theorem certs_ok : ∀ t ∈ certs, certOK t.1 t.2 = true := by
  simp only [certs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨cert1_ok, cert3_ok, cert7_ok, cert11_ok, cert15_ok, cert31_ok, cert63_ok, cert64_ok, cert72_ok, cert74_ok,
    cert75_ok, cert79_ok, cert95_ok, cert127_ok, cert192_ok, cert200_ok, cert202_ok, cert216_ok, cert218_ok,
    cert222_ok, cert223_ok, cert254_ok, cert255_ok, cert448_ok, cert456_ok, cert472_ok, cert504_ok, cert508_ok,
    cert510_ok, cert511_ok, cert512_ok, cert513_ok, cert515_ok, cert519_ok, cert551_ok, cert567_ok, cert575_ok,
    cert768_ok, cert769_ok, cert800_ok, cert801_ok, cert805_ok, cert807_ok, cert821_ok, cert823_ok, cert831_ok,
    cert896_ok, cert928_ok, cert944_ok, cert948_ok, cert949_ok, cert951_ok, cert959_ok, cert960_ok, cert992_ok,
    cert1008_ok, cert1012_ok, cert1016_ok, cert1020_ok, cert1022_ok, cert1023_ok⟩

/-! ### Y3: the nonconvex sign words -/

/-- The doubled area of triple `k`. -/
noncomputable def area (p : Fin 6 → ℝ × ℝ) (k : ℕ) : ℝ := dbl (p (tri6 k).1) (p (tri6 k).2.1) (p (tri6 k).2.2)

theorem triples_six : triples 6 = (Finset.range 20).image tri6 := by decide +kernel

theorem total_six (p : Fin 6 → ℝ × ℝ) : total p = ∑ k ∈ Finset.range 20, area p k ^ 2 := by
  have hinj : ∀ a ∈ Finset.range 20, ∀ b ∈ Finset.range 20, tri6 a = tri6 b → a = b := by decide +kernel
  rw [total, triples_six, Finset.sum_image hinj]
  rfl

theorem tri6_lt : ∀ k < 20, (tri6 k).1 < (tri6 k).2.1 ∧ (tri6 k).2.1 < (tri6 k).2.2 := by decide +kernel
theorem tri6_zero : ∀ k < 10, (tri6 k).1 = 0 := by decide +kernel
theorem tri6_onto : ∀ i j k : Fin 6, 0 < i → i < j → j < k → ∃ a < 10, tri6 (10 + a) = (i, j, k) := by decide +kernel

/-- The three-term Plücker relations hold for plane points. -/
theorem plu_real (p : Fin 6 → ℝ × ℝ) : ∀ G ∈ plu, (G.1.1 : ℝ) * (area p G.1.2.1 * area p G.1.2.2)
    + (G.2.1.1 : ℝ) * (area p G.2.1.2.1 * area p G.2.1.2.2) + (G.2.2.1 : ℝ) * (area p G.2.2.2.1 * area p G.2.2.2.2) = 0 := by
  simp only [plu, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [area, tri6, dbl, List.getD_cons_zero, List.getD_cons_succ] <;> push_cast <;> ring

theorem plu_unit : ∀ G ∈ plu, G.1.1 ≠ 0 := by decide +kernel

/-- Coordinates for the certificates: the ten areas through point `0`, then `m`. -/
noncomputable def pt (p : Fin 6 → ℝ × ℝ) (m : ℝ) (i : ℕ) : ℝ := if i < 10 then area p i else m

/-- Every area is the integer form `rowA k` in the ten areas through point `0`. -/
theorem lin_row (p : Fin 6 → ℝ × ℝ) (m : ℝ) (k : ℕ) (hk : k < 20) : lin (rowA k) (pt p m) = area p k := by
  interval_cases k <;>
    simp [lin, pt, rowA, area, tri6, Finset.sum_range_succ] <;> simp only [dbl] <;> ring

theorem rowA_big (k i : ℕ) (hk : 20 ≤ k) : rowA k i = 0 := by
  rw [rowA, List.getD_eq_getElem?_getD (i := k), List.getElem?_eq_none (by simpa using hk)]
  rfl

theorem plu0_real (p : Fin 6 → ℝ × ℝ) (m : ℝ) : ∀ G ∈ plu0,
    (G.map fun t => (t.1 : ℝ) * (lin (unitV t.2.1) (pt p m) * lin (unitV t.2.2) (pt p m))).sum = 0 := by
  simp only [plu0, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := norm_num) only [lin_unit] <;> simp [pt, area, tri6] <;> simp only [dbl] <;> ring

theorem lin_split (v : ℕ → ℤ) (x : ℕ → ℝ) : lin v x = ∑ i ∈ Finset.range 10, (v i : ℝ) * x i + v 10 * x 10 := by
  rw [lin, Finset.sum_range_succ]

/-- The sign word of a configuration. -/
noncomputable def word (p : Fin 6 → ℝ × ℝ) : ℕ := Nat.ofBits fun k : Fin 10 => decide (area p (10 + k) < 0)

theorem sgn_word (p : Fin 6 → ℝ × ℝ) (h0 : ∀ k < 10, 0 < area p k) (k : ℕ) (hk : k < 20) :
    (sgn (word p) k : ℝ) * area p k = |area p k| := by
  by_cases h : k < 10
  · simp only [sgn, if_pos h, Int.cast_one, one_mul, abs_of_pos (h0 k h)]
  · have hb : (word p).testBit (k - 10) = decide (area p k < 0) := by
      rw [word, Nat.testBit_ofBits_lt _ _ (by omega)]
      simp only [show 10 + (k - 10) = k by omega]
    simp only [sgn, if_neg h, hb]
    by_cases hn : area p k < 0
    · simp [hn, abs_of_neg hn]
    · simp [hn, abs_of_nonneg (not_lt.1 hn)]

theorem sgn_sq (w k : ℕ) : sgn w k * sgn w k = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- A sorted six-point set that is not in convex position (in this order) has total at least `73` times the least
squared doubled area. -/
theorem six_nonconvex (p : Fin 6 → ℝ × ℝ) (m : ℝ) (hm : 0 < m) (h0 : ∀ k < 10, 0 < area p k)
    (hle : ∀ k < 20, m ≤ |area p k|) (hw : word p ≠ 0) : 73 * m ^ 2 ≤ total p := by
  have hsg := sgn_word p h0
  set w := word p with hwdef
  have hlt : w < 1024 := Nat.ofBits_lt_two_pow _
  -- no relation is violated
  have hbad : badWord w = false := by
    rw [badWord, List.any_eq_false]
    intro G hG hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hr := plu_real p G hG
    have hidx : ∀ G ∈ plu, G.1.2.1 < 20 ∧ G.1.2.2 < 20 ∧ G.2.1.2.1 < 20 ∧ G.2.1.2.2 < 20 ∧ G.2.2.2.1 < 20
        ∧ G.2.2.2.2 < 20 := by decide +kernel
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hidx G hG
    have hT : ∀ (t : ℤ × ℕ × ℕ), t.2.1 < 20 → t.2.2 < 20 →
        (t.1 : ℝ) * (area p t.2.1 * area p t.2.2) = sgnT w t * (|area p t.2.1| * |area p t.2.2|) := by
      intro t h1 h2
      rw [← hsg _ h1, ← hsg _ h2, sgnT]
      have e1 : (sgn w t.2.1 : ℝ) * sgn w t.2.1 = 1 := by exact_mod_cast sgn_sq w t.2.1
      have e2 : (sgn w t.2.2 : ℝ) * sgn w t.2.2 = 1 := by exact_mod_cast sgn_sq w t.2.2
      push_cast
      linear_combination (-(t.1 : ℝ) * area p t.2.1 * area p t.2.2) * e1
        - (t.1 : ℝ) * area p t.2.1 * area p t.2.2 * (sgn w t.2.1 * sgn w t.2.1) * e2
    rw [hT _ i1 i2, hT _ i3 i4, hT _ i5 i6, ← hc.1, ← hc.2] at hr
    have pos : ∀ k < 20, 0 < |area p k| := fun k hk => hm.trans_le (hle k hk)
    have h1 := mul_pos (pos _ i1) (pos _ i2)
    have h2 := mul_pos (pos _ i3) (pos _ i4)
    have h3 := mul_pos (pos _ i5) (pos _ i6)
    have h4 : (sgnT w G.1 : ℝ) = 0 := by
      have h5 : (sgnT w G.1 : ℝ) * (|area p G.1.2.1| * |area p G.1.2.2| + |area p G.2.1.2.1| * |area p G.2.1.2.2|
          + |area p G.2.2.2.1| * |area p G.2.2.2.2|) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact h6
      · linarith
    have h7 : sgnT w G.1 = 0 := by exact_mod_cast h4
    have e1 := sgn_sq w G.1.2.1
    have e2 := sgn_sq w G.1.2.2
    rw [sgnT, mul_eq_zero, mul_eq_zero] at h7
    rcases h7 with h7 | h7 | h7
    · exact plu_unit G hG h7
    · rw [h7] at e1; norm_num at e1
    · rw [h7] at e2; norm_num at e2
  -- so the word has a certificate
  obtain ⟨c, hc⟩ : ∃ c, (w, c) ∈ certs := by
    have h1 := List.all_eq_true.1 words_cover w (List.mem_range.2 hlt)
    simp only [hbad, Bool.false_or, Bool.or_eq_true, beq_iff_eq, hw, false_or, List.contains_iff_mem, List.mem_map] at h1
    obtain ⟨⟨w', c⟩, h2, h3⟩ := h1
    exact ⟨c, h3 ▸ h2⟩
  by_contra hlow
  rw [not_le, total_six] at hlow
  -- each area is below `15 m / 2` when the total is below `73 m ^ 2`
  have hup : ∀ k < 20, 2 * |area p k| ≤ 15 * m := by
    intro k hk
    have h1 := Finset.add_sum_erase (Finset.range 20) (fun k => area p k ^ 2) (Finset.mem_range.2 hk)
    have h2 : 19 * m ^ 2 ≤ ∑ j ∈ (Finset.range 20).erase k, area p j ^ 2 := by
      have h3 := Finset.card_nsmul_le_sum ((Finset.range 20).erase k) (fun j => area p j ^ 2) (m ^ 2) fun j hj => by
        have := sq_le hm (hle j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj)))
        rwa [sq_abs] at this
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hk), Finset.card_range, nsmul_eq_mul] at h3
      norm_num at h3
      exact h3
    have h4 : (2 * |area p k|) ^ 2 ≤ (15 * m) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg m]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h4
  have hx10 : pt p m 10 = m := by simp [pt]
  have hslack : ∀ k, 0 ≤ lin (slackV w k) (pt p m) := by
    intro k
    by_cases h1 : k < 20
    · have e : lin (slackV w k) (pt p m) = sgn w k * area p k - m := by
        have h2 := lin_row p m k h1
        rw [lin_split] at h2 ⊢
        have h3 : rowA k 10 = 0 := by interval_cases k <;> rfl
        rw [h3, Int.cast_zero, zero_mul, add_zero] at h2
        rw [← h2, Finset.mul_sum, hx10]
        simp only [slackV, if_pos h1, show ¬ (10 < 10) by norm_num, if_false]
        push_cast
        rw [neg_one_mul, ← sub_eq_add_neg]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_pos (Finset.mem_range.1 hi)]
        ring
      rw [e, hsg k h1]
      exact sub_nonneg.2 (hle k h1)
    · by_cases h2 : k = 20
      · have e : slackV w k = unitV 10 := by funext i; simp only [slackV, if_neg h1, if_pos h2]
        rw [e, lin_unit 10 (by norm_num), hx10]
        exact hm.le
      · have e : lin (slackV w k) (pt p m)
            = 15 * m - 2 * (sgn w (k - 21) * ∑ i ∈ Finset.range 10, (rowA (k - 21) i : ℝ) * pt p m i) := by
          rw [lin_split, Finset.mul_sum, Finset.mul_sum, hx10]
          simp only [slackV, if_neg h1, if_neg h2, show ¬ (10 < 10) by norm_num, if_false]
          push_cast
          rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_pos (Finset.mem_range.1 hi)]
          ring
        rw [e]
        by_cases h3 : k - 21 < 20
        · have h4 := lin_row p m (k - 21) h3
          have h5 : rowA (k - 21) 10 = 0 := by
            generalize k - 21 = r at h3
            interval_cases r <;> rfl
          rw [lin_split, h5, Int.cast_zero, zero_mul, add_zero] at h4
          rw [h4, hsg _ h3]
          linarith [hup _ h3]
        · simp only [rowA_big _ _ (not_lt.1 h3), Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
          positivity
  have h1 := cert_sound w c (certs_ok _ hc) (pt p m) hslack (plu0_real p m)
  rw [hx10, Finset.sum_congr rfl fun k hk => by rw [lin_row p m k (Finset.mem_range.1 hk)]] at h1
  linarith

/-! ### Y3: the convex word

Two inequalities: `total ≥ 2 h ^ 2` for the doubled (signed) hull area `h` of any closed six-point polygon, and
`h ≥ 6 m` for a convex hexagon whose ears have doubled area at least `m`. The second is the case `n = 6` of the
smallest-ear inequality of Gronchi and Longinetti, proved here by a short direct argument (`ears`). -/

/-- Cauchy–Schwarz on six coordinates. -/
theorem cs6 (u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5 : ℝ) :
    (u0 * w0 + u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5]
  simpa only [Fin.sum_univ_six, Matrix.cons_val] using this

/-- The cyclic difference has square norm at most `3` on six coordinates. -/
theorem cyc_norm (z0 z1 z2 z3 z4 z5 : ℝ) :
    (z1 - z5) ^ 2 + (z2 - z0) ^ 2 + (z3 - z1) ^ 2 + (z4 - z2) ^ 2 + (z5 - z3) ^ 2 + (z0 - z4) ^ 2 ≤
      3 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 + z5 ^ 2) := by
  linarith only [sq_nonneg (z0 + z2 + z4), sq_nonneg (z1 + z3 + z5)]

/-- The signed area of a closed six-point polygon against the scatter. -/
theorem cyc6 (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 : ℝ) :
    (u0 * (v1 - v5) + u1 * (v2 - v0) + u2 * (v3 - v1) + u3 * (v4 - v2) + u4 * (v5 - v3) + u5 * (v0 - v4)) ^ 2 ≤
      3 * ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2)
        - (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5) ^ 2) := by
  obtain ⟨U, hU⟩ : ∃ U, u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2 = V := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 = c := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, u0 * (v1 - v5) + u1 * (v2 - v0) + u2 * (v3 - v1) + u3 * (v4 - v2) + u4 * (v5 - v3)
    + u5 * (v0 - v4) = H := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [← hU]; positivity
  have h1 := cs6 u0 u1 u2 u3 u4 u5 ((U * v1 - c * u1) - (U * v5 - c * u5)) ((U * v2 - c * u2) - (U * v0 - c * u0))
    ((U * v3 - c * u3) - (U * v1 - c * u1)) ((U * v4 - c * u4) - (U * v2 - c * u2))
    ((U * v5 - c * u5) - (U * v3 - c * u3)) ((U * v0 - c * u0) - (U * v4 - c * u4))
  have h3 := cyc_norm (U * v0 - c * u0) (U * v1 - c * u1) (U * v2 - c * u2) (U * v3 - c * u3) (U * v4 - c * u4)
    (U * v5 - c * u5)
  have h5 : (U * v0 - c * u0) ^ 2 + (U * v1 - c * u1) ^ 2 + (U * v2 - c * u2) ^ 2 + (U * v3 - c * u3) ^ 2
      + (U * v4 - c * u4) ^ 2 + (U * v5 - c * u5) ^ 2
      = U ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2)
        - 2 * U * c * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5)
        + c ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) := by ring
  have h6 : u0 * ((U * v1 - c * u1) - (U * v5 - c * u5)) + u1 * ((U * v2 - c * u2) - (U * v0 - c * u0))
      + u2 * ((U * v3 - c * u3) - (U * v1 - c * u1)) + u3 * ((U * v4 - c * u4) - (U * v2 - c * u2))
      + u4 * ((U * v5 - c * u5) - (U * v3 - c * u3)) + u5 * ((U * v0 - c * u0) - (U * v4 - c * u4))
      = U * (u0 * (v1 - v5) + u1 * (v2 - v0) + u2 * (v3 - v1) + u3 * (v4 - v2) + u4 * (v5 - v3) + u5 * (v0 - v4)) := by
    ring
  have hz := cs6 u0 u1 u2 u3 u4 u5
  rw [hU, hV, hc] at h5
  rw [h6, hH, hU] at h1
  rw [h5] at h3
  simp only [hU] at hz
  rcases hU0.eq_or_lt with h8 | h8
  · -- all `u` vanish
    have h9 := hz (v1 - v5) (v2 - v0) (v3 - v1) (v4 - v2) (v5 - v3) (v0 - v4)
    have h10 := hz v0 v1 v2 v3 v4 v5
    rw [hH, ← h8, zero_mul] at h9
    rw [hc, ← h8, zero_mul] at h10
    rw [hU, hV, hc, hH, ← h8]
    linarith only [h9, h10]
  · rw [hU, hV, hc, hH]
    have h7 := h1.trans (mul_le_mul_of_nonneg_left h3 hU0)
    have h9 : U ^ 2 * H ^ 2 ≤ U ^ 2 * (3 * (U * V - c ^ 2)) := by linarith only [h7]
    exact le_of_mul_le_mul_left h9 (by positivity)

/-- `total ≥ 2 h ^ 2`, where `h` is the doubled signed area of the closed polygon `0 1 2 3 4 5`. -/
theorem total_ge_hull (p : Fin 6 → ℝ × ℝ) : 2 * (dbl (p 0) (p 1) (p 2) + dbl (p 0) (p 2) (p 3) + dbl (p 0) (p 3) (p 4)
    + dbl (p 0) (p 4) (p 5)) ^ 2 ≤ total p := by
  rw [total_eq_scatter_proof]
  simp only [Fin.sum_univ_six]
  generalize p 0 = a0; generalize p 1 = a1; generalize p 2 = a2
  generalize p 3 = a3; generalize p 4 = a4; generalize p 5 = a5
  obtain ⟨x0, y0⟩ := a0; obtain ⟨x1, y1⟩ := a1; obtain ⟨x2, y2⟩ := a2
  obtain ⟨x3, y3⟩ := a3; obtain ⟨x4, y4⟩ := a4; obtain ⟨x5, y5⟩ := a5
  simp only [dbl]
  obtain ⟨X, hX⟩ : ∃ X, X = x0 + x1 + x2 + x3 + x4 + x5 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y0 + y1 + y2 + y3 + y4 + y5 := ⟨_, rfl⟩
  have h := cyc6 (6 * x0 - X) (6 * x1 - X) (6 * x2 - X) (6 * x3 - X) (6 * x4 - X) (6 * x5 - X)
    (6 * y0 - Y) (6 * y1 - Y) (6 * y2 - Y) (6 * y3 - Y) (6 * y4 - Y) (6 * y5 - Y)
  have eU : (6 * x0 - X) ^ 2 + (6 * x1 - X) ^ 2 + (6 * x2 - X) ^ 2 + (6 * x3 - X) ^ 2 + (6 * x4 - X) ^ 2 + (6 * x5 - X) ^ 2
      = 6 * (6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) - X ^ 2) := by rw [hX]; ring
  have eV : (6 * y0 - Y) ^ 2 + (6 * y1 - Y) ^ 2 + (6 * y2 - Y) ^ 2 + (6 * y3 - Y) ^ 2 + (6 * y4 - Y) ^ 2 + (6 * y5 - Y) ^ 2
      = 6 * (6 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y5 ^ 2) - Y ^ 2) := by rw [hY]; ring
  have eC : (6 * x0 - X) * (6 * y0 - Y) + (6 * x1 - X) * (6 * y1 - Y) + (6 * x2 - X) * (6 * y2 - Y)
      + (6 * x3 - X) * (6 * y3 - Y) + (6 * x4 - X) * (6 * y4 - Y) + (6 * x5 - X) * (6 * y5 - Y)
      = 6 * (6 * (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + x5 * y5) - X * Y) := by rw [hX, hY]; ring
  have eH : (6 * x0 - X) * ((6 * y1 - Y) - (6 * y5 - Y)) + (6 * x1 - X) * ((6 * y2 - Y) - (6 * y0 - Y))
      + (6 * x2 - X) * ((6 * y3 - Y) - (6 * y1 - Y)) + (6 * x3 - X) * ((6 * y4 - Y) - (6 * y2 - Y))
      + (6 * x4 - X) * ((6 * y5 - Y) - (6 * y3 - Y)) + (6 * x5 - X) * ((6 * y0 - Y) - (6 * y4 - Y))
      = 36 * ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) + ((x2 - x0) * (y3 - y0) - (x3 - x0) * (y2 - y0))
        + ((x3 - x0) * (y4 - y0) - (x4 - x0) * (y3 - y0)) + ((x4 - x0) * (y5 - y0) - (x5 - x0) * (y4 - y0))) := by ring
  rw [eU, eV, eC, eH] at h
  rw [← hX, ← hY]
  push_cast
  linarith

/-- The product step: a convex hexagon in barycentric coordinates of the triangle `0 2 4` of doubled area `T`. -/
theorem ears {m T a b c a1 a2 b1 b2 c1 c2 : ℝ} (hm : 0 < m) (hT : 0 < T) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c)
    (_ : 0 < a1) (_ : 0 < a2) (pb1 : 0 < b1) (pb2 : 0 < b2) (pc1 : 0 < c1) (pc2 : 0 < c2)
    (sa : a1 + a2 = T + a) (sb : b1 + b2 = T + b) (sc : c1 + c2 = T + c)
    (r1 : m * T + a * b ≤ a1 * b2) (r2 : m * T + b * c ≤ b1 * c1) (r3 : m * T + c * a ≤ c2 * a2) : 3 * m ≤ T := by
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ {x y : ℝ}, m ≤ x → m ≤ y → (T + x) / 2 * ((T + y) / 2) < m * T + x * y := by
    intro x y hx hy
    nlinarith [mul_pos (show 0 < x - T / 3 by linarith) (show 0 < y - T / 3 by linarith),
      mul_pos hT (show 0 < m - T / 3 by linarith)]
  have amgm : ∀ {x y z : ℝ}, x + y = T + z → x * y ≤ ((T + z) / 2) ^ 2 := by
    intro x y z h
    rw [← h]; nlinarith [sq_nonneg (x - y)]
  have pA : 0 < (T + a) / 2 := by linarith
  have pB : 0 < (T + b) / 2 := by linarith
  have pC : 0 < (T + c) / 2 := by linarith
  have h1 := (key ha hb).trans_le r1
  have h2 := (key hb hc).trans_le r2
  have h3 := (key hc ha).trans_le r3
  have h4 := mul_lt_mul'' (mul_lt_mul'' h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have h5 := mul_le_mul (mul_le_mul (amgm sa) (amgm sb) (by positivity) (by positivity)) (amgm sc) (by positivity)
    (by positivity)
  linarith

/-- Equality in `ears` with all three ears at `m`: every other coordinate is `2 m`. -/
theorem ears_eq {m a1 a2 b1 b2 c1 c2 : ℝ} (hm : 0 < m)
    (pa1 : 0 < a1) (pa2 : 0 < a2) (pb1 : 0 < b1) (pb2 : 0 < b2) (pc1 : 0 < c1) (pc2 : 0 < c2)
    (sa : a1 + a2 = 4 * m) (sb : b1 + b2 = 4 * m) (sc : c1 + c2 = 4 * m)
    (r1 : 4 * m ^ 2 ≤ a1 * b2) (r2 : 4 * m ^ 2 ≤ b1 * c1) (r3 : 4 * m ^ 2 ≤ c2 * a2) :
    a1 = 2 * m ∧ b1 = 2 * m ∧ c1 = 2 * m := by
  have amgm : ∀ {x y : ℝ}, x + y = 4 * m → x * y ≤ 4 * m ^ 2 := by
    intro x y h
    have : m = (x + y) / 4 := by linarith
    rw [this]; nlinarith [sq_nonneg (x - y)]
  have pm : 0 < 4 * m ^ 2 := by positivity
  have h1 := mul_le_mul (mul_le_mul r1 r2 pm.le (by positivity)) r3 pm.le (by positivity)
  have fin : ∀ {x y : ℝ}, x + y = 4 * m → 4 * m ^ 2 ≤ x * y → x = 2 * m := by
    intro x y h h2
    have h3 : y = 4 * m - x := by linarith
    rw [h3] at h2
    have h4 : (x - 2 * m) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h4]
  have A := amgm sa
  have B := amgm sb
  have D := amgm sc
  have pA := mul_pos pa1 pa2
  have pB := mul_pos pb1 pb2
  have pD := mul_pos pc1 pc2
  -- each product is at least `4 m ^ 2`, since the triple product is and the other two are at most that
  have one : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → y ≤ 4 * m ^ 2 → z ≤ 4 * m ^ 2 →
      4 * m ^ 2 * (4 * m ^ 2) * (4 * m ^ 2) ≤ x * (y * z) → 4 * m ^ 2 ≤ x := by
    intro x y z hx hy hz h2 h3 h4
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 hz.le pm.le) hx.le
    have h6 : (4 * m ^ 2) * (4 * m ^ 2 * (4 * m ^ 2)) ≤ x * (4 * m ^ 2 * (4 * m ^ 2)) := by linarith
    exact le_of_mul_le_mul_right h6 (by positivity)
  exact ⟨fin sa (one pA pB pD B D (by linarith)), fin sb (one pB pA pD A D (by linarith)),
    fin sc (one pD pA pB A B (by linarith))⟩

/-- Convex position in the order `0 1 2 3 4 5`: the bound `72 m ^ 2`, and the data of the equality case. -/
theorem six_convex (p : Fin 6 → ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (h : ∀ i j k : Fin 6, i < j → j < k → m ≤ dbl (p i) (p j) (p k)) :
    72 * m ^ 2 ≤ total p ∧ (total p = 72 * m ^ 2 →
      dbl (p 0) (p 2) (p 4) = 3 * m ∧ dbl (p 0) (p 1) (p 2) = m ∧ dbl (p 2) (p 3) (p 4) = m ∧ dbl (p 0) (p 4) (p 5) = m ∧
      dbl (p 1) (p 2) (p 4) = 2 * m ∧ dbl (p 0) (p 3) (p 4) = 2 * m ∧ dbl (p 2) (p 4) (p 5) = 2 * m) := by
  have q : ∀ i j k : Fin 6, i < j → j < k → 0 < dbl (p i) (p j) (p k) := fun i j k h1 h2 => hm.trans_le (h i j k h1 h2)
  have T0 := q 0 2 4 (by decide) (by decide)
  have mul_T : ∀ {x : ℝ}, m ≤ x → m * dbl (p 0) (p 2) (p 4) ≤ x * dbl (p 0) (p 2) (p 4) := fun hx =>
    mul_le_mul_of_nonneg_right hx T0.le
  have r1 : m * dbl (p 0) (p 2) (p 4) + dbl (p 0) (p 1) (p 2) * dbl (p 2) (p 3) (p 4)
      ≤ dbl (p 1) (p 2) (p 4) * dbl (p 0) (p 2) (p 3) := by
    have h1 := mul_T (h 1 2 3 (by decide) (by decide))
    have h2 : dbl (p 1) (p 2) (p 3) * dbl (p 0) (p 2) (p 4) = dbl (p 1) (p 2) (p 4) * dbl (p 0) (p 2) (p 3)
        - dbl (p 0) (p 1) (p 2) * dbl (p 2) (p 3) (p 4) := by simp only [dbl]; ring
    linarith
  have r2 : m * dbl (p 0) (p 2) (p 4) + dbl (p 2) (p 3) (p 4) * dbl (p 0) (p 4) (p 5)
      ≤ dbl (p 0) (p 3) (p 4) * dbl (p 2) (p 4) (p 5) := by
    have h1 := mul_T (h 3 4 5 (by decide) (by decide))
    have h2 : dbl (p 3) (p 4) (p 5) * dbl (p 0) (p 2) (p 4) = dbl (p 0) (p 3) (p 4) * dbl (p 2) (p 4) (p 5)
        - dbl (p 2) (p 3) (p 4) * dbl (p 0) (p 4) (p 5) := by simp only [dbl]; ring
    linarith
  have r3 : m * dbl (p 0) (p 2) (p 4) + dbl (p 0) (p 4) (p 5) * dbl (p 0) (p 1) (p 2)
      ≤ dbl (p 0) (p 2) (p 5) * dbl (p 0) (p 1) (p 4) := by
    have h1 := mul_T (h 0 1 5 (by decide) (by decide))
    have h2 : dbl (p 0) (p 1) (p 5) * dbl (p 0) (p 2) (p 4) = dbl (p 0) (p 2) (p 5) * dbl (p 0) (p 1) (p 4)
        - dbl (p 0) (p 4) (p 5) * dbl (p 0) (p 1) (p 2) := by simp only [dbl]; ring
    linarith
  have sa : dbl (p 1) (p 2) (p 4) + dbl (p 0) (p 1) (p 4) = dbl (p 0) (p 2) (p 4) + dbl (p 0) (p 1) (p 2) := by
    simp only [dbl]; ring
  have sb : dbl (p 0) (p 3) (p 4) + dbl (p 0) (p 2) (p 3) = dbl (p 0) (p 2) (p 4) + dbl (p 2) (p 3) (p 4) := by
    simp only [dbl]; ring
  have sc : dbl (p 2) (p 4) (p 5) + dbl (p 0) (p 2) (p 5) = dbl (p 0) (p 2) (p 4) + dbl (p 0) (p 4) (p 5) := by
    simp only [dbl]; ring
  have ha := h 0 1 2 (by decide) (by decide)
  have hb := h 2 3 4 (by decide) (by decide)
  have hc := h 0 4 5 (by decide) (by decide)
  have pa1 := q 1 2 4 (by decide) (by decide)
  have pa2 := q 0 1 4 (by decide) (by decide)
  have pb1 := q 0 3 4 (by decide) (by decide)
  have pb2 := q 0 2 3 (by decide) (by decide)
  have pc1 := q 2 4 5 (by decide) (by decide)
  have pc2 := q 0 2 5 (by decide) (by decide)
  have hT := ears hm T0 ha hb hc pa1 pa2 pb1 pb2 pc1 pc2 sa sb sc r1 r2 r3
  have hD := total_ge_hull p
  have h6 : 6 * m ≤ dbl (p 0) (p 1) (p 2) + dbl (p 0) (p 2) (p 3) + dbl (p 0) (p 3) (p 4) + dbl (p 0) (p 4) (p 5) := by
    linarith
  have hsq := sq_le (by linarith : 0 < 6 * m) h6
  refine ⟨by linarith, fun he => ?_⟩
  have h7 : dbl (p 0) (p 1) (p 2) + dbl (p 0) (p 2) (p 3) + dbl (p 0) (p 3) (p 4) + dbl (p 0) (p 4) (p 5) ≤ 6 * m :=
    (sq_le_sq₀ (by linarith) (by linarith)).1 (by linarith)
  have eT : dbl (p 0) (p 2) (p 4) = 3 * m := by linarith
  have ea : dbl (p 0) (p 1) (p 2) = m := by linarith
  have eb : dbl (p 2) (p 3) (p 4) = m := by linarith
  have ec : dbl (p 0) (p 4) (p 5) = m := by linarith
  rw [eT, ea] at sa
  rw [eT, eb] at sb
  rw [eT, ec] at sc
  rw [eT, ea, eb] at r1
  rw [eT, eb, ec] at r2
  rw [eT, ec, ea] at r3
  obtain ⟨e1, e2, e3⟩ := ears_eq hm pa1 pa2 pb1 pb2 pc1 pc2 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact ⟨eT, ea, eb, ec, e1, e2, e3⟩

/-! ### Y3 and Y4: the results at six points -/

/-- Word `0` is convex position. -/
theorem convex_of_word (p : Fin 6 → ℝ × ℝ) (h0 : ∀ i j, 0 < i → i < j → 0 < dbl (p 0) (p i) (p j)) (hw : word p = 0)
    (i j k : Fin 6) (hij : i < j) (hjk : j < k) : 0 ≤ dbl (p i) (p j) (p k) := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    exact (h0 j k hij hjk).le
  · obtain ⟨a, ha, he⟩ := tri6_onto i j k hi hij hjk
    have hb : (word p).testBit a = decide (area p (10 + a) < 0) := by
      rw [word, Nat.testBit_ofBits_lt _ _ ha]
    rw [hw, Nat.zero_testBit] at hb
    have h1 := of_decide_eq_false hb.symm
    rw [area, he] at h1
    exact not_lt.1 h1

/-- The common part of the upper bound and of uniqueness. -/
theorem six_main (p : Fin 6 → ℝ × ℝ) (s : ℝ) (hs : 0 < s) (h : Feasible p s) :
    ∃ (σ : Equiv.Perm (Fin 6)) (m : ℝ), 0 < m ∧ m ^ 2 = s * total p ∧ total (fun i => p (σ i)) = total p ∧
      (73 * m ^ 2 ≤ total p ∨ ∀ i j k : Fin 6, i < j → j < k → m ≤ dbl (p (σ i)) (p (σ j)) (p (σ k))) := by
  obtain ⟨σ, m, hm, hm2, htot, hpos, hle⟩ := reduce p s hs h
  refine ⟨σ, m, hm, hm2, htot, ?_⟩
  by_cases hw : word (fun i => p (σ i)) = 0
  · right
    intro i j k hij hjk
    have h1 := convex_of_word _ hpos hw i j k hij hjk
    have h2 := hle i j k hij hjk
    rwa [abs_of_nonneg h1] at h2
  · left
    rw [← htot]
    refine six_nonconvex _ m hm (fun k hk => ?_) (fun k hk => hle _ _ _ (tri6_lt k hk).1 (tri6_lt k hk).2) hw
    have h1 := tri6_lt k (by omega)
    rw [area, tri6_zero k hk] at *
    exact hpos _ _ h1.1 h1.2

theorem hex_feasible_proof : Feasible (ofInt hex) (1 / 72) :=
  feasible_of_int hex 72 1 (by decide +kernel) (by norm_num) (by decide +kernel) _ (by norm_num)

theorem six_upper_proof (p : Fin 6 → ℝ × ℝ) (s : ℝ) (h : Feasible p s) : s ≤ 1 / 72 := by
  rcases le_or_gt s 0 with hs | hs
  · linarith
  obtain ⟨σ, m, hm, hm2, htot, hc⟩ := six_main p s hs h
  have h1 : 72 * m ^ 2 ≤ total p := by
    rcases hc with hc | hc
    · nlinarith [sq_nonneg m]
    · rw [← htot]; exact (six_convex _ m hm hc).1
  rw [hm2] at h1
  have h2 : 72 * s * total p ≤ 1 * total p := by linarith
  linarith [le_of_mul_le_mul_right h2 h.1]

theorem C_six_proof : C 6 = 1 / 72 := C_eq_of ⟨_, hex_feasible_proof⟩ six_upper_proof

theorem six_unique_proof (p : Fin 6 → ℝ × ℝ) (h : Feasible p (1 / 72)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (a b c d e f : ℝ), ∀ i,
      p (σ i) = (a * (hex i).1 + b * (hex i).2 + e, c * (hex i).1 + d * (hex i).2 + f) := by
  obtain ⟨σ, m, hm, hm2, htot, hc⟩ := six_main p _ (by norm_num) h
  have hc' : ∀ i j k : Fin 6, i < j → j < k → m ≤ dbl (p (σ i)) (p (σ j)) (p (σ k)) := by
    rcases hc with hc | hc
    · nlinarith [pow_pos hm 2]
    · exact hc
  obtain ⟨eT, ea, eb, ec, e1, e2, e3⟩ := (six_convex _ m hm hc').2 (by rw [htot]; linarith)
  refine ⟨σ, ?_⟩
  generalize hq0 : p (σ 0) = q0 at *
  generalize hq1 : p (σ 1) = q1 at *
  generalize hq2 : p (σ 2) = q2 at *
  generalize hq3 : p (σ 3) = q3 at *
  generalize hq4 : p (σ 4) = q4 at *
  generalize hq5 : p (σ 5) = q5 at *
  have hT : 3 * m ≠ 0 := by positivity
  -- barycentric coordinates in the triangle `0 2 4`
  have bary : ∀ (r : ℝ × ℝ), dbl q0 q2 q4 * r.1 = dbl r q2 q4 * q0.1 + dbl q0 r q4 * q2.1 + dbl q0 q2 r * q4.1 ∧
      dbl q0 q2 q4 * r.2 = dbl r q2 q4 * q0.2 + dbl q0 r q4 * q2.2 + dbl q0 q2 r * q4.2 := fun r => by
    constructor <;> simp only [dbl] <;> ring
  have sum : ∀ (r : ℝ × ℝ), dbl r q2 q4 + dbl q0 r q4 + dbl q0 q2 r = dbl q0 q2 q4 := fun r => by
    simp only [dbl]; ring
  have w1 : dbl q0 q2 q1 = -m := by rw [← ea]; simp only [dbl]; ring
  have w3 : dbl q3 q2 q4 = -m := by rw [← eb]; simp only [dbl]; ring
  have w5 : dbl q0 q5 q4 = -m := by rw [← ec]; simp only [dbl]; ring
  have w5' : dbl q5 q2 q4 = 2 * m := by rw [← e3]; simp only [dbl]; ring
  have s1 := sum q1
  have s3 := sum q3
  have s5 := sum q5
  rw [e1, w1, eT] at s1
  rw [w3, e2, eT] at s3
  rw [w5', w5, eT] at s5
  have v1 : dbl q0 q1 q4 = 2 * m := by linarith
  have v3 : dbl q0 q2 q3 = 2 * m := by linarith
  have v5 : dbl q0 q2 q5 = 2 * m := by linarith
  have b1 := bary q1
  have b3 := bary q3
  have b5 := bary q5
  rw [eT, e1, v1, w1] at b1
  rw [eT, w3, e2, v3] at b3
  rw [eT, w5', w5, v5] at b5
  have can : ∀ {x y : ℝ}, 3 * m * x = m * y → 3 * x = y := fun hxy => by
    refine mul_left_cancel₀ hm.ne' ?_
    linarith
  have c1 := can (x := q1.1) (y := 2 * q0.1 + 2 * q2.1 - q4.1) (by linarith [b1.1])
  have c1' := can (x := q1.2) (y := 2 * q0.2 + 2 * q2.2 - q4.2) (by linarith [b1.2])
  have c3 := can (x := q3.1) (y := -q0.1 + 2 * q2.1 + 2 * q4.1) (by linarith [b3.1])
  have c3' := can (x := q3.2) (y := -q0.2 + 2 * q2.2 + 2 * q4.2) (by linarith [b3.2])
  have c5 := can (x := q5.1) (y := 2 * q0.1 - q2.1 + 2 * q4.1) (by linarith [b5.1])
  have c5' := can (x := q5.2) (y := 2 * q0.2 - q2.2 + 2 * q4.2) (by linarith [b5.2])
  refine ⟨(2 * q0.1 - q2.1 - q4.1) / 3, (2 * q2.1 - q0.1 - q4.1) / 3, (2 * q0.2 - q2.2 - q4.2) / 3,
    (2 * q2.2 - q0.2 - q4.2) / 3, (q0.1 + q2.1 + q4.1) / 3, (q0.2 + q2.2 + q4.2) / 3, fun i => ?_⟩
  fin_cases i
  · change p (σ 0) = _
    rw [hq0]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> ring
  · change p (σ 1) = _
    rw [hq1]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> linarith
  · change p (σ 2) = _
    rw [hq2]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> ring
  · change p (σ 3) = _
    rw [hq3]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> linarith
  · change p (σ 4) = _
    rw [hq4]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> ring
  · change p (σ 5) = _
    rw [hq5]; refine Prod.ext ?_ ?_ <;> simp [hex] <;> linarith

/-! ### Every configuration that attains `C 6` -/

theorem dbl_affine (q : ℝ × ℝ → ℝ × ℝ) (a b c d e f : ℝ) (hq : ∀ r, q r = (a * r.1 + b * r.2 + e, c * r.1 + d * r.2 + f))
    (u v w : ℝ × ℝ) : dbl (q u) (q v) (q w) = (a * d - b * c) * dbl u v w := by
  simp only [hq, dbl]; ring

/-- An invertible affine map keeps every feasible share. -/
theorem Feasible.affine {n : ℕ} {p : Fin n → ℝ × ℝ} {s : ℝ} (h : Feasible p s) (a b c d e f : ℝ)
    (hdet : a * d - b * c ≠ 0) :
    Feasible (fun i => (a * (p i).1 + b * (p i).2 + e, c * (p i).1 + d * (p i).2 + f)) s := by
  have hd := dbl_affine (fun r => (a * r.1 + b * r.2 + e, c * r.1 + d * r.2 + f)) a b c d e f (fun _ => rfl)
  have ht : total (fun i => (a * (p i).1 + b * (p i).2 + e, c * (p i).1 + d * (p i).2 + f))
      = (a * d - b * c) ^ 2 * total p := by
    simp only [total, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_pow]
    exact congrArg (· ^ 2) (hd _ _ _)
  have hpos : 0 < (a * d - b * c) ^ 2 := by positivity
  refine ⟨by rw [ht]; exact mul_pos hpos h.1, fun t hm => ?_⟩
  rw [ht]
  have h1 := mul_le_mul_of_nonneg_left (h.2 t hm) hpos.le
  have h2 := hd (p t.1) (p t.2.1) (p t.2.2)
  rw [h2, mul_pow]
  linarith

/-- Relabeling keeps every feasible share. -/
theorem Feasible.of_perm {n : ℕ} {p : Fin n → ℝ × ℝ} {s : ℝ} (σ : Equiv.Perm (Fin n)) (h : Feasible (fun i => p (σ i)) s) :
    Feasible p s := by
  have ht := total_perm p σ
  refine ⟨ht ▸ h.1, fun t hm => ?_⟩
  have hlt := (Finset.mem_filter.1 hm).2
  have h1 := h.le_dbl (σ.symm.injective.ne hlt.1.ne) (σ.symm.injective.ne hlt.2.ne)
    (σ.symm.injective.ne (hlt.1.trans hlt.2).ne)
  simpa only [ht, Equiv.apply_symm_apply] using h1

/-- Six points attain `C 6 = 1 / 72` exactly when they are, after relabeling, the image of `hex` under an invertible
affine map. (The pinned `six_unique` does not record that the map is invertible.) -/
theorem attained_six (p : Fin 6 → ℝ × ℝ) : Feasible p (1 / 72) ↔
    ∃ (σ : Equiv.Perm (Fin 6)) (a b c d e f : ℝ), a * d - b * c ≠ 0 ∧ ∀ i,
      p (σ i) = (a * (hex i).1 + b * (hex i).2 + e, c * (hex i).1 + d * (hex i).2 + f) := by
  constructor
  · intro h
    obtain ⟨σ, a, b, c, d, e, f, hσ⟩ := six_unique_proof p h
    refine ⟨σ, a, b, c, d, e, f, fun hdet => ?_, hσ⟩
    have h0 := h.1
    rw [← total_perm p σ] at h0
    have hz : total (fun i => p (σ i)) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have h2 := dbl_affine (fun r => (a * r.1 + b * r.2 + e, c * r.1 + d * r.2 + f)) a b c d e f (fun _ => rfl)
        (ofInt hex t.1) (ofInt hex t.2.1) (ofInt hex t.2.2)
      rw [hdet, zero_mul] at h2
      simp only [hσ]
      simp only [ofInt] at h2
      rw [h2]
      norm_num
    exact h0.ne' hz
  · rintro ⟨σ, a, b, c, d, e, f, hdet, hσ⟩
    refine Feasible.of_perm σ ?_
    have h1 := hex_feasible_proof.affine a b c d e f hdet
    have e1 : (fun i => p (σ i)) = fun i => (a * (ofInt hex i).1 + b * (ofInt hex i).2 + e,
        c * (ofInt hex i).1 + d * (ofInt hex i).2 + f) := funext hσ
    rw [e1]
    exact h1

end AreaShare
