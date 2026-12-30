import GaleOdd.Proof
import Mathlib.Tactic.Module

/-! Scaling to an arbitrary `δ`, the equality case, the regular half-turn. -/
namespace GaleOdd.Pf
open Real Finset

/-! ## Scaling the first coordinate -/

/-- Dividing the first coordinate by `δ` divides every determinant by `δ`. -/
noncomputable def sv (δ : ℝ) (v : ℕ → ℝ × ℝ) (i : ℕ) : ℝ × ℝ := ((v i).1 / δ, (v i).2)

lemma cross_sv (δ : ℝ) (v : ℕ → ℝ × ℝ) (i j : ℕ) : cross (sv δ v i) (sv δ v j) = cross (v i) (v j) / δ := by
  simp only [cross, sv]; ring

lemma W_sv (δ : ℝ) (v : ℕ → ℝ × ℝ) (n i k : ℕ) : W (sv δ v) n i k = W v n i k / δ := by
  simp only [W, V, cross, sv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma areaA_sv (δ : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : areaA (sv δ v) n = areaA v n / δ := by
  simp only [areaA, cross_sv, sum_div, ite_div, zero_div]

lemma areaE_sv (δ : ℝ) (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) : areaE (sv δ v) s n = areaE v s n / δ := by
  simp only [areaE, cross_sv, neg_div, sum_div, ite_div, zero_div, mul_div_assoc]

lemma CCW_sv {δ : ℝ} (hδ : 0 < δ) {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) : CCW (sv δ v) n := by
  intro i j hij hj; rw [cross_sv]; exact div_pos (hv i j hij hj) hδ

lemma Closed_sv (δ : ℝ) {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hs : Closed v s n) : Closed (sv δ v) s n := by
  refine ⟨hs.1, ?_⟩
  have h1 := closed_X hs.2 (1 / δ) 0
  have h2 := closed_X hs.2 0 1
  ext
  · rw [Prod.fst_sum, Prod.fst_zero, ← h1]
    exact sum_congr rfl fun i _ => by simp only [Prod.smul_fst, sv, smul_eq_mul]; ring
  · rw [Prod.snd_sum, Prod.snd_zero, ← h2]
    exact sum_congr rfl fun i _ => by simp [sv]

/-- The bracket of `least_ear`. -/
noncomputable def br (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2

lemma br_pos (s : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) : 0 < br s n := by
  have := sin_pos_one (n := n) (by omega)
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold br; positivity

lemma ear_pos {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n) (hs : Closed v s n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i < n, δ ≤ W v n i 1) : δ * br s n ≤ areaA v n + areaE v s n := by
  have hv' := CCW_sv hδ0 hv
  have h1 : ∀ i < n, 1 ≤ W (sv δ v) n i 1 := by
    intro i hi; rw [W_sv, one_le_div hδ0]; exact hδ i hi
  have h := ear_one hn hv' (Closed_sv δ hs) h1
  have a1 := (am_main _ n hv' (W_one_all (by omega) h1) 1 le_rfl (by omega)).1
  have a2 := (am_main _ n hv' (W_one_all (by omega) h1) 2 (by omega) (by omega)).1
  rw [r_one (by omega)] at a1
  have h3 : br s n ≤ (areaA v n + areaE v s n) / δ := by
    rw [add_div, ← areaA_sv, ← areaE_sv]; unfold br; linarith
  rwa [le_div_iff₀ hδ0, mul_comm] at h3

lemma area_pos {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n) (hs : Closed v s n) :
    0 < areaA v n + areaE v s n := by
  obtain ⟨j, _, hj⟩ := exists_min_image (range n) (fun i => W v n i 1) ⟨0, by simp; omega⟩
  have hp := W_pos hv (k := 1) le_rfl (by omega) j
  exact (mul_pos hp (br_pos s hn)).trans_le (ear_pos hn hv hs hp fun i hi => hj i (mem_range.2 hi))

lemma no_two {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} (hv : CCW v 2) (hs : Closed v s 2) : False := by
  have h := hv 0 1 (by norm_num) (by norm_num)
  have h1 := closed_X hs.2 (-(v 0).2) (v 0).1
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  have : s 1 * cross (v 0) (v 1) = 0 := by unfold cross; linarith
  rcases hs.1 1 (by norm_num) with e | e <;> rw [e] at this <;> linarith

lemma one_zero {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} (hs : Closed v s 1) : v 0 = 0 := by
  have := hs.2
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at this
  rcases hs.1 0 (by norm_num) with e | e <;> simpa [e] using this

lemma d_eq_W {v : ℕ → ℝ × ℝ} {n i : ℕ} (hi : i < n) : d v n i = W v n i 1 := D_eq hi (by omega)

/-- `least_ear` without the hypotheses `Odd n` and `5 ≤ n`. -/
theorem ear_main (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i) :
    δ * (n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2) ≤ areaA v n + areaE v s n := by
  match n, hv, hs, hδ with
  | 0, _, _, _ => simp [areaA, areaE, bcount]
  | 1, _, _, _ => simp [areaA, areaE]
  | 2, hv, hs, _ => exact (no_two hv hs).elim
  | n + 3, hv, hs, hδ =>
    rcases le_or_gt δ 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (br_pos s (by omega)).le).trans (area_pos (by omega) hv hs).le
    · exact ear_pos (by omega) hv hs h fun i hi => d_eq_W (v := v) hi ▸ hδ i hi

/-! ## Equality -/

lemma recur {a b c : ℝ × ℝ} {q : ℝ} (h1 : cross a b = 1) (h2 : cross b c = 1) (h3 : cross a c = q) :
    c = q • b - a := by
  have e1 : cross a b * c.1 = cross a c * b.1 - cross b c * a.1 := by simp only [cross]; ring
  have e2 : cross a b * c.2 = cross a c * b.2 - cross b c * a.2 := by simp only [cross]; ring
  rw [h1, h2, h3] at e1 e2
  ext <;> simp <;> linarith

lemma eq_one {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (h1 : ∀ i < n, 1 ≤ W v n i 1)
    (heq : areaA v n + areaE v s n = n / sin (π / n) ^ 2) :
    bcount s n = 0 ∧ ∃ p q : ℝ × ℝ, ∀ i < n, v i = cos (i * (π / n)) • p + sin (i * (π / n)) • q := by
  have h := ear_one hn hv hs h1
  have h1' := W_one_all (by omega) h1
  have a1 := am_main v n hv h1' 1 le_rfl (by omega)
  have a2 := am_main v n hv h1' 2 (by omega) (by omega)
  have hB : 0 < (4 * cos (π / n / 2) ^ 2) ^ 2 := by
    have : 4 * cos (π / n / 2) ^ 2 = 2 + 2 * cos (π / n) := four_cos_sq _
    rw [this]; have := cos_ge_half hn; positivity
  have hb : 0 ≤ 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2 := by positivity
  rw [r_one (by omega)] at a1
  have b1 := a1.1
  have b2 := a2.1
  rw [heq] at h
  have w1 := a1.2 (by linarith)
  have w2 := a2.2 (by linarith)
  have hb0 : 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2 ≤ 0 := by linarith
  have hbz : (bcount s n : ℝ) = 0 := by
    rw [div_le_iff₀ hB, zero_mul] at hb0
    have : (0 : ℝ) ≤ bcount s n := Nat.cast_nonneg _
    linarith
  refine ⟨by exact_mod_cast hbz, v 0, (1 / sin (π / n)) • (v 1 - cos (π / n) • v 0), ?_⟩
  have hsn := (sin_pos_one (n := n) (by omega)).ne'
  have step : ∀ i, i + 2 < n → v (i + 2) = (2 * cos (π / n)) • v (i + 1) - v i := by
    intro i hi
    have c1 := w1 i (by omega)
    have c2 := w1 (i + 1) (by omega)
    have c3 := w2 i (by omega)
    rw [W, V_lt (by omega), V_lt (by omega)] at c1 c2 c3
    rw [r_two (by omega)] at c3
    exact recur c1 c2 c3
  have both : ∀ i, i + 1 < n →
      v i = cos (i * (π / n)) • v 0 + sin (i * (π / n)) • (1 / sin (π / n)) • (v 1 - cos (π / n) • v 0) ∧
      v (i + 1) = cos ((i + 1 : ℕ) * (π / n)) • v 0
        + sin ((i + 1 : ℕ) * (π / n)) • (1 / sin (π / n)) • (v 1 - cos (π / n) • v 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      constructor
      · simp
      · simp [smul_smul, hsn]
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨i2, ?_⟩
      have ec : cos ((i + 1 + 1 : ℕ) * (π / n)) = 2 * cos (π / n) * cos ((i + 1 : ℕ) * (π / n)) - cos (i * (π / n)) := by
        have e1 : ((i + 1 + 1 : ℕ) : ℝ) * (π / n) = (i + 1 : ℕ) * (π / n) + π / n := by push_cast; ring
        have e2 : (i : ℝ) * (π / n) = (i + 1 : ℕ) * (π / n) - π / n := by push_cast; ring
        rw [e1, e2, cos_add, cos_sub]; ring
      have es : sin ((i + 1 + 1 : ℕ) * (π / n)) = 2 * cos (π / n) * sin ((i + 1 : ℕ) * (π / n)) - sin (i * (π / n)) := by
        have e1 : ((i + 1 + 1 : ℕ) : ℝ) * (π / n) = (i + 1 : ℕ) * (π / n) + π / n := by push_cast; ring
        have e2 : (i : ℝ) * (π / n) = (i + 1 : ℕ) * (π / n) - π / n := by push_cast; ring
        rw [e1, e2, sin_add, sin_sub]; ring
      rw [show i + 1 + 1 = i + 2 from rfl] at ec es ⊢
      rw [step i (by omega), ec, es]
      generalize hu : (1 / sin (π / n)) • (v 1 - cos (π / n) • v 0) = u at i1 i2 ⊢
      rw [i2, i1]
      module
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact (both 0 (by omega)).1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (both j hi).2

/-- `least_ear_equality` without the hypotheses `Odd n` and `5 ≤ n`. -/
theorem equality_main (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i)
    (heq : areaA v n + areaE v s n = δ * (n / sin (π / n) ^ 2)) :
    bcount s n = 0 ∧ ∃ a b c e : ℝ, ∀ i < n,
      v i = (a * cos (i * π / n) + b * sin (i * π / n), c * cos (i * π / n) + e * sin (i * π / n)) := by
  match n, hv, hs, hδ, heq with
  | 0, _, _, _, _ => exact ⟨by simp [bcount], 0, 0, 0, 0, fun i hi => absurd hi (by omega)⟩
  | 1, _, hs, _, _ =>
    refine ⟨?_, 0, 0, 0, 0, fun i hi => ?_⟩
    · unfold bcount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi
      obtain rfl : i = 0 := by simpa using hi
      rcases hs.1 0 (by norm_num) with e | e <;> simp [sext, e] <;> norm_num
    · obtain rfl : i = 0 := by omega
      rw [one_zero hs]; ext <;> simp
  | 2, hv, hs, _, _ => exact (no_two hv hs).elim
  | n + 3, hv, hs, hδ, heq =>
    have hpos := area_pos (by omega) hv hs
    have hsn := sin_pos_one (n := n + 3) (by omega)
    have hδ0 : 0 < δ := by
      by_contra h
      have : δ * (((n + 3 : ℕ) : ℝ) / sin (π / (n + 3 : ℕ)) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith
    have h1 : ∀ i < n + 3, 1 ≤ W (sv δ v) (n + 3) i 1 := by
      intro i hi; rw [W_sv, one_le_div hδ0, ← d_eq_W hi]; exact hδ i hi
    obtain ⟨hb, p, q, h⟩ := eq_one (by omega) (CCW_sv hδ0 hv) (Closed_sv δ hs) h1
      (by rw [areaA_sv, areaE_sv, ← add_div, heq, mul_div_cancel_left₀ _ hδ0.ne'])
    refine ⟨hb, δ * p.1, δ * q.1, p.2, q.2, fun i hi => ?_⟩
    have hi' := h i hi
    have f1 := congrArg Prod.fst hi'
    have f2 := congrArg Prod.snd hi'
    simp only [sv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at f1 f2
    rw [div_eq_iff hδ0.ne'] at f1
    ext
    · simp only [mul_div_assoc]; rw [f1]; ring
    · simp only [mul_div_assoc]; rw [f2]; ring

/-! ## The regular half-turn -/

section regular
variable (h x : ℝ)

lemma tel1 (m : ℕ) : ∑ i ∈ range m, 2 * sin h * sin ((x - i) * (2 * h))
    = cos ((2 * (x - m) + 1) * h) - cos ((2 * x + 1) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show (2 * (x - (m + 1)) + 1) * h = (x - m) * (2 * h) - h by ring,
      show (2 * (x - m) + 1) * h = (x - m) * (2 * h) + h by ring, cos_add, cos_sub]
    ring

lemma tel2 (m : ℕ) : ∑ j ∈ range m, 2 * sin h * cos ((2 * (j : ℝ) + 1) * h) = sin (m * (2 * h)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show ((m : ℝ) + 1) * (2 * h) = (2 * m + 1) * h + h by ring,
      show (m : ℝ) * (2 * h) = (2 * m + 1) * h - h by ring, sin_add, sin_sub]
    ring

lemma tel3 (m : ℕ) : ∑ i ∈ range m, 2 * cos h * ((-1) ^ i * sin ((x - i) * (2 * h)))
    = sin ((2 * x + 1) * h) - (-1) ^ m * sin ((2 * (x - m) + 1) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show (2 * (x - (m + 1)) + 1) * h = (x - m) * (2 * h) - h by ring,
      show (2 * (x - m) + 1) * h = (x - m) * (2 * h) + h by ring, sin_add, sin_sub, pow_succ]
    ring

lemma tel4 (m : ℕ) : ∑ j ∈ range m, 2 * cos h * ((-1) ^ j * sin ((2 * (j : ℝ) + 1) * h))
    = -((-1) ^ m * sin (m * (2 * h))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show ((m : ℝ) + 1) * (2 * h) = (2 * m + 1) * h + h by ring,
      show (m : ℝ) * (2 * h) = (2 * m + 1) * h - h by ring, sin_add, sin_sub, pow_succ]
    ring

lemma tel5 (m : ℕ) : ∑ i ∈ range m, 2 * cos h * ((-1) ^ i * cos (i * (2 * h)))
    = cos h - (-1) ^ m * cos (m * (2 * h) - h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show ((m : ℝ) + 1) * (2 * h) - h = m * (2 * h) + h by ring, cos_add, cos_sub, pow_succ]
    ring

lemma tel6 (m : ℕ) : ∑ i ∈ range m, 2 * cos h * ((-1) ^ i * sin (i * (2 * h)))
    = -sin h - (-1) ^ m * sin (m * (2 * h) - h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show ((m : ℝ) + 1) * (2 * h) - h = m * (2 * h) + h by ring, sin_add, sin_sub, pow_succ]
    ring

end regular

lemma cross_reg (a b : ℝ) : cross (cos a, sin a) (cos b, sin b) = sin (b - a) := by
  rw [cross, sin_sub]; ring

theorem regular_main (n : ℕ) (hodd : Odd n) (h3 : 2 ≤ n) :
    let v : ℕ → ℝ × ℝ := fun i => (cos (i * π / n), sin (i * π / n))
    let s : ℕ → ℝ := fun i => (-1) ^ i
    CCW v n ∧ Closed v s n ∧ (∀ i < n, sin (π / n) ≤ d v n i) ∧ bcount s n = 0 ∧
      areaA v n + areaE v s n = sin (π / n) * (n / sin (π / n) ^ 2) := by
  intro v s
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsn := sin_pos_one h3
  obtain ⟨h, hh⟩ : ∃ h, h = π / n / 2 := ⟨_, rfl⟩
  have hθ : π / n = 2 * h := by rw [hh]; ring
  have hnh : (n : ℝ) * (2 * h) = π := by rw [← hθ]; field_simp
  have hsc : sin (2 * h) = 2 * sin h * cos h := sin_two_mul h
  rw [hθ] at hsn ⊢
  have hc : cos h ≠ 0 := by intro e; rw [hsc, e] at hsn; simp at hsn
  have hsh : sin h ≠ 0 := by intro e; rw [hsc, e] at hsn; simp at hsn
  have hv : ∀ i, v i = (cos (i * (2 * h)), sin (i * (2 * h))) := by
    intro i; simp only [v, mul_div_assoc, hθ]
  have cv : ∀ i j, cross (v i) (v j) = sin (((j : ℝ) - i) * (2 * h)) := by
    intro i j; rw [hv, hv, cross_reg]; ring_nf
  have ho : (-1 : ℝ) ^ n = -1 := hodd.neg_one_pow
  refine ⟨?_, ⟨fun i _ => neg_one_pow_eq_or ℝ i, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij hj
    rw [cv, ← Nat.cast_sub hij.le, ← hθ]
    exact sin_pos_n (by omega) (by omega)
  · have c1 := tel5 h n
    have c2 := tel6 h n
    rw [ho, hnh, cos_pi_sub, ← mul_sum] at c1
    rw [ho, hnh, sin_pi_sub, ← mul_sum] at c2
    have c1' : ∑ i ∈ range n, (-1 : ℝ) ^ i * cos (i * (2 * h)) = 0 := by
      have : 2 * cos h * ∑ i ∈ range n, (-1 : ℝ) ^ i * cos (i * (2 * h)) = 0 := by rw [c1]; ring
      exact (mul_eq_zero.1 this).resolve_left (by simpa using hc)
    have c2' : ∑ i ∈ range n, (-1 : ℝ) ^ i * sin (i * (2 * h)) = 0 := by
      have : 2 * cos h * ∑ i ∈ range n, (-1 : ℝ) ^ i * sin (i * (2 * h)) = 0 := by rw [c2]; ring
      exact (mul_eq_zero.1 this).resolve_left (by simpa using hc)
    ext
    · rw [Prod.fst_sum, Prod.fst_zero, ← c1']
      exact sum_congr rfl fun i _ => by rw [hv]; simp [s]
    · rw [Prod.snd_sum, Prod.snd_zero, ← c2']
      exact sum_congr rfl fun i _ => by rw [hv]; simp [s]
  · intro i hi
    rw [d_eq_W hi, W, V_lt hi]
    by_cases hi1 : i + 1 < n
    · rw [V_lt hi1, cv]; push_cast; rw [add_sub_cancel_left, one_mul]
    · have e : V v n (i + 1) = -v 0 := by
        rw [show i + 1 = 0 + n by omega, V_add (by omega), V_lt (by omega)]
      rw [e, cross_neg_right, ← cross_swap, cv]
      have : (i : ℝ) = n - 1 := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : i + 1 = n)
      rw [this, Nat.cast_zero, sub_zero, sub_mul, hnh, one_mul, sin_pi_sub]
  · unfold bcount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi
    rw [mem_range] at hi
    have hne : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
    unfold sext
    rw [if_pos hi]
    by_cases hi1 : i + 1 < n
    · rw [if_pos hi1]
      simp only [s, pow_succ]
      intro e; apply hne; linarith
    · rw [if_neg hi1, show i + 1 - n = 0 by omega]
      have : (-1 : ℝ) ^ i = 1 := by
        have hi2 : n = i + 1 := by omega
        rw [hi2, pow_succ] at ho; linarith
      simp only [s, this, pow_zero]; norm_num
  · have hA : 2 * sin h * areaA v n = n * cos h := by
      have key : ∑ j ∈ range n, cos ((2 * (j : ℝ) + 1) * h) = 0 := by
        have := tel2 h n
        rw [hnh, sin_pi, ← mul_sum] at this
        exact (mul_eq_zero.1 this).resolve_left (by simpa using hsh)
      rw [areaA, tri_sum n fun i j => cross (v i) (v j), mul_sum]
      have : ∀ j ∈ range n, 2 * sin h * ∑ i ∈ range j, cross (v i) (v j)
          = cos h - cos ((2 * (j : ℝ) + 1) * h) := by
        intro j _
        have t := tel1 h j j
        rw [mul_sum]; simp only [cv]; rw [t]; simp
      rw [sum_congr rfl this, sum_sub_distrib, key]; simp
    have hE : 2 * cos h * areaE v s n = n * sin h := by
      have key : ∑ j ∈ range n, (-1 : ℝ) ^ j * sin ((2 * (j : ℝ) + 1) * h) = 0 := by
        have := tel4 h n
        rw [hnh, sin_pi, ← mul_sum, mul_zero, neg_zero] at this
        exact (mul_eq_zero.1 this).resolve_left (by simpa using hc)
      rw [areaE, tri_sum n fun i j => s i * s j * cross (v i) (v j), mul_neg, mul_sum]
      have : ∀ j ∈ range n, 2 * cos h * ∑ i ∈ range j, s i * s j * cross (v i) (v j)
          = (-1) ^ j * sin ((2 * (j : ℝ) + 1) * h) - sin h := by
        intro j _
        have t := tel3 h j j
        have e : 2 * cos h * ∑ i ∈ range j, s i * s j * cross (v i) (v j)
            = (-1) ^ j * ∑ i ∈ range j, 2 * cos h * ((-1) ^ i * sin (((j : ℝ) - i) * (2 * h))) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => by rw [cv]; simp only [s]; ring
        have hsq : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
        rw [e, t, sub_self, mul_zero, zero_add, one_mul, mul_sub, ← mul_assoc, hsq, one_mul]
      rw [sum_congr rfl this, sum_sub_distrib, key]; simp
    have hA' : areaA v n = n * cos h / (2 * sin h) := by rw [← hA]; field_simp
    have hE' : areaE v s n = n * sin h / (2 * cos h) := by rw [← hE]; field_simp
    rw [hA', hE', hsc]
    field_simp
    linear_combination sin_sq_add_cos_sq h

end GaleOdd.Pf
