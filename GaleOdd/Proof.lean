import GaleOdd.Statement
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Proofs for `GaleOdd.Statement`. Lemma names here differ from the four pinned names. -/
namespace GaleOdd.Pf
open Real Finset

/-! ## Periodic sums and products -/

lemma sum_shift_one {n : ℕ} {f : ℕ → ℝ} (h : f n = f 0) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ range n, f i := by
  have h1 := sum_range_succ f n
  have h2 := sum_range_succ' f n
  linarith

lemma prod_shift_one {n : ℕ} {f : ℕ → ℝ} (h : f n = f 0) (h0 : f 0 ≠ 0) :
    ∏ i ∈ range n, f (i + 1) = ∏ i ∈ range n, f i := by
  have h1 := prod_range_succ f n
  have h2 := prod_range_succ' f n
  rw [h] at h1
  exact mul_right_cancel₀ h0 (h2.symm.trans h1)

lemma prod_shift {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, f (i + n) = f i) (h0 : ∀ i, f i ≠ 0) (k : ℕ) :
    ∏ i ∈ range n, f (i + k) = ∏ i ∈ range n, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have := prod_shift_one (n := n) (f := fun i => f (i + k))
      (by simpa [add_comm] using h k) (h0 _)
    simpa [add_assoc, add_comm, add_left_comm] using this

/-! ## The antiperiodic extension -/

/-- `v` extended to all of `ℕ` by `V (k + n) = - V k`. -/
noncomputable def V (v : ℕ → ℝ × ℝ) (n k : ℕ) : ℝ × ℝ := (-1 : ℝ) ^ (k / n) • v (k % n)

lemma V_add {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 0 < n) (k : ℕ) : V v n (k + n) = -V v n k := by
  simp [V, Nat.add_div_right _ hn, pow_succ]

lemma V_lt {v : ℕ → ℝ × ℝ} {n k : ℕ} (hk : k < n) : V v n k = v k := by
  simp [V, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

lemma vext_eq {v : ℕ → ℝ × ℝ} {n k : ℕ} (hk : k < 2 * n) : vext v n k = V v n k := by
  unfold vext
  split_ifs with h
  · rw [V_lt h]
  · have : V v n k = -V v n (k - n) := by
      rw [← V_add (by omega)]; congr 1; omega
    rw [this, V_lt (by omega)]

lemma cross_neg_neg (p q : ℝ × ℝ) : cross (-p) (-q) = cross p q := by simp [cross]
lemma cross_neg_right (p q : ℝ × ℝ) : cross p (-q) = -cross p q := by simp [cross]; ring
lemma cross_swap (p q : ℝ × ℝ) : cross p q = -cross q p := by simp only [cross]; ring
lemma cross_self (p : ℝ × ℝ) : cross p p = 0 := by simp [cross]; ring

/-- `W i k = [V i, V (i + k)]`, periodic in `i`. -/
noncomputable def W (v : ℕ → ℝ × ℝ) (n i k : ℕ) : ℝ := cross (V v n i) (V v n (i + k))

lemma W_add {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 0 < n) (k i : ℕ) : W v n (i + n) k = W v n i k := by
  unfold W
  rw [show i + n + k = i + k + n by ring, V_add hn, V_add hn, cross_neg_neg]

lemma D_eq {v : ℕ → ℝ × ℝ} {n i k : ℕ} (hi : i < n) (hk : k ≤ n) : D v n i k = W v n i k := by
  unfold D W
  rw [vext_eq (by omega), vext_eq (by omega)]

lemma W_pos {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : ℕ) :
    0 < W v n i k := by
  have hn : 0 < n := by omega
  have base : ∀ i < n, 0 < W v n i k := by
    intro i hi
    unfold W
    rw [V_lt hi]
    by_cases h : i + k < n
    · rw [V_lt h]; exact hv _ _ (by omega) h
    · rw [show i + k = (i + k - n) + n by omega, V_add hn, V_lt (by omega), cross_neg_right, ← cross_swap]
      exact hv _ _ (by omega) hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < n
    · exact base i h
    · have := ih (i - n) (by omega)
      rwa [← W_add hn, Nat.sub_add_cancel (by omega)] at this

/-- `W i (n - k) = W (i + n - k) k`: the reflection of the circular distance. -/
lemma W_refl {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) (i : ℕ) :
    W v n (i + k) (n - k) = W v n i k := by
  unfold W
  rw [show i + k + (n - k) = i + n by omega, V_add hn, cross_neg_right, ← cross_swap]

/-! ## Cyclic geometric means -/

/-- Superadditivity of the geometric mean. -/
lemma geom_add {n : ℕ} (hn : 0 < n) {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∏ i ∈ range n, a i) ^ ((n : ℝ)⁻¹) + (∏ i ∈ range n, b i) ^ ((n : ℝ)⁻¹)
      ≤ (∏ i ∈ range n, (a i + b i)) ^ ((n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ i, 0 < a i + b i := fun i => add_pos (ha i) (hb i)
  have key : ∀ z : ℕ → ℝ, (∀ i, 0 < z i) →
      (∏ i ∈ range n, z i) ^ ((n : ℝ)⁻¹)
        ≤ (∏ i ∈ range n, (a i + b i)) ^ ((n : ℝ)⁻¹) * ∑ i ∈ range n, (n : ℝ)⁻¹ * (z i / (a i + b i)) := by
    intro z hz
    have h := Real.geom_mean_le_arith_mean_weighted (range n) (fun _ => (n : ℝ)⁻¹)
      (fun i => z i / (a i + b i)) (fun _ _ => by positivity)
      (by simp [hn'.ne']) (fun i _ => (div_pos (hz i) (hc i)).le)
    rw [Real.finsetProd_rpow _ _ (fun i _ => (div_pos (hz i) (hc i)).le), prod_div_distrib,
      Real.div_rpow (prod_nonneg fun i _ => (hz i).le) (prod_nonneg fun i _ => (hc i).le),
      div_le_iff₀ (Real.rpow_pos_of_pos (prod_pos fun i _ => hc i) _)] at h
    linarith
  have h1 := key a ha
  have h2 := key b hb
  have h3 : ∑ i ∈ range n, (n : ℝ)⁻¹ * (a i / (a i + b i)) + ∑ i ∈ range n, (n : ℝ)⁻¹ * (b i / (a i + b i)) = 1 := by
    rw [← sum_add_distrib]
    have : ∀ i ∈ range n, (n : ℝ)⁻¹ * (a i / (a i + b i)) + (n : ℝ)⁻¹ * (b i / (a i + b i)) = (n : ℝ)⁻¹ := by
      intro i _
      have := (hc i).ne'
      field_simp
    rw [sum_congr rfl this]
    simp [hn'.ne']
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [← mul_add, h3, mul_one]

/-- The four-vector identity. -/
lemma plucker (a b c e : ℝ × ℝ) : cross a c * cross b e = cross a b * cross c e + cross a e * cross b c := by
  simp only [cross]; ring

lemma plucker_W (v : ℕ → ℝ × ℝ) (n i k : ℕ) :
    W v n i (k + 1) * W v n (i + 1) (k + 1)
      = W v n i 1 * W v n (i + (k + 1)) 1 + W v n i (k + 2) * W v n (i + 1) k := by
  unfold W
  rw [show i + 1 + (k + 1) = i + (k + 2) by ring, show i + (k + 1) + 1 = i + (k + 2) by ring,
    show i + 1 + k = i + (k + 1) by ring]
  exact plucker _ _ _ _

/-- The geometric mean `M k` of the `W i k`. -/
noncomputable def M (v : ℕ → ℝ × ℝ) (n k : ℕ) : ℝ := (∏ i ∈ range n, W v n i k) ^ ((n : ℝ)⁻¹)

lemma M_pos {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < M v n k :=
  Real.rpow_pos_of_pos (prod_pos fun i _ => W_pos hv hk hkn i) _

lemma M_step {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 < n) :
    M v n 1 ^ 2 + M v n (k + 2) * M v n k ≤ M v n (k + 1) ^ 2 := by
  have hn : 0 < n := by omega
  have pos := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) => W_pos hv h1 h2
  have h := geom_add hn (a := fun i => W v n i 1 * W v n (i + (k + 1)) 1)
    (b := fun i => W v n i (k + 2) * W v n (i + 1) k)
    (fun i => mul_pos (pos 1 le_rfl (by omega) _) (pos 1 le_rfl (by omega) _))
    (fun i => mul_pos (pos _ (by omega) (by omega) _) (pos _ (by omega) (by omega) _))
  simp only [← plucker_W] at h
  have sh := fun (j m : ℕ) (h1 : 1 ≤ j) (h2 : j < n) =>
    prod_shift (n := n) (f := fun i => W v n i j) (W_add hn j) (fun i => (pos j h1 h2 i).ne') m
  have nn := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) =>
    prod_nonneg (s := range n) fun i _ => (pos j h1 h2 i).le
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, sh 1 (k + 1) le_rfl (by omega),
    sh k 1 hk (by omega), sh (k + 1) 1 (by omega) (by omega),
    Real.mul_rpow (nn 1 le_rfl (by omega)) (nn 1 le_rfl (by omega)),
    Real.mul_rpow (nn _ (by omega) (by omega)) (nn k hk (by omega)),
    Real.mul_rpow (nn (k + 1) (by omega) (by omega)) (nn _ (by omega) (by omega))] at h
  simpa [M, sq] using h

lemma M_last {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) (hn : 2 ≤ n) : M v n (n - 1) = M v n 1 := by
  unfold M
  congr 1
  rw [← prod_shift (f := fun i => W v n i (n - 1)) (W_add (by omega) _)
    (fun i => (W_pos hv (by omega) (by omega) i).ne') 1]
  exact prod_congr rfl fun i _ => W_refl (by omega) (by omega) i

/-- The regular value `sin (kθ) / sin θ`. -/
noncomputable def r (n k : ℕ) : ℝ := sin (k * (π / n)) / sin (π / n)

lemma sin_pos_n {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < sin (k * (π / n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ hn]
  nlinarith [pi_pos]

lemma sin_pos_one {n : ℕ} (hn : 2 ≤ n) : 0 < sin (π / n) := by
  simpa using sin_pos_n (n := n) (k := 1) le_rfl (by omega)

lemma r_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < r n k :=
  div_pos (sin_pos_n hk hkn) (sin_pos_one (by omega))

lemma r_one {n : ℕ} (hn : 2 ≤ n) : r n 1 = 1 := by
  simp [r, (sin_pos_one hn).ne']

lemma r_last {n : ℕ} (hn : 2 ≤ n) : r n (n - 1) = 1 := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : ((n - 1 : ℕ) : ℝ) * (π / n) = π - π / n := by
    rw [Nat.cast_sub (by omega)]; field_simp; simp
  rw [r, this, sin_pi_sub, div_self (sin_pos_one hn).ne']

lemma r_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : r n (k + 1) ^ 2 = 1 + r n (k + 2) * r n k := by
  have h := (sin_pos_one hn).ne'
  unfold r
  generalize π / (n : ℝ) = t at h ⊢
  push_cast
  have e1 : sin (((k : ℝ) + 2) * t) = sin ((k + 1) * t) * cos t + cos ((k + 1) * t) * sin t := by
    rw [← sin_add]; ring_nf
  have e2 : sin ((k : ℝ) * t) = sin ((k + 1) * t) * cos t - cos ((k + 1) * t) * sin t := by
    rw [← sin_sub]; ring_nf
  rw [e1, e2]
  have hpq := sin_sq_add_cos_sq (((k : ℝ) + 1) * t)
  generalize sin (((k : ℝ) + 1) * t) = p at hpq ⊢
  generalize cos (((k : ℝ) + 1) * t) = q at hpq ⊢
  field_simp
  linear_combination (-p ^ 2) * sin_sq_add_cos_sq t + sin t ^ 2 * hpq

theorem r_le_M {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) (h1 : 1 ≤ M v n 1) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    r n k ≤ M v n k := by
  have hn : 2 ≤ n := by omega
  obtain ⟨j, hj, hmin⟩ := exists_min_image (Icc 1 (n - 1)) (fun k => M v n k / r n k) ⟨1, by simp; omega⟩
  rw [mem_Icc] at hj
  have rp := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) => r_pos h1 h2
  suffices h : 1 ≤ M v n j / r n j by
    have := h.trans (hmin k (by rw [mem_Icc]; omega))
    rwa [le_div_iff₀ (rp k hk hkn), one_mul] at this
  by_contra hlt
  push Not at hlt
  have hj1 : j ≠ 1 := by rintro rfl; rw [r_one hn, div_one] at hlt; linarith
  have hj2 : j ≠ n - 1 := by rintro rfl; rw [r_last hn, M_last hv hn, div_one] at hlt; linarith
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hs := M_step hv (k := i) (by omega) (by omega)
  have hr := r_step hn i
  have a1 := hmin i (by rw [mem_Icc]; omega)
  have a2 := hmin (i + 2) (by rw [mem_Icc]; omega)
  have p0 := rp i (by omega) (by omega)
  have p1 := rp (i + 1) (by omega) (by omega)
  have p2 := rp (i + 2) (by omega) (by omega)
  have mp := M_pos hv (k := i + 1) (by omega) (by omega)
  have mpos : 0 < M v n (i + 1) / r n (i + 1) := div_pos mp p1
  have me : M v n (i + 1) = M v n (i + 1) / r n (i + 1) * r n (i + 1) := by field_simp
  set m := M v n (i + 1) / r n (i + 1)
  rw [le_div_iff₀ p0] at a1
  rw [le_div_iff₀ p2] at a2
  have h3 : (m * r n (i + 2)) * (m * r n i) ≤ M v n (i + 2) * M v n i :=
    mul_le_mul a2 a1 (by positivity) (M_pos hv (by omega) (by omega)).le
  rw [me] at hs
  have h4 : 1 ≤ M v n 1 ^ 2 := one_le_pow₀ h1
  have h5 : m ^ 2 < 1 := by nlinarith
  nlinarith

lemma M_pow {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : CCW v n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    M v n k ^ n = ∏ i ∈ range n, W v n i k :=
  Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => (W_pos hv hk hkn i).le) (by omega)

theorem gm_main (v : ℕ → ℝ × ℝ) (n : ℕ) (hv : CCW v n)
    (h1 : 1 ≤ ∏ i ∈ range n, W v n i 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    r n k ^ n ≤ ∏ i ∈ range n, W v n i k := by
  rw [← M_pow hv hk1 hkn]
  exact pow_le_pow_left₀ (r_pos hk1 hkn).le (r_le_M hv (Real.one_le_rpow h1 (by positivity)) hk1 hkn) n

lemma one_le_prod_real {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ]; nlinarith [h n]

/-- Arithmetic form with its equality case. -/
theorem am_main (v : ℕ → ℝ × ℝ) (n : ℕ) (hv : CCW v n)
    (h1 : ∀ i, 1 ≤ W v n i 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    n * r n k ≤ ∑ i ∈ range n, W v n i k ∧
      (∑ i ∈ range n, W v n i k ≤ n * r n k → ∀ i < n, W v n i k = r n k) := by
  have hp := gm_main v n hv (one_le_prod_real h1) k hk1 hkn
  have rp := r_pos hk1 hkn
  have wp := W_pos hv hk1 hkn
  have hlog : 0 ≤ ∑ i ∈ range n, log (W v n i k / r n k) := by
    rw [← log_prod (fun i _ => (div_pos (wp i) rp).ne'), prod_div_distrib]
    apply log_nonneg
    rw [prod_const, card_range, le_div_iff₀ (by positivity), one_mul]
    exact hp
  have hle : ∀ i, log (W v n i k / r n k) ≤ W v n i k / r n k - 1 :=
    fun i => log_le_sub_one_of_pos (div_pos (wp i) rp)
  have hs : ∑ i ∈ range n, (W v n i k / r n k - 1) = (∑ i ∈ range n, W v n i k) / r n k - n := by
    rw [sum_sub_distrib, sum_div]; simp
  constructor
  · have := hlog.trans (sum_le_sum fun i _ => hle i)
    rw [hs, sub_nonneg, le_div_iff₀ rp] at this
    exact this
  · intro hu i hi
    rw [← div_le_iff₀ rp] at hu
    have h0 : ∑ i ∈ range n, ((W v n i k / r n k - 1) - log (W v n i k / r n k)) = 0 := by
      apply le_antisymm
      · rw [sum_sub_distrib, hs]; linarith
      · exact sum_nonneg fun i _ => sub_nonneg.2 (hle i)
    rw [sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hle i)] at h0
    have hi' := h0 i (mem_range.2 hi)
    by_contra hne
    have : W v n i k / r n k ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq rp.ne']; exact hne
    have := log_lt_sub_one_of_pos (div_pos (wp i) rp) this
    linarith

/-! ## The area as a sum over all circular distances -/

lemma tri_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i < j then f i j else 0) = ∑ j ∈ range N, ∑ i ∈ range j, f i j := by
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

lemma two_area (v : ℕ → ℝ × ℝ) {n : ℕ} (hn : 0 < n) :
    2 * areaA v n = ∑ k ∈ range n, ∑ i ∈ range n, W v n i k := by
  have h1 : areaA v n = ∑ i ∈ range n, ∑ j ∈ range n, if j < i then cross (v j) (v i) else 0 := by
    rw [areaA, sum_comm]
  have h2 : 2 * areaA v n = ∑ i ∈ range n, ∑ j ∈ range n,
      ((if i < j then cross (v i) (v j) else 0) + (if j < i then cross (v j) (v i) else 0)) := by
    simp only [sum_add_distrib]
    rw [← h1, two_mul]; rfl
  rw [h2, sum_comm (s := range n) (f := fun k i => W v n i k)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h3 : ∑ k ∈ range n, W v n i k = ∑ k ∈ range (n - i), W v n i k + ∑ k ∈ range i, W v n i (n - i + k) := by
    rw [← sum_range_add]; congr 2; omega
  have h4 : ∀ g : ℕ → ℝ, ∑ j ∈ range n, g j = ∑ j ∈ range i, g j + ∑ k ∈ range (n - i), g (i + k) := by
    intro g; rw [← sum_range_add]; congr 2; omega
  rw [h3, h4, add_comm]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    unfold W
    rw [V_lt hi, V_lt (by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [cross_self]
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    unfold W
    rw [show i + (n - i + k) = k + n by omega, V_add hn, V_lt hi, V_lt (by omega), cross_neg_right,
      ← cross_swap, if_neg (by omega), if_pos hk, zero_add]

lemma sum_sin (θ : ℝ) (N : ℕ) :
    ∑ k ∈ range N, 2 * (1 - cos θ) * sin (k * θ) = sin θ - sin (N * θ) + sin (N * θ - θ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [show ((N : ℝ) + 1) * θ = N * θ + θ by ring, add_sub_cancel_right, sin_add, sin_sub]
    ring

lemma cos_lt_one_n {n : ℕ} (hn : 2 ≤ n) : cos (π / n) < 1 := by
  have h := sin_pos_one hn
  have := sin_sq_add_cos_sq (π / n)
  nlinarith [neg_one_le_cos (π / n)]

lemma sum_r {n : ℕ} (hn : 2 ≤ n) : ∑ k ∈ range n, r n k = 1 / (1 - cos (π / n)) := by
  have hs := (sin_pos_one hn).ne'
  have hc : 1 - cos (π / n) ≠ 0 := (sub_pos.2 (cos_lt_one_n hn)).ne'
  have h := sum_sin (π / n) n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mul_div_cancel₀ _ hn0, sin_pi, sin_pi_sub, ← mul_sum] at h
  unfold r
  rw [← sum_div, div_eq_div_iff hs hc]
  linarith

lemma r_two {n : ℕ} (hn : 2 ≤ n) : r n 2 = 2 * cos (π / n) := by
  have := (sin_pos_one hn).ne'
  unfold r
  push_cast
  rw [sin_two_mul]; field_simp

/-- Lower bound for the area, keeping the excess of the first two circular distances. -/
lemma area_ge {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n) (h1 : ∀ i, 1 ≤ W v n i 1) :
    n / (1 - cos (π / n)) + (∑ i ∈ range n, W v n i 1 - n)
      + (∑ i ∈ range n, W v n i 2 - n * (2 * cos (π / n))) ≤ 2 * areaA v n := by
  rw [two_area v (by omega)]
  have key : (∑ i ∈ range n, W v n i 1 - n * r n 1) + (∑ i ∈ range n, W v n i 2 - n * r n 2)
      ≤ ∑ k ∈ range n, (∑ i ∈ range n, W v n i k - n * r n k) := by
    have hsub : ({1, 2} : Finset ℕ) ⊆ range n := by
      intro x; simp only [mem_insert, mem_singleton, mem_range]; omega
    rw [← sum_pair (f := fun k => ∑ i ∈ range n, W v n i k - n * r n k) (by norm_num : (1 : ℕ) ≠ 2)]
    refine sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
    rw [mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [W, cross_self, r]
    · exact sub_nonneg.2 (am_main v n hv h1 k hk0 hk).1
  rw [sum_sub_distrib, ← mul_sum, sum_r (by omega), r_one (by omega), r_two (by omega)] at key
  have : (n : ℝ) / (1 - cos (π / n)) = n * (1 / (1 - cos (π / n))) := by ring
  linarith

/-! ## The closure energy -/

section energy
variable (a t y : ℕ → ℝ)

lemma en_R (m : ℕ) : ∑ k ∈ range m, (t (k + 1) - t k) * ∑ i ∈ range (k + 1), a i
    = t m * ∑ i ∈ range (m + 1), a i - ∑ i ∈ range (m + 1), a i * t i := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), sum_range_succ (fun i => a i * t i) (m + 1)]
    ring

lemma en_Q (m : ℕ) : ∑ j ∈ range (m + 1), ∑ i ∈ range j, a i * a j * (t j - t i)
      + ∑ k ∈ range m, (t (k + 1) - t k) * (∑ i ∈ range (k + 1), a i) ^ 2
    = (∑ i ∈ range (m + 1), a i) * ∑ k ∈ range m, (t (k + 1) - t k) * ∑ i ∈ range (k + 1), a i := by
  have inner : ∀ j, ∑ i ∈ range j, a i * a j * (t j - t i)
      = a j * (t j * ∑ i ∈ range j, a i - ∑ i ∈ range j, a i * t i) := by
    intro j
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  induction m with
  | zero => simp
  | succ m ih =>
    have hR := en_R a t m
    rw [sum_range_succ _ (m + 1), inner (m + 1),
      sum_range_succ (fun k => (t (k + 1) - t k) * (∑ i ∈ range (k + 1), a i) ^ 2) m,
      sum_range_succ (fun k => (t (k + 1) - t k) * ∑ i ∈ range (k + 1), a i) m,
      sum_range_succ a (m + 1)]
    linear_combination ih - a (m + 1) * hR

lemma en_N (m : ℕ) : ∑ k ∈ range m, (∑ i ∈ range (k + 1), a i) * (y k - y (k + 1))
    = ∑ i ∈ range (m + 1), a i * y i - (∑ i ∈ range (m + 1), a i) * y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), sum_range_succ a (m + 1)]
    ring

lemma en_ex (m : ℕ) (l c : ℝ) (S y h : ℕ → ℝ) (hh : ∀ k < m, h k ≠ 0) :
    ∑ k ∈ range m, h k * (S k - l * ((y k - y (k + 1)) / h k - c)) ^ 2
      = ∑ k ∈ range m, h k * S k ^ 2 - 2 * l * ∑ k ∈ range m, S k * (y k - y (k + 1))
        + 2 * l * c * ∑ k ∈ range m, h k * S k + l ^ 2 * ∑ k ∈ range m, (y k - y (k + 1)) ^ 2 / h k
        - 2 * l ^ 2 * c * ∑ k ∈ range m, (y k - y (k + 1)) + l ^ 2 * c ^ 2 * ∑ k ∈ range m, h k := by
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have := hh k (mem_range.1 hk)
  field_simp
  ring

/-- A sum of squares replaces the Cauchy-Schwarz step: `l` is a free multiplier. -/
lemma energy_ge (m : ℕ) (l N : ℝ) (hS : ∑ i ∈ range (m + 1), a i = 0)
    (hU : ∑ i ∈ range (m + 1), a i * t i = 0) (hN : ∑ i ∈ range (m + 1), a i * y i = N)
    (hh : ∀ k < m, 0 < t (k + 1) - t k) (hH : 0 < t m - t 0) :
    2 * l * N - l ^ 2 * (∑ k ∈ range m, (y k - y (k + 1)) ^ 2 / (t (k + 1) - t k)
        - (y 0 - y m) ^ 2 / (t m - t 0))
      ≤ -∑ j ∈ range (m + 1), ∑ i ∈ range j, a i * a j * (t j - t i) := by
  have hR := en_R a t m
  have hQ := en_Q a t m
  have hP := en_N a y m
  rw [hS, hU] at hR
  rw [hS, zero_mul] at hQ
  rw [hS, hN, zero_mul, sub_zero] at hP
  rw [mul_zero, sub_zero] at hR
  set c := (y 0 - y m) / (t m - t 0) with hc
  have t1 : ∑ k ∈ range m, (y k - y (k + 1)) = y 0 - y m := sum_range_sub' y m
  have t2 : ∑ k ∈ range m, (t (k + 1) - t k) = t m - t 0 := sum_range_sub t m
  have sq0 : 0 ≤ ∑ k ∈ range m, (t (k + 1) - t k) *
      (∑ i ∈ range (k + 1), a i - l * ((y k - y (k + 1)) / (t (k + 1) - t k) - c)) ^ 2 :=
    sum_nonneg fun k hk => mul_nonneg (hh k (mem_range.1 hk)).le (sq_nonneg _)
  rw [en_ex m l c _ y _ fun k hk => (hh k hk).ne', hR, hP, t1, t2] at sq0
  have hc2 : (y 0 - y m) ^ 2 / (t m - t 0) = 2 * c * (y 0 - y m) - c ^ 2 * (t m - t 0) := by
    rw [hc]; have := hH.ne'; field_simp; ring
  rw [hc2]
  nlinarith

end energy

/-! ## The cyclic correction -/

/-- A linear functional that is positive on every `v i`. -/
noncomputable def X (v : ℕ → ℝ × ℝ) (n k : ℕ) : ℝ := cross (v 0 - v (n - 1)) (V v n k)

/-- The matching second coordinate over the first. -/
noncomputable def tt (v : ℕ → ℝ × ℝ) (n k : ℕ) : ℝ :=
  -((v 0 - v (n - 1)).1 * (V v n k).1 + (v 0 - v (n - 1)).2 * (V v n k).2)
    / ((v 0 - v (n - 1)).1 ^ 2 + (v 0 - v (n - 1)).2 ^ 2) / X v n k

lemma X_add {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 0 < n) (k : ℕ) : X v n (k + n) = -X v n k := by
  unfold X; rw [V_add hn, cross_neg_right]

lemma X_pos {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 2 ≤ n) (hv : CCW v n) {i : ℕ} (hi : i < n) : 0 < X v n i := by
  have e : X v n i = cross (v 0) (v i) + cross (v i) (v (n - 1)) := by
    unfold X; rw [V_lt hi]; simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [cross_self, zero_add]; exact hv _ _ (by omega) (by omega)
  · rcases (show i ≤ n - 1 by omega).lt_or_eq with h | h
    · exact add_pos (hv _ _ h0 hi) (hv _ _ h (by omega))
    · rw [h, cross_self, add_zero]; exact hv _ _ (by omega) (by omega)

lemma p_ne {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 2 ≤ n) (hv : CCW v n) :
    (v 0 - v (n - 1)).1 ^ 2 + (v 0 - v (n - 1)).2 ^ 2 ≠ 0 := by
  intro h
  have h0 := X_pos hn hv (i := 0) (by omega)
  have a1 : (v 0 - v (n - 1)).1 = 0 := by nlinarith [sq_nonneg (v 0 - v (n - 1)).1, sq_nonneg (v 0 - v (n - 1)).2]
  have a2 : (v 0 - v (n - 1)).2 = 0 := by nlinarith [sq_nonneg (v 0 - v (n - 1)).1, sq_nonneg (v 0 - v (n - 1)).2]
  unfold X cross at h0
  rw [a1, a2] at h0
  simp at h0

lemma cross_eq_tt {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 2 ≤ n) (hv : CCW v n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    cross (v i) (v j) = X v n i * X v n j * (tt v n j - tt v n i) := by
  have h1 := (X_pos hn hv hi).ne'
  have h2 := (X_pos hn hv hj).ne'
  have hp := p_ne hn hv
  have e : X v n i * X v n j * (tt v n j - tt v n i)
      = X v n i * (X v n j * tt v n j) - X v n j * (X v n i * tt v n i) := by ring
  have f : ∀ k, X v n k ≠ 0 → X v n k * tt v n k
      = -((v 0 - v (n - 1)).1 * (V v n k).1 + (v 0 - v (n - 1)).2 * (V v n k).2)
        / ((v 0 - v (n - 1)).1 ^ 2 + (v 0 - v (n - 1)).2 ^ 2) := by
    intro k hk; unfold tt; field_simp
  rw [e, f i h1, f j h2]
  unfold X
  rw [V_lt hi, V_lt hj]
  field_simp
  simp only [cross]
  ring

lemma X_plucker (v : ℕ → ℝ × ℝ) (n k : ℕ) :
    X v n (k + 2) * W v n k 1 + X v n k * W v n (k + 1) 1 = X v n (k + 1) * W v n k 2 := by
  unfold X W cross; ring

/-- One term of the correction, uniform in the interior and wrap-around cases. -/
lemma term_eq {s s' x x' d : ℝ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hx : x ≠ 0) (hx' : x' ≠ 0) (hd : d ≠ 0) :
    (s / x - s' / x') ^ 2 / (d / (x * x')) = x' / (x * d) + x / (x' * d) - 2 * (s * s') / d := by
  field_simp
  linear_combination x' ^ 2 * hs + x ^ 2 * hs'

lemma sext_sq {s : ℕ → ℝ} {n : ℕ} (hs : ∀ i < n, s i = 1 ∨ s i = -1) {k : ℕ} (hk : k < 2 * n) :
    sext s n k = 1 ∨ sext s n k = -1 := by
  unfold sext
  split_ifs with h
  · exact hs k h
  · rcases hs (k - n) (by omega) with h | h <;> simp [h]

lemma W_one_all {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 0 < n) (h1 : ∀ i < n, 1 ≤ W v n i 1) (i : ℕ) : 1 ≤ W v n i 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < n
    · exact h1 i h
    · have := ih (i - n) (by omega)
      rwa [← W_add hn, Nat.sub_add_cancel (by omega)] at this

lemma X_ne {v : ℕ → ℝ × ℝ} {n : ℕ} (hn : 2 ≤ n) (hv : CCW v n) (i : ℕ) : X v n i ≠ 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < n
    · exact (X_pos hn hv h).ne'
    · have := ih (i - n) (by omega)
      rwa [← neg_ne_zero, ← X_add (by omega), Nat.sub_add_cancel (by omega)] at this

/-- The correction term of the energy, summed cyclically and bounded. -/
lemma corr_le {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n)
    (hs : ∀ i < n, s i = 1 ∨ s i = -1) (h1 : ∀ i, 1 ≤ W v n i 1) :
    ∑ k ∈ range n, (X v n (k + 1) / (X v n k * W v n k 1) + X v n k / (X v n (k + 1) * W v n k 1)
        - 2 * (sext s n k * sext s n (k + 1)) / W v n k 1)
      ≤ ∑ k ∈ range n, W v n k 2 + 2 * ∑ k ∈ range n, W v n k 1 - 4 * bcount s n := by
  have hn0 : 0 < n := by omega
  have xn := X_ne (by omega) hv
  have wp := fun i => zero_lt_one.trans_le (h1 i)
  have sh : ∑ k ∈ range n, X v n (k + 1) / (X v n k * W v n k 1)
      = ∑ k ∈ range n, X v n (k + 2) / (X v n (k + 1) * W v n (k + 1) 1) := by
    rw [← sum_shift_one (f := fun k => X v n (k + 1) / (X v n k * W v n k 1))]
    have e1 := X_add (v := v) hn0 0
    have e2 := X_add (v := v) hn0 1
    have e3 := W_add (v := v) hn0 1 0
    rw [zero_add] at e1 e3
    rw [add_comm 1 n] at e2
    simp only [e1, e2, e3, zero_add, neg_mul, neg_div_neg_eq]
  have hb : (bcount s n : ℝ) = ∑ k ∈ range n, if sext s n k = sext s n (k + 1) then (1 : ℝ) else 0 := by
    unfold bcount; rw [card_filter]; push_cast; rfl
  rw [sum_sub_distrib, sum_add_distrib, sh, hb, mul_sum, mul_sum]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  have q : X v n (k + 2) / (X v n (k + 1) * W v n (k + 1) 1) + X v n k / (X v n (k + 1) * W v n k 1)
      = W v n k 2 / (W v n k 1 * W v n (k + 1) 1) := by
    have h0 := xn (k + 1)
    have h2 := (wp k).ne'
    have h3 := (wp (k + 1)).ne'
    field_simp
    linear_combination X_plucker v n k
  have q1 : W v n k 2 / (W v n k 1 * W v n (k + 1) 1) ≤ W v n k 2 :=
    div_le_self (W_pos hv (by omega) (by omega) k).le (one_le_mul_of_one_le_of_one_le (h1 _) (h1 _))
  have q2 : -(2 * (sext s n k * sext s n (k + 1)) / W v n k 1)
      ≤ 2 * W v n k 1 - 4 * (if sext s n k = sext s n (k + 1) then (1 : ℝ) else 0) := by
    have hw := wp k
    have hw1 := h1 k
    have hd : 1 / W v n k 1 * W v n k 1 = 1 := by field_simp
    have hdp : 0 < 1 / W v n k 1 := by positivity
    rw [mul_div_assoc, show ∀ p : ℝ, p / W v n k 1 = p * (1 / W v n k 1) by intro p; ring]
    set d := 1 / W v n k 1
    have hd1 : d ≤ 1 := by nlinarith
    rcases sext_sq hs (k := k) (by omega) with a | a <;>
      rcases sext_sq hs (k := k + 1) (by omega) with b | b <;> rw [a, b] <;> norm_num <;>
      nlinarith [sq_nonneg (W v n k 1 - 1), sq_nonneg (d - 1)]
  linarith

lemma closed_X {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (h : ∑ i ∈ range n, s i • v i = 0) (a b : ℝ) :
    ∑ i ∈ range n, s i * (a * (v i).1 + b * (v i).2) = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have : ∑ i ∈ range n, s i * (a * (v i).1 + b * (v i).2)
      = a * ∑ i ∈ range n, s i * (v i).1 + b * ∑ i ∈ range n, s i * (v i).2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, h1, h2]; ring

lemma areaE_ge {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (h1 : ∀ i, 1 ≤ W v n i 1) (l : ℝ) :
    2 * l * n - l ^ 2 * (∑ k ∈ range n, W v n k 2 + 2 * ∑ k ∈ range n, W v n k 1 - 4 * bcount s n)
      ≤ areaE v s n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : 2 ≤ m + 1 := by omega
  have xp := fun {i : ℕ} (hi : i < m + 1) => X_pos h2 hv hi
  have hsq : ∀ i < m + 1, s i ^ 2 = 1 := by
    intro i hi; rcases hs.1 i hi with h | h <;> simp [h]
  have ct := fun {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1) => cross_eq_tt h2 hv hi hj
  have hE : areaE v s (m + 1) = -∑ j ∈ range (m + 1), ∑ i ∈ range j,
      (s i * X v (m + 1) i) * (s j * X v (m + 1) j) * (tt v (m + 1) j - tt v (m + 1) i) := by
    rw [areaE, tri_sum (m + 1) (fun i j => s i * s j * cross (v i) (v j))]
    congr 1
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi hj
    rw [ct (hi.trans hj) hj]; ring
  have hS : ∑ i ∈ range (m + 1), s i * X v (m + 1) i = 0 := by
    rw [← closed_X hs.2 (-(v 0 - v (m + 1 - 1)).2) (v 0 - v (m + 1 - 1)).1]
    refine sum_congr rfl fun i hi => ?_
    rw [X, V_lt (mem_range.1 hi), cross]; ring
  have hU : ∑ i ∈ range (m + 1), s i * X v (m + 1) i * tt v (m + 1) i = 0 := by
    set P := (v 0 - v (m + 1 - 1)).1 ^ 2 + (v 0 - v (m + 1 - 1)).2 ^ 2 with hP
    rw [← closed_X hs.2 (-(v 0 - v (m + 1 - 1)).1 / P) (-(v 0 - v (m + 1 - 1)).2 / P)]
    refine sum_congr rfl fun i hi => ?_
    have := (xp (mem_range.1 hi)).ne'
    have hp : P ≠ 0 := p_ne h2 hv
    rw [tt, V_lt (mem_range.1 hi), ← hP]
    field_simp
    ring
  have hN : ∑ i ∈ range (m + 1), s i * X v (m + 1) i * (s i / X v (m + 1) i) = ((m + 1 : ℕ) : ℝ) := by
    have : ∀ i ∈ range (m + 1), s i * X v (m + 1) i * (s i / X v (m + 1) i) = 1 := by
      intro i hi
      have := (xp (mem_range.1 hi)).ne'
      rw [← hsq i (mem_range.1 hi)]; field_simp
    rw [sum_congr rfl this]; simp
  have gap : ∀ {i j : ℕ}, i < j → j < m + 1 → 0 < tt v (m + 1) j - tt v (m + 1) i := by
    intro i j hij hj
    have h := hv i j hij hj
    rw [ct (hij.trans hj) hj] at h
    exact (mul_pos_iff_of_pos_left (mul_pos (xp (hij.trans hj)) (xp hj))).1 h
  have en := energy_ge (fun i => s i * X v (m + 1) i) (tt v (m + 1)) (fun i => s i / X v (m + 1) i)
    m l _ hS hU hN (fun k hk => gap (by omega) (by omega)) (gap (by omega) (by omega))
  rw [← hE] at en
  refine le_trans ?_ en
  have wp := fun i => (zero_lt_one.trans_le (h1 i)).ne'
  have hC : ∑ k ∈ range m, (s k / X v (m + 1) k - s (k + 1) / X v (m + 1) (k + 1)) ^ 2
        / (tt v (m + 1) (k + 1) - tt v (m + 1) k)
      - (s 0 / X v (m + 1) 0 - s m / X v (m + 1) m) ^ 2 / (tt v (m + 1) m - tt v (m + 1) 0)
      = ∑ k ∈ range (m + 1), (X v (m + 1) (k + 1) / (X v (m + 1) k * W v (m + 1) k 1)
        + X v (m + 1) k / (X v (m + 1) (k + 1) * W v (m + 1) k 1)
        - 2 * (sext s (m + 1) k * sext s (m + 1) (k + 1)) / W v (m + 1) k 1) := by
    rw [sum_range_succ, sub_eq_add_neg]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hx := (xp (show k < m + 1 by omega)).ne'
      have hx' := (xp (show k + 1 < m + 1 by omega)).ne'
      have hw : W v (m + 1) k 1 = X v (m + 1) k * X v (m + 1) (k + 1) * (tt v (m + 1) (k + 1) - tt v (m + 1) k) := by
        rw [W, V_lt (by omega), V_lt (by omega), ct (by omega) (by omega)]
      have ht : tt v (m + 1) (k + 1) - tt v (m + 1) k = W v (m + 1) k 1 / (X v (m + 1) k * X v (m + 1) (k + 1)) := by
        rw [hw]; field_simp
      rw [ht, sext, sext, if_pos (by omega), if_pos (by omega),
        term_eq (hsq k (by omega)) (hsq (k + 1) (by omega)) hx hx' (wp k)]
    · have hx := (xp (show m < m + 1 by omega)).ne'
      have hx' := (xp (show 0 < m + 1 by omega)).ne'
      have hX : X v (m + 1) (m + 1) = -X v (m + 1) 0 := by simpa using X_add (v := v) (n := m + 1) (by omega) 0
      have hw : W v (m + 1) m 1 = X v (m + 1) 0 * X v (m + 1) m * (tt v (m + 1) m - tt v (m + 1) 0) := by
        have : V v (m + 1) (m + 1) = -v 0 := by
          simpa [V_lt (show 0 < m + 1 by omega)] using V_add (v := v) (n := m + 1) (by omega) 0
        rw [W, V_lt (by omega), this, cross_neg_right, ← cross_swap, ct (by omega) (by omega)]
      have ht : tt v (m + 1) m - tt v (m + 1) 0 = W v (m + 1) m 1 / (X v (m + 1) 0 * X v (m + 1) m) := by
        rw [hw]; field_simp
      have hs0 : (-s 0) ^ 2 = 1 := by rw [neg_sq]; exact hsq 0 (by omega)
      rw [ht, hX, sext, sext, if_pos (by omega), if_neg (by omega), Nat.sub_self,
        ← term_eq (hsq m (by omega)) hs0 hx (neg_ne_zero.2 hx') (wp m), neg_div_neg_eq, mul_neg, div_neg,
        div_neg, mul_comm (X v (m + 1) m)]
      congr 2
      ring
  rw [hC]
  have := mul_le_mul_of_nonneg_left (corr_le hn hv hs.1 h1) (sq_nonneg l)
  linarith

/-! ## The normalized theorem -/

lemma four_cos_sq (x : ℝ) : 4 * cos (x / 2) ^ 2 = 2 + 2 * cos x := by
  rw [cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ)]; ring

lemma cos_ge_half {n : ℕ} (hn : 3 ≤ n) : 1 / 2 ≤ cos (π / n) := by
  rw [← cos_pi_div_three]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  gcongr

/-- `least_ear` for `δ = 1` and every `n ≥ 3`, with part of the excess kept for the equality case. -/
theorem ear_one {v : ℕ → ℝ × ℝ} {s : ℕ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (h1 : ∀ i < n, 1 ≤ W v n i 1) :
    n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2
      + (∑ i ∈ range n, W v n i 1 - n) / 4 + (∑ i ∈ range n, W v n i 2 - n * r n 2) / 4
      ≤ areaA v n + areaE v s n := by
  have h1' := W_one_all (by omega) h1
  have hA := area_ge hn hv h1'
  have hc := cos_ge_half hn
  have hc1 := cos_lt_one_n (n := n) (by omega)
  have hE := areaE_ge hn hv hs h1' (1 / (2 + 2 * cos (π / n)))
  have hL : 0 ≤ ∑ i ∈ range n, W v n i 1 - n := by
    have := (am_main v n hv h1' 1 le_rfl (by omega)).1
    rw [r_one (by omega)] at this; linarith
  have hT := sub_nonneg.2 (am_main v n hv h1' 2 (by omega) (by omega)).1
  have hr := r_two (n := n) (by omega)
  have hs2 : sin (π / n) ^ 2 = (1 - cos (π / n)) * (1 + cos (π / n)) := by
    linear_combination sin_sq_add_cos_sq (π / n)
  have hB : 4 * cos (π / n / 2) ^ 2 = 2 + 2 * cos (π / n) := four_cos_sq _
  rw [hr] at hT ⊢
  rw [hs2, hB]
  set c := cos (π / n)
  set b : ℝ := (bcount s n : ℝ)
  set L1 := ∑ i ∈ range n, W v n i 1
  set L2 := ∑ i ∈ range n, W v n i 2
  have e1 : (n : ℝ) / ((1 - c) * (1 + c)) = n / (1 - c) / 2 + n * (1 / (2 + 2 * c)) := by
    have : 1 - c ≠ 0 := by linarith
    have : 1 + c ≠ 0 := by linarith
    field_simp; ring
  have e2 : 4 * b / (2 + 2 * c) ^ 2 = (1 / (2 + 2 * c)) ^ 2 * (4 * b) := by
    rw [one_div, inv_pow]; ring
  rw [e1, e2]
  have hl0 : 0 < 1 / (2 + 2 * c) := by positivity
  have hl : 1 / (2 + 2 * c) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl1 : 1 / (2 + 2 * c) * (2 + 2 * c) = 1 := by field_simp
  set l := 1 / (2 + 2 * c)
  have hl2 : l ^ 2 ≤ 1 / 9 := by nlinarith
  have e3 : l ^ 2 * (n * (2 + 2 * c)) = l * n := by linear_combination (l * n) * hl1
  nlinarith [mul_nonneg (sub_nonneg.2 hl2) hL, mul_nonneg (sub_nonneg.2 hl2) hT]

end GaleOdd.Pf
