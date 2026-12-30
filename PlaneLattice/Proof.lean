import PlaneLattice.Statement

/-!
Proofs of the theorems pinned in `PlaneLattice/Statement.lean`.

The count (`ball_count`, constant `81`). Take a short vector `v = pt a` of the lattice and divide `a` by the gcd of its two
coordinates: `v₀ = pt a₀` is a lattice vector, still of length at most `N`, with coprime coordinates. For a lattice point
`w = pt m` put `f m = a₀.1 * m.2 - a₀.2 * m.1`, a Gaussian integer. Then `gram v₀ w = |f m|² κ`, and `gram ≤` product of the squared
lengths, so the values `f m` on the ball have pairwise distance at most `2 N |v₀| / √κ`: at most `9 N² |v₀|² / κ` values.
Two points with the same value differ by `t v₀` with `t` a Gaussian integer, `|t| ≤ 2 N / |v₀|`: at most `9 N² / |v₀|²` points.
The product is `81 N⁴ / κ`. No shortest vector, no reduced basis and no measure is used.
-/
namespace PlaneLattice.Proof
open PlaneLattice GaussianInt

/-! ### Algebra of `sq` and `gram` -/

/-- The `2 × 2` minors of the pair `u, v`. -/
def minor (u v : Fin 3 → ℂ) (i j : Fin 3) : ℂ := u i * v j - u j * v i

/-- Lagrange's identity: the Gram determinant is the sum of the squared absolute values of the three minors. -/
theorem gram_eq_minors (u v : Fin 3 → ℂ) :
    gram u v = Complex.normSq (minor u v 0 1) + Complex.normSq (minor u v 0 2) + Complex.normSq (minor u v 1 2) := by
  simp only [gram, sq, herm, minor, Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem gram_add_smul (b₁ b₂ : Fin 3 → ℂ) (k : GaussianInt) :
    gram b₁ (fun i => b₂ i + GaussianInt.toComplex k * b₁ i) = gram b₁ b₂ := by
  have h : ∀ i j, minor b₁ (fun i => b₂ i + GaussianInt.toComplex k * b₁ i) i j = minor b₁ b₂ i j := by
    intro i j; simp only [minor]; ring
  simp only [gram_eq_minors, h]

theorem gram_swap (b₁ b₂ : Fin 3 → ℂ) : gram b₂ b₁ = gram b₁ b₂ := by
  have h : ∀ i j, minor b₂ b₁ i j = -minor b₁ b₂ i j := by
    intro i j; simp only [minor]; ring
  simp only [gram_eq_minors, h, Complex.normSq_neg]

theorem gram_nonneg (b₁ b₂ : Fin 3 → ℂ) : 0 ≤ gram b₁ b₂ := by
  rw [gram_eq_minors]
  have h := Complex.normSq_nonneg
  linarith [h (minor b₁ b₂ 0 1), h (minor b₁ b₂ 0 2), h (minor b₁ b₂ 1 2)]

theorem minor_eq_zero_of_gram {u v : Fin 3 → ℂ} (h : gram u v = 0) (i j : Fin 3) : minor u v i j = 0 := by
  rw [gram_eq_minors] at h
  have p := Complex.normSq_nonneg
  have h1 : minor u v 0 1 = 0 := Complex.normSq_eq_zero.1 (by
    linarith [p (minor u v 0 1), p (minor u v 0 2), p (minor u v 1 2)])
  have h2 : minor u v 0 2 = 0 := Complex.normSq_eq_zero.1 (by
    linarith [p (minor u v 0 1), p (minor u v 0 2), p (minor u v 1 2)])
  have h3 : minor u v 1 2 = 0 := Complex.normSq_eq_zero.1 (by
    linarith [p (minor u v 0 1), p (minor u v 0 2), p (minor u v 1 2)])
  simp only [minor] at h1 h2 h3 ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · exact h1
  · exact h2
  · linear_combination -h1
  · ring
  · exact h3
  · linear_combination -h2
  · linear_combination -h3
  · ring

theorem gram_pos_iff (b₁ b₂ : Fin 3 → ℂ) :
    0 < gram b₁ b₂ ↔ ∀ x y : ℂ, (∀ i, x * b₁ i + y * b₂ i = 0) → x = 0 ∧ y = 0 := by
  constructor
  · intro h x y hxy
    have hx : ∀ i j, x * minor b₁ b₂ i j = 0 := by
      intro i j; simp only [minor]; linear_combination b₂ j * hxy i - b₂ i * hxy j
    have hy : ∀ i j, y * minor b₁ b₂ i j = 0 := by
      intro i j; simp only [minor]; linear_combination b₁ i * hxy j - b₁ j * hxy i
    by_contra hne
    have hz : ∀ i j, minor b₁ b₂ i j = 0 := by
      intro i j
      by_contra hm
      exact hne ⟨(mul_eq_zero.1 (hx i j)).resolve_right hm, (mul_eq_zero.1 (hy i j)).resolve_right hm⟩
    rw [gram_eq_minors, hz, hz, hz] at h
    simp at h
  · intro h
    refine lt_of_le_of_ne (gram_nonneg b₁ b₂) (fun h0 => ?_)
    have hz := minor_eq_zero_of_gram h0.symm
    have hb : ∀ k, b₁ k = 0 := by
      intro k
      have := (h (b₂ k) (-b₁ k) (fun i => by
        have := hz i k; simp only [minor] at this; linear_combination this)).2
      simpa using this
    have := (h 1 0 (fun i => by rw [hb i]; ring)).1
    exact one_ne_zero this

theorem sq_nonneg' (u : Fin 3 → ℂ) : 0 ≤ sq u := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem gram_le (u v : Fin 3 → ℂ) : gram u v ≤ sq u * sq v := by
  have := Complex.normSq_nonneg (herm u v)
  simp only [gram]; linarith

/-- `|x - y|² ≤ 4 N²` for `x, y` in the ball of radius `N` about `c`. -/
theorem sq_sub_le (x y c : Fin 3 → ℂ) (N : ℝ) (hx : sq (fun i => x i - c i) ≤ N ^ 2)
    (hy : sq (fun i => y i - c i) ≤ N ^ 2) : sq (fun i => x i - y i) ≤ 4 * N ^ 2 := by
  have key : ∀ p q : ℂ, Complex.normSq (p - q) ≤ 2 * Complex.normSq p + 2 * Complex.normSq q := by
    intro p q
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg (p.re + q.re), sq_nonneg (p.im + q.im)]
  have h : ∀ i, Complex.normSq (x i - y i) ≤ 2 * Complex.normSq (x i - c i) + 2 * Complex.normSq (y i - c i) := by
    intro i
    have := key (x i - c i) (y i - c i)
    rwa [sub_sub_sub_cancel_right] at this
  simp only [sq, Fin.sum_univ_three] at hx hy ⊢
  linarith [h 0, h 1, h 2]

/-! ### Lattice points -/

/-- The determinant of two coordinate pairs. -/
def det (m m' : GaussianInt × GaussianInt) : GaussianInt := m.1 * m'.2 - m.2 * m'.1

theorem pt_sub (b₁ b₂ : Fin 3 → ℂ) (m m' : GaussianInt × GaussianInt) :
    (fun i => pt b₁ b₂ m i - pt b₁ b₂ m' i) = pt b₁ b₂ (m - m') := by
  funext i; simp only [pt, Prod.fst_sub, Prod.snd_sub, map_sub]; ring

/-- A pair of lattice vectors spans `|det|²` times the covolume. -/
theorem gram_pt (b₁ b₂ : Fin 3 → ℂ) (m m' : GaussianInt × GaussianInt) :
    gram (pt b₁ b₂ m) (pt b₁ b₂ m') = Complex.normSq (toComplex (det m m')) * gram b₁ b₂ := by
  have h : ∀ i j, minor (pt b₁ b₂ m) (pt b₁ b₂ m') i j = toComplex (det m m') * minor b₁ b₂ i j := by
    intro i j; simp only [minor, pt, det, map_sub, map_mul]; ring
  simp only [gram_eq_minors, h, Complex.normSq_mul]; ring

theorem one_le_normSq {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ Complex.normSq (toComplex z) := by
  rw [← intCast_real_norm]
  exact_mod_cast GaussianInt.norm_pos.2 hz

/-- The covolume does not depend on the `ℤ[i]`-basis: any change of basis (determinant a unit) keeps it. -/
theorem gram_basis_change (b₁ b₂ : Fin 3 → ℂ) (m m' : GaussianInt × GaussianInt) (h : IsUnit (det m m')) :
    gram (pt b₁ b₂ m) (pt b₁ b₂ m') = gram b₁ b₂ := by
  obtain ⟨w, hw⟩ := h.exists_right_inv
  have h1 : Complex.normSq (toComplex (det m m')) * Complex.normSq (toComplex w) = 1 := by
    rw [← Complex.normSq_mul, ← map_mul, hw]; simp
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h2 := one_le_normSq h.ne_zero
  have h3 := one_le_normSq hw0
  have h4 : Complex.normSq (toComplex (det m m')) = 1 := by nlinarith
  rw [gram_pt, h4, one_mul]

/-- With two independent vectors of length at most `N`, the covolume is at most `N⁴`. -/
theorem gram_le_of_twoShort {b₁ b₂ : Fin 3 → ℂ} {N : ℝ} (hs : TwoShort b₁ b₂ N) : gram b₁ b₂ ≤ N ^ 4 := by
  obtain ⟨m, m', h0, h1, h2⟩ := hs
  have hd : det m m' ≠ 0 := by
    intro h; apply h0; rw [gram_pt, h]; simp
  have h3 := one_le_normSq hd
  have h4 := gram_le (pt b₁ b₂ m) (pt b₁ b₂ m')
  rw [gram_pt] at h4
  have h5 := mul_le_mul h1 h2 (sq_nonneg' _) (by positivity)
  nlinarith [gram_nonneg b₁ b₂]

/-- `TwoShort` already forces the basis to be independent. -/
theorem gram_pos_of_twoShort {b₁ b₂ : Fin 3 → ℂ} {N : ℝ} (hs : TwoShort b₁ b₂ N) : 0 < gram b₁ b₂ := by
  obtain ⟨m, m', h0, _, _⟩ := hs
  refine lt_of_le_of_ne (gram_nonneg b₁ b₂) (fun h => h0 ?_)
  rw [gram_pt, ← h, mul_zero]

/-! ### Counting Gaussian integers -/

theorem int_card (T : Finset ℤ) (D : ℝ) (hD : 0 ≤ D) (h : ∀ x ∈ T, ∀ y ∈ T, (x : ℝ) - y ≤ D) :
    (T.card : ℝ) ≤ D + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hsub : T ⊆ Finset.Icc (T.min' hne) (T.max' hne) := fun x hx =>
    Finset.mem_Icc.2 ⟨T.min'_le x hx, T.le_max' x hx⟩
  have h1 := Finset.card_le_card hsub
  have h2 : T.min' hne ≤ T.max' hne + 1 := by
    have := T.min'_le _ (T.max'_mem hne); linarith
  have h3 := Int.card_Icc_of_le _ _ h2
  have h4 := h _ (T.max'_mem hne) _ (T.min'_mem hne)
  have h5 : ((Finset.Icc (T.min' hne) (T.max' hne)).card : ℝ) = T.max' hne + 1 - T.min' hne := by exact_mod_cast h3
  have h6 : (T.card : ℝ) ≤ ((Finset.Icc (T.min' hne) (T.max' hne)).card : ℝ) := by exact_mod_cast h1
  linarith

/-- Gaussian integers at pairwise distance at most `2 √B`, `B ≥ 1`: at most `9 B` of them. -/
theorem gauss_card (S : Finset GaussianInt) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ S, Complex.normSq (toComplex (x - y)) ≤ 4 * B) : (S.card : ℝ) ≤ 9 * B := by
  classical
  have hs : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB
  have hs2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hre : ((S.image (fun z => z.re)).card : ℝ) ≤ 2 * Real.sqrt B + 1 := by
    refine int_card _ _ (by positivity) ?_
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h x hx y hy
    rw [Complex.normSq_apply, ← intCast_re, ← intCast_im, Zsqrtd.re_sub, Zsqrtd.im_sub] at this
    push_cast at this
    exact le_of_sq_le_sq (by nlinarith [mul_self_nonneg ((x.im : ℝ) - y.im)]) (by positivity)
  have him : ((S.image (fun z => z.im)).card : ℝ) ≤ 2 * Real.sqrt B + 1 := by
    refine int_card _ _ (by positivity) ?_
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h x hx y hy
    rw [Complex.normSq_apply, ← intCast_re, ← intCast_im, Zsqrtd.re_sub, Zsqrtd.im_sub] at this
    push_cast at this
    exact le_of_sq_le_sq (by nlinarith [mul_self_nonneg ((x.re : ℝ) - y.re)]) (by positivity)
  have hc : S.card ≤ ((S.image (fun z => z.re)) ×ˢ (S.image (fun z => z.im))).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.re, z.im)) ?_ ?_
    · intro z hz
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Zsqrtd.ext hxy.1 hxy.2
  rw [Finset.card_product] at hc
  have hc' : (S.card : ℝ) ≤ ((S.image (fun z => z.re)).card : ℝ) * ((S.image (fun z => z.im)).card : ℝ) := by
    exact_mod_cast hc
  have := mul_le_mul hre him (by positivity) (by positivity)
  nlinarith

theorem gauss_finite (z₀ : GaussianInt) (B : ℝ) :
    {z : GaussianInt | Complex.normSq (toComplex (z - z₀)) ≤ B}.Finite := by
  set K : ℤ := ⌈Real.sqrt B⌉ with hK
  have hf : Set.Finite ((Set.Icc (z₀.re - K) (z₀.re + K)) ×ˢ (Set.Icc (z₀.im - K) (z₀.im + K))) :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine Set.Finite.of_injOn (f := fun z : GaussianInt => (z.re, z.im)) ?_ ?_ hf
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rw [Complex.normSq_apply, ← intCast_re, ← intCast_im, Zsqrtd.re_sub, Zsqrtd.im_sub] at hz
    have h1 : |(((z.re - z₀.re : ℤ)) : ℝ)| ≤ Real.sqrt B :=
      Real.abs_le_sqrt (by nlinarith [mul_self_nonneg (((z.im - z₀.im : ℤ)) : ℝ)])
    have h2 : |(((z.im - z₀.im : ℤ)) : ℝ)| ≤ Real.sqrt B :=
      Real.abs_le_sqrt (by nlinarith [mul_self_nonneg (((z.re - z₀.re : ℤ)) : ℝ)])
    have h3 : |z.re - z₀.re| ≤ K := by exact_mod_cast h1.trans (Int.le_ceil _)
    have h4 : |z.im - z₀.im| ≤ K := by exact_mod_cast h2.trans (Int.le_ceil _)
    rw [abs_le] at h3 h4
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Zsqrtd.ext hxy.1 hxy.2

theorem ballPts_finite (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ) (h : 0 < gram b₁ b₂) : (ballPts b₁ b₂ c N).Finite := by
  rcases (ballPts b₁ b₂ c N).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
  · rw [h0]; exact Set.finite_empty
  refine ((gauss_finite m₀.1 (sq b₂ * (4 * N ^ 2) / gram b₁ b₂)).prod
    (gauss_finite m₀.2 (sq b₁ * (4 * N ^ 2) / gram b₁ b₂))).subset ?_
  intro m hm
  have hd : sq (pt b₁ b₂ (m - m₀)) ≤ 4 * N ^ 2 := by
    rw [← pt_sub]; exact sq_sub_le _ _ c N hm hm₀
  have e1 : pt b₁ b₂ (1, 0) = b₁ := by funext i; simp [pt]
  have e2 : pt b₁ b₂ (0, 1) = b₂ := by funext i; simp [pt]
  have g1 := (gram_le (pt b₁ b₂ (0, 1)) (pt b₁ b₂ (m - m₀))).trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg' _))
  have g2 := (gram_le (pt b₁ b₂ (1, 0)) (pt b₁ b₂ (m - m₀))).trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg' _))
  rw [gram_pt, e2] at g1
  rw [gram_pt, e1] at g2
  have d1 : det (0, 1) (m - m₀) = -(m.1 - m₀.1) := by simp [det]
  have d2 : det (1, 0) (m - m₀) = m.2 - m₀.2 := by simp [det]
  rw [d1, map_neg, Complex.normSq_neg] at g1
  rw [d2] at g2
  exact ⟨(le_div_iff₀ h).2 g1, (le_div_iff₀ h).2 g2⟩

/-! ### The count -/

/-- Dividing by the gcd: a nonzero coordinate pair is a Gaussian integer times a pair with a Bézout relation. -/
theorem exists_primitive (a : GaussianInt × GaussianInt) (ha : a ≠ 0) :
    ∃ (g p q : GaussianInt) (a₀ : GaussianInt × GaussianInt), g ≠ 0 ∧ a.1 = g * a₀.1 ∧ a.2 = g * a₀.2 ∧
      p * a₀.1 + q * a₀.2 = 1 := by
  classical
  have hg : EuclideanDomain.gcd a.1 a.2 ≠ 0 := by
    intro h; apply ha
    obtain ⟨h1, h2⟩ := EuclideanDomain.gcd_eq_zero_iff.1 h
    exact Prod.ext h1 h2
  obtain ⟨x, hx⟩ := EuclideanDomain.gcd_dvd_left a.1 a.2
  obtain ⟨y, hy⟩ := EuclideanDomain.gcd_dvd_right a.1 a.2
  have hb := EuclideanDomain.gcd_eq_gcd_ab a.1 a.2
  refine ⟨_, EuclideanDomain.gcdA a.1 a.2, EuclideanDomain.gcdB a.1 a.2, (x, y), hg, hx, hy, ?_⟩
  apply mul_left_cancel₀ hg
  linear_combination -hb - EuclideanDomain.gcdA a.1 a.2 * hx - EuclideanDomain.gcdB a.1 a.2 * hy

/-- The count with its constant. -/
theorem ball_count_81 (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ) (h : 0 < gram b₁ b₂) (hs : TwoShort b₁ b₂ N) :
    ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ 81 * N ^ 4 / gram b₁ b₂ := by
  classical
  obtain ⟨a, a', h0, h1, h2⟩ := hs
  have ha : a ≠ 0 := by
    rintro rfl; apply h0; rw [gram_pt]; simp [det]
  obtain ⟨g, p, q, a₀, hg, hg1, hg2, hpq⟩ := exists_primitive a ha
  -- the primitive vector `v₀ = pt a₀`
  have hdet : det a a' = g * det a₀ a' := by simp only [det, hg1, hg2]; ring
  have hd0 : det a₀ a' ≠ 0 := by
    intro hz; apply h0; rw [gram_pt, hdet, hz]; simp
  have hsq : ∀ (t : GaussianInt) (m : GaussianInt × GaussianInt),
      sq (pt b₁ b₂ (t * m.1, t * m.2)) = Complex.normSq (toComplex t) * sq (pt b₁ b₂ m) := by
    intro t m
    have : ∀ i, pt b₁ b₂ (t * m.1, t * m.2) i = toComplex t * pt b₁ b₂ m i := by
      intro i; simp only [pt, map_mul]; ring
    simp only [sq, this, Complex.normSq_mul, Finset.mul_sum]
  set P := sq (pt b₁ b₂ a₀) with hP
  set κ := gram b₁ b₂ with hκ
  have hPN : P ≤ N ^ 2 := by
    have e : a = (g * a₀.1, g * a₀.2) := Prod.ext hg1 hg2
    rw [e, hsq] at h1
    nlinarith [one_le_normSq hg, sq_nonneg' (pt b₁ b₂ a₀)]
  have hκP : κ ≤ P * N ^ 2 := by
    have e1 := gram_le (pt b₁ b₂ a₀) (pt b₁ b₂ a')
    rw [gram_pt] at e1
    have e2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg' (pt b₁ b₂ a₀))
    nlinarith [one_le_normSq hd0]
  have hP0 : 0 < P := by
    refine lt_of_le_of_ne (sq_nonneg' _) (fun e => ?_)
    rw [← e] at hκP; linarith
  -- the finite set of points and the two counts
  have hfin := ballPts_finite b₁ b₂ c N h
  set S := hfin.toFinset with hS
  have hmem : ∀ m ∈ S, ∀ m' ∈ S, sq (pt b₁ b₂ (m - m')) ≤ 4 * N ^ 2 := by
    intro m hm m' hm'
    rw [← pt_sub]
    exact sq_sub_le _ _ c N (hfin.mem_toFinset.1 hm) (hfin.mem_toFinset.1 hm')
  have hT : ((S.image (det a₀)).card : ℝ) ≤ 9 * (P * N ^ 2 / κ) := by
    refine gauss_card _ _ ((one_le_div h).2 hκP) ?_
    simp only [Finset.mem_image]
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
    have e : det a₀ m - det a₀ m' = det a₀ (m - m') := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
    have e1 := (gram_le (pt b₁ b₂ a₀) (pt b₁ b₂ (m - m'))).trans
      (mul_le_mul_of_nonneg_left (hmem m hm m' hm') (sq_nonneg' _))
    rw [gram_pt] at e1
    rw [e, ← mul_div_assoc, le_div_iff₀ h]
    linarith
  have hF : ∀ y ∈ S.image (det a₀), ((S.filter (fun m => det a₀ m = y)).card : ℝ) ≤ 9 * (N ^ 2 / P) := by
    intro y _
    -- on a fiber, a difference is a multiple `t` of `a₀`, with `t` read off by the Bézout relation
    have hdiff : ∀ m ∈ S.filter (fun m => det a₀ m = y), ∀ m' ∈ S.filter (fun m => det a₀ m = y),
        m - m' = (((p * m.1 + q * m.2) - (p * m'.1 + q * m'.2)) * a₀.1,
          ((p * m.1 + q * m.2) - (p * m'.1 + q * m'.2)) * a₀.2) := by
      intro m hm m' hm'
      have e1 := (Finset.mem_filter.1 hm).2
      have e2 := (Finset.mem_filter.1 hm').2
      simp only [det] at e1 e2
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        linear_combination (-(m.1 - m'.1)) * hpq - q * (e1 - e2)
      · simp only [Prod.snd_sub]
        linear_combination (-(m.2 - m'.2)) * hpq + p * (e1 - e2)
    have hinj : Set.InjOn (fun m : GaussianInt × GaussianInt => p * m.1 + q * m.2)
        (S.filter (fun m => det a₀ m = y) : Finset _) := by
      intro m hm m' hm' e
      have := hdiff m hm m' hm'
      simp only at e
      rw [e, sub_self, zero_mul, zero_mul] at this
      exact sub_eq_zero.1 this
    rw [← Finset.card_image_of_injOn hinj]
    refine gauss_card _ _ ((one_le_div hP0).2 hPN) ?_
    intro x hx x' hx'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hx'
    have e := hmem m (Finset.mem_filter.1 hm).1 m' (Finset.mem_filter.1 hm').1
    rw [hdiff m hm m' hm', hsq] at e
    rw [← mul_div_assoc, le_div_iff₀ hP0]
    exact e
  have hsum : (S.card : ℝ) ≤ ((S.image (det a₀)).card : ℝ) * (9 * (N ^ 2 / P)) := by
    rw [Finset.card_eq_sum_card_image (det a₀) S, Nat.cast_sum]
    refine (Finset.sum_le_sum hF).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hN : 0 ≤ 9 * (N ^ 2 / P) := by positivity
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (S.card : ℝ) ≤ 9 * (P * N ^ 2 / κ) * (9 * (N ^ 2 / P)) := hsum.trans (mul_le_mul_of_nonneg_right hT hN)
    _ = 81 * N ^ 4 / κ := by field_simp; ring

theorem ball_count : ∃ C : ℝ, 0 < C ∧ ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 0 < gram b₁ b₂ → TwoShort b₁ b₂ N →
    ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂ :=
  ⟨81, by norm_num, ball_count_81⟩

/-! ### The standard lattice -/

theorem gram_std : gram ![1, 0, 0] ![0, 1, 0] = 1 := by
  simp [gram, sq, herm, Fin.sum_univ_three]

theorem hypotheses_satisfiable (N : ℝ) (hN : 1 ≤ N) :
    0 < gram ![1, 0, 0] ![0, 1, 0] ∧ TwoShort ![1, 0, 0] ![0, 1, 0] N := by
  have h : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  refine ⟨by rw [gram_std]; norm_num, (1, 0), (0, 1), ?_, ?_, ?_⟩
  · rw [gram_pt, gram_std]; simp [det]
  · simpa [sq, pt, Fin.sum_univ_three] using h
  · simpa [sq, pt, Fin.sum_univ_three] using h

/-- The coordinate pairs with all four integer coordinates in `{0, …, n - 1}`. -/
def cube (n : ℕ) : Finset (GaussianInt × GaussianInt) :=
  ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)).map
    ⟨fun x => (⟨x.1.1, x.1.2⟩, ⟨x.2.1, x.2.2⟩), by
      rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
      simp only [Prod.mk.injEq, Zsqrtd.mk.injEq, Nat.cast_inj] at h
      simp only [Prod.mk.injEq]
      exact h⟩

theorem card_cube (n : ℕ) : (cube n).card = n ^ 4 := by
  simp only [cube, Finset.card_map, Finset.card_product, Finset.card_range]; ring

theorem mem_cube {n : ℕ} {m : GaussianInt × GaussianInt} (h : m ∈ cube n) :
    ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ m = (⟨a, b⟩, ⟨c, d⟩) := by
  simp only [cube, Finset.mem_map, Finset.mem_product, Finset.mem_range] at h
  obtain ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := h
  exact ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩

/-- The count from below, for every `N ≥ 0`. -/
theorem ball_count_lower' (N : ℝ) (hN : 0 ≤ N) :
    N ^ 4 / 16 ≤ ((ballPts ![1, 0, 0] ![0, 1, 0] 0 N).ncard : ℝ) := by
  set k := ⌊N / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ N / 2 := Nat.floor_le (by linarith)
  have hk2 : N / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub : ((cube (k + 1) : Finset _) : Set (GaussianInt × GaussianInt)) ⊆ ballPts ![1, 0, 0] ![0, 1, 0] 0 N := by
    intro m hm
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := mem_cube (Finset.mem_coe.1 hm)
    have key : ∀ x : ℕ, x < k + 1 → (x : ℝ) * x ≤ N ^ 2 / 4 := by
      intro x hx
      have h1 : (x : ℝ) ≤ N / 2 := le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hx) hk1
      have h2 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      nlinarith
    have := key a ha; have := key b hb; have := key c hc; have := key d hd
    simp only [ballPts, Set.mem_ofPred_eq, sq, pt, Fin.sum_univ_three, toComplex_def', Complex.normSq_apply]
    simp
    linarith
  have hfin := ballPts_finite ![1, 0, 0] ![0, 1, 0] 0 N (by rw [gram_std]; norm_num)
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, card_cube] at h1
  have h2 : ((k : ℝ) + 1) ^ 4 ≤ ((ballPts ![1, 0, 0] ![0, 1, 0] 0 N).ncard : ℝ) := by exact_mod_cast h1
  have h3 : (N / 2) ^ 4 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by linarith) hk2.le 4
  calc N ^ 4 / 16 = (N / 2) ^ 4 := by ring
    _ ≤ _ := h3.trans h2

theorem ball_count_lower (N : ℝ) (hN : 2 ≤ N) :
    N ^ 4 / 16 ≤ ((ballPts ![1, 0, 0] ![0, 1, 0] 0 N).ncard : ℝ) := ball_count_lower' N (by linarith)

end PlaneLattice.Proof
