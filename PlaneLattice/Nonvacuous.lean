import PlaneLattice.Proof

/-!
What each hypothesis, exponent and quantifier of the pinned theorems is for. Every statement here is proved; those that start
with `¬` refute a changed version of a pinned theorem. Names proved in `Proof.lean` are written `Proof.…`: a bare name would mean the
placeholder of the statement file.
-/
namespace PlaneLattice.Nonvacuous
open PlaneLattice GaussianInt PlaneLattice.Proof

/-- The standard basis of `ℤ[i]² × {0}`. -/
abbrev e₁ : Fin 3 → ℂ := ![1, 0, 0]
abbrev e₂ : Fin 3 → ℂ := ![0, 1, 0]

theorem gram_std_pos : 0 < gram e₁ e₂ := by rw [gram_std]; norm_num

/-! ### The exponent 4 -/

/-- `ball_count` fails with `N³`, `N²`, `N` or `1` for `N⁴`, already for the standard lattice with its own constant. -/
theorem exponent_sharp (k : ℕ) (hk : k < 4) :
    ¬ ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ((ballPts e₁ e₂ 0 N).ncard : ℝ) ≤ C * N ^ k / gram e₁ e₂ := by
  rintro ⟨C, h⟩
  have hC := abs_nonneg C
  have hN : (2 : ℝ) ≤ 16 * |C| + 2 := by linarith
  have h1 := (Proof.ball_count_lower _ hN).trans (h _ hN)
  rw [gram_std, div_one] at h1
  set N := 16 * |C| + 2 with hNd
  have h2 : N ^ k ≤ N ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : C * N ^ k ≤ |C| * N ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left h2 hC)
  have h4 : 0 < N ^ 3 := by positivity
  have h5 : N ^ 4 = N ^ 3 * (16 * |C| + 2) := by rw [← hNd]; ring
  nlinarith

/-- `ball_count` with a constant and the exponent lowered is false, in the shape of the pinned statement. -/
theorem ball_count_exponent_lowered (k : ℕ) (hk : k < 4) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 0 < gram b₁ b₂ → TwoShort b₁ b₂ N →
      ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ k / gram b₁ b₂ := by
  rintro ⟨C, _, h⟩
  exact exponent_sharp k hk ⟨C, fun N hN =>
    h _ _ 0 N gram_std_pos (Proof.hypotheses_satisfiable N (by linarith)).2⟩

/-- The lower count fails with `N⁵` for `N⁴`, whatever the constant. -/
theorem ball_count_lower_exponent_raised :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℝ, 2 ≤ N → ε * N ^ 5 ≤ ((ballPts e₁ e₂ 0 N).ncard : ℝ) := by
  rintro ⟨ε, hε, h⟩
  have h0 : 0 < 82 / ε := by positivity
  have hN : (2 : ℝ) ≤ 82 / ε + 2 := by linarith
  have h1 := (h _ hN).trans
    (ball_count_81 e₁ e₂ 0 _ gram_std_pos (Proof.hypotheses_satisfiable _ (by linarith)).2)
  rw [gram_std, div_one] at h1
  set N := 82 / ε + 2 with hNd
  have h2 : 82 < ε * N := by rw [hNd, mul_add, mul_div_cancel₀ _ hε.ne']; linarith
  have h3 : 0 < N ^ 4 := by positivity
  nlinarith

/-! ### `TwoShort` and the order of the quantifiers -/

/-- Without `TwoShort` no absolute constant exists, even for `N ≥ 1`: take `(1, 0, 0), (0, T, 0)` with `T` large and `N = 1`. -/
theorem no_absolute_constant_without_twoShort :
    ¬ ∃ C : ℝ, ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 1 ≤ N → 0 < gram b₁ b₂ →
      ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂ := by
  rintro ⟨C, h⟩
  have hC := abs_nonneg C
  set T : ℝ := |C| + 2 with hT
  have hg : gram ![1, 0, 0] ![0, (T : ℂ), 0] = T ^ 2 := by
    simp [gram, sq, herm, Fin.sum_univ_three, Complex.normSq_ofReal]; ring
  have hT2 : 0 < T ^ 2 := by positivity
  have h1 := h ![1, 0, 0] ![0, (T : ℂ), 0] 0 1 le_rfl (by rw [hg]; exact hT2)
  have h0 : (0 : GaussianInt × GaussianInt) ∈ ballPts ![1, 0, 0] ![0, (T : ℂ), 0] 0 1 := by
    simp [ballPts, pt, sq]
  have h2 : 1 ≤ (ballPts ![1, 0, 0] ![0, (T : ℂ), 0] 0 1).ncard :=
    (Set.ncard_pos (Proof.ballPts_finite _ _ 0 1 (by rw [hg]; exact hT2))).2 ⟨0, h0⟩
  have h3 : (1 : ℝ) ≤ ((ballPts ![1, 0, 0] ![0, (T : ℂ), 0] 0 1).ncard : ℝ) := by exact_mod_cast h2
  have h4 := h3.trans h1
  rw [hg, le_div_iff₀ hT2] at h4
  have := le_abs_self C
  nlinarith

/-- With the quantifiers swapped (a constant for each lattice) the same statement, still without `TwoShort`, is TRUE. So a constant
that may depend on the lattice says strictly less than the pinned order. -/
theorem constant_per_lattice (b₁ b₂ : Fin 3 → ℂ) (h : 0 < gram b₁ b₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Fin 3 → ℂ) (N : ℝ), 1 ≤ N →
      ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂ := by
  have p1 := sq_nonneg' b₁
  have p2 := sq_nonneg' b₂
  set M := 1 + sq b₁ + sq b₂ with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨81 * M ^ 4, by positivity, fun c N hN => ?_⟩
  have e1 : pt b₁ b₂ (1, 0) = b₁ := by funext i; simp [pt]
  have e2 : pt b₁ b₂ (0, 1) = b₂ := by funext i; simp [pt]
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hMM : M ≤ (N * M) ^ 2 := by
    rw [mul_pow]; nlinarith [mul_le_mul hN2 (le_refl (M ^ 2)) (by positivity) (by positivity)]
  have hs : TwoShort b₁ b₂ (N * M) := by
    refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
    · rw [e1, e2]; exact h.ne'
    · rw [e1]; linarith
    · rw [e2]; linarith
  have hsub : ballPts b₁ b₂ c N ⊆ ballPts b₁ b₂ c (N * M) := by
    intro m hm
    simp only [ballPts, Set.mem_ofPred_eq] at hm ⊢
    exact hm.trans (pow_le_pow_left₀ (by linarith) (by nlinarith) 2)
  have h1 : ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ ((ballPts b₁ b₂ c (N * M)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (Proof.ballPts_finite b₁ b₂ c _ h)
  refine (h1.trans (ball_count_81 b₁ b₂ c _ h hs)).trans (le_of_eq ?_)
  ring

/-- `hypotheses_satisfiable` needs its `1 ≤ N`: for `|N| < 1` the standard lattice has no two short independent vectors. -/
theorem not_twoShort_std (N : ℝ) (h : |N| < 1) : ¬ TwoShort e₁ e₂ N := by
  intro hs
  have h1 := gram_le_of_twoShort hs
  rw [gram_std] at h1
  have h2 : |N| ^ 4 < 1 := pow_lt_one₀ (abs_nonneg N) h (by norm_num)
  rw [pow_abs, abs_of_nonneg (by positivity)] at h2
  linarith

/-! ### The constant -/

/-- Every constant that works in `ball_count` is at least `16` (sixteen points on the unit sphere about a deep hole of `ℤ⁴`). With
`ball_count_81`, the least one lies in `[16, 81]`. -/
theorem constant_ge_sixteen (C : ℝ) (h : ∀ (b₁ b₂ c : Fin 3 → ℂ) (N : ℝ), 0 < gram b₁ b₂ → TwoShort b₁ b₂ N →
    ((ballPts b₁ b₂ c N).ncard : ℝ) ≤ C * N ^ 4 / gram b₁ b₂) : 16 ≤ C := by
  set c : Fin 3 → ℂ := ![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, 0] with hc
  have h1 := h e₁ e₂ c 1 gram_std_pos (Proof.hypotheses_satisfiable 1 le_rfl).2
  have hsub : ((cube 2 : Finset _) : Set (GaussianInt × GaussianInt)) ⊆ ballPts e₁ e₂ c 1 := by
    intro m hm
    obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := mem_cube (Finset.mem_coe.1 hm)
    have key : ∀ x : ℕ, x < 2 → ((x : ℝ) - 1 / 2) * ((x : ℝ) - 1 / 2) = 1 / 4 := by
      intro x hx; obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      all_goals norm_num
    have := key x hx; have := key y hy; have := key z hz; have := key w hw
    simp only [ballPts, Set.mem_ofPred_eq, sq, pt, Fin.sum_univ_three, toComplex_def', Complex.normSq_apply, hc]
    simp at *
    linarith
  have h2 := Set.ncard_le_ncard hsub (Proof.ballPts_finite e₁ e₂ c 1 gram_std_pos)
  rw [Set.ncard_coe_finset, card_cube] at h2
  have h3 : (16 : ℝ) ≤ ((ballPts e₁ e₂ c 1).ncard : ℝ) := by exact_mod_cast h2
  rw [gram_std] at h1
  linarith

/-! ### `0 < gram` -/

/-- `ballPts_finite` needs `0 < gram`: for a degenerate basis the set is infinite, and `Set.ncard` is then the junk value `0`. -/
theorem infinite_of_degenerate : (ballPts 0 0 0 1).Infinite ∧ (ballPts 0 0 0 1).ncard = 0 := by
  have hu : ballPts 0 0 0 1 = Set.univ := by
    ext m; simp [ballPts, pt, sq]
  have : Infinite (GaussianInt × GaussianInt) :=
    Infinite.of_injective (fun n : ℤ => ((⟨n, 0⟩ : GaussianInt), (0 : GaussianInt))) (by
      intro a b hab
      simp only [Prod.mk.injEq, Zsqrtd.mk.injEq] at hab
      exact hab.1.1)
  have hi : (ballPts 0 0 0 1).Infinite := by rw [hu]; exact Set.infinite_univ
  exact ⟨hi, hi.ncard⟩

/-- `gram_nonneg` cannot be strict. -/
theorem gram_not_always_pos : ¬ ∀ b₁ b₂ : Fin 3 → ℂ, 0 < gram b₁ b₂ := by
  intro h; have := h 0 0; simp [gram, sq, herm] at this

/-- Adding a multiple of `b₂` (not of `b₁`) to `b₂` does change the covolume: a rescaling is no change of basis. -/
theorem gram_changes_under_scaling : ¬ ∀ (b₁ b₂ : Fin 3 → ℂ) (k : GaussianInt),
    gram b₁ (fun i => b₂ i + toComplex k * b₂ i) = gram b₁ b₂ := by
  intro h; have := h e₁ e₂ 1
  rw [gram_std] at this
  simp [gram, sq, herm, Fin.sum_univ_three, Complex.normSq_apply] at this
  norm_num at this

/-- The swap keeps the sign. -/
theorem gram_swap_not_neg : ¬ ∀ b₁ b₂ : Fin 3 → ℂ, gram b₂ b₁ = -gram b₁ b₂ := by
  intro h; have := h e₁ e₂
  rw [Proof.gram_swap, gram_std] at this
  norm_num at this

end PlaneLattice.Nonvacuous
