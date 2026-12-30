/-
Normalization/Nonvacuous.lean: the hypotheses of the pinned theorems can be met, for every `n ≥ 3` and for an explicit
non-Parseval `U`, and dropping them (where they matter) makes the statements false.
-/
import Normalization.Release

namespace Normalization.Nonvacuous
open Matrix
open scoped ComplexOrder

/-! ### Rank three is possible exactly for `n ≥ 3` -/

theorem three_le_of_rank {n : ℕ} {U : Matrix (Fin 3) (Fin n) ℂ} (hU : U.rank = 3) : 3 ≤ n := by
  have := U.rank_le_card_width
  simpa [hU] using this

/-- An invertible Gram matrix gives rank three. -/
theorem rank_of_gram {n : ℕ} {U : Matrix (Fin 3) (Fin n) ℂ} (h : (U * Uᴴ).det ≠ 0) : U.rank = 3 := by
  rw [← rank_self_mul_conjTranspose, rank_of_det_ne_zero h, Fintype.card_fin]

/-- The first three columns are the identity, the others vanish. -/
def pad (n : ℕ) : Matrix (Fin 3) (Fin n) ℂ := fun i j => if (j : ℕ) = i then 1 else 0

theorem pad_gram {n : ℕ} (h : 3 ≤ n) : pad n * (pad n)ᴴ = 1 := by
  ext i k
  have hi : (i : ℕ) < n := by omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
  · simp [pad, Matrix.one_apply, Fin.ext_iff]
  · intro j _ hj
    have : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [pad, this]
  · simp

theorem rank_three_iff (n : ℕ) : (∃ U : Matrix (Fin 3) (Fin n) ℂ, U.rank = 3) ↔ 3 ≤ n :=
  ⟨fun ⟨_, hU⟩ => three_le_of_rank hU, fun h => ⟨pad n, rank_of_gram (by simp [pad_gram h])⟩⟩

/-- For every `n ≥ 3` all hypotheses of `parseval` and `minor_sq` hold together, with a positive definite `S`. -/
theorem bundle (n : ℕ) (h : 3 ≤ n) :
    ∃ (U : Matrix (Fin 3) (Fin n) ℂ) (S : Matrix (Fin 3) (Fin 3) ℂ),
      U.rank = 3 ∧ S.PosDef ∧ Sᴴ = S ∧ S * S = (U * Uᴴ)⁻¹ := by
  obtain ⟨U, hU⟩ := (rank_three_iff n).2 h
  obtain ⟨S, hS, hSS⟩ := Release.exists_sqrt U hU
  exact ⟨U, S, hU, hS, hS.isHermitian, hSS⟩

/-! ### An explicit complex `U` that is not a Parseval frame -/

/-- Three unit vectors and `(i, i, i)`. -/
def U4 : Matrix (Fin 3) (Fin 4) ℂ := !![1, 0, 0, Complex.I; 0, 1, 0, Complex.I; 0, 0, 1, Complex.I]

/-- The positive definite square root of `(U4 U4ᴴ)⁻¹`, with eigenvalues `1, 1, 1/2`. -/
noncomputable def S4 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![5 / 6, -1 / 6, -1 / 6; -1 / 6, 5 / 6, -1 / 6; -1 / 6, -1 / 6, 5 / 6]

/-- Another Hermitian square root of `(U4 U4ᴴ)⁻¹`, with eigenvalues `1, 1, -1/2`. -/
noncomputable def T4 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 2, -1 / 2, -1 / 2; -1 / 2, 1 / 2, -1 / 2; -1 / 2, -1 / 2, 1 / 2]

theorem gram_U4 : U4 * U4ᴴ = !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U4, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem det_gram_U4 : (U4 * U4ᴴ).det = 4 := by
  rw [gram_U4, det_fin_three]
  simp
  norm_num

theorem rank_U4 : U4.rank = 3 := rank_of_gram (by rw [det_gram_U4]; norm_num)

theorem S4_herm : S4ᴴ = S4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S4]

theorem T4_herm : T4ᴴ = T4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T4]

theorem S4_sq : S4 * S4 = (U4 * U4ᴴ)⁻¹ := by
  refine (inv_eq_left_inv ?_).symm
  rw [gram_U4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S4, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem T4_sq : T4 * T4 = (U4 * U4ᴴ)⁻¹ := by
  refine (inv_eq_left_inv ?_).symm
  rw [gram_U4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T4, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- `U4` itself is not a Parseval frame, so the normalization does something. -/
theorem U4_not_parseval : U4 * U4ᴴ ≠ 1 := fun h => by
  have := det_gram_U4
  rw [h, det_one] at this
  norm_num at this

theorem S4_parseval : (S4 * U4) * (S4 * U4)ᴴ = 1 := Release.parseval U4 rank_U4 S4 S4_herm S4_sq

theorem T4_parseval : (T4 * U4) * (T4 * U4)ᴴ = 1 := Release.parseval U4 rank_U4 T4 T4_herm T4_sq

theorem T4_ne_S4 : T4 ≠ S4 := fun h => by
  have := congrFun (congrFun h 0) 0
  simp [T4, S4] at this
  norm_num at this

/-- All four squared minors of `U4` are `1`. -/
theorem minor_U4 (c : Fin 3 ↪o Fin 4) : ‖(U4.submatrix id c).det‖ ^ 2 = 1 := by
  have h01 : c 0 < c 1 := c.strictMono (by decide)
  have h12 : c 1 < c 2 := c.strictMono (by decide)
  rw [det_fin_three]
  generalize ha : c 0 = a at *
  generalize hb : c 1 = b at *
  generalize hd : c 2 = d at *
  fin_cases a <;> fin_cases b <;> first | (exfalso; revert h01; decide) | skip
  all_goals fin_cases d <;> first | (exfalso; revert h12; decide) | simp [U4, ha, hb, hd]

/-- `minor_sq` at `U4`: every squared minor of the frame `S4 U4` is `1 / 4`. -/
theorem minor_S4 (c : Fin 3 ↪o Fin 4) : ‖((S4 * U4).submatrix id c).det‖ ^ 2 = 1 / 4 := by
  rw [Release.minor_sq U4 rank_U4 S4 S4_herm S4_sq c, minor_U4, det_gram_U4]
  norm_num

/-! ### The hypotheses matter -/

/-- The first two unit vectors: a `3 × 3` matrix of rank two. -/
def P : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, 0]

theorem P_gram : P * Pᴴ = P := by
  rw [P, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

theorem P_det : P.det = 0 := by simp [P, Fin.prod_univ_succ]

theorem P_rank : P.rank = 2 := by
  rw [P, rank_diagonal]
  simp only [ne_eq]
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin 3 => ¬ (![1, 1, 0] : Fin 3 → ℂ) i = 0) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [this]
  rfl

theorem P_inv : (P * Pᴴ)⁻¹ = 0 := by
  rw [P_gram]
  exact nonsing_inv_apply_not_isUnit _ (by simp [P_det])

/-- `det_gram_pos` is false for rank two. -/
theorem det_gram_pos_rank_two_fails : ¬ ∃ g : ℝ, 0 < g ∧ (P * Pᴴ).det = (g : ℂ) := by
  rintro ⟨g, hg, h⟩
  rw [P_gram, P_det] at h
  exact hg.ne (by exact_mod_cast h)

/-- `exists_sqrt` is false for rank two. -/
theorem exists_sqrt_rank_two_fails : ¬ ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosDef ∧ S * S = (P * Pᴴ)⁻¹ := by
  rintro ⟨S, hS, h⟩
  rw [P_inv] at h
  have h1 : IsUnit (S * S) := hS.isUnit.mul hS.isUnit
  rw [h] at h1
  exact not_isUnit_zero h1

/-- `parseval` is false for rank two: `S = 0` is Hermitian and is a square root of the junk inverse `0`. -/
theorem parseval_rank_two_fails :
    (0 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 0 ∧ (0 : Matrix (Fin 3) (Fin 3) ℂ) * 0 = (P * Pᴴ)⁻¹ ∧
      ((0 : Matrix (Fin 3) (Fin 3) ℂ) * P) * ((0 : Matrix (Fin 3) (Fin 3) ℂ) * P)ᴴ ≠ 1 :=
  ⟨by simp, by simp [P_inv], by simp⟩

/-- A square root of the identity that is not Hermitian. -/
def J : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, -1, 0; 0, 0, 1]

/-- `parseval` is false without `Sᴴ = S`: take `U = 1` and `S = J`. -/
theorem parseval_not_hermitian_fails :
    (1 : Matrix (Fin 3) (Fin 3) ℂ).rank = 3 ∧ J * J = (1 * (1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)⁻¹ ∧ (J * 1) * (J * 1)ᴴ ≠ 1 := by
  refine ⟨by simp, ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
  · have := congrFun (congrFun h 0) 0
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ] at this

end Normalization.Nonvacuous
