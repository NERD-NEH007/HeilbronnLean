/-
F9/Attained.lean: the value v9 is attained by nine points with hull area 1.

The chart witness `w0` (`F9/Witness.lean`) is scaled by 2 / H in the first coordinate, H the doubled hull area
(`F9/Hull.lean`). The scaled points have hull area 1 and least doubled triangle area 2 * alpha, and alpha = v9
because both are the root of P9 in the bracket (`P9_root_existsUnique`, `F9/Statement.lean`).
`F9.Solution.heilbronn_convex_nine_attained` has the same statement as `F9.heilbronn_convex_nine_attained`
(checked by `rfl` on the two types, below).
-/
import F9.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace F9
open QP

theorem H_pos : 0 < eval HP cR := eval_pos_of_bound _ H_pos_bound

/-- The witness, scaled to hull area 1. -/
noncomputable def pS (i : Fin 9) : ℝ × ℝ := (2 / eval HP cR * (w0 i).1, (w0 i).2)

theorem sig_pS (i j k : Fin 9) :
    sig (pS i) (pS j) (pS k) = 2 / eval HP cR * sig (w0 i) (w0 j) (w0 k) := by
  simp only [sig, pS]
  ring

theorem volume_pS : MeasureTheory.volume (convexHull ℝ (Set.range pS)) = 1 := by
  have hk : 0 < 2 / eval HP cR := div_pos two_pos H_pos
  have hne : eval HP cR ≠ 0 := H_pos.ne'
  have hv := volume_octagon_interior pS
    (fun i j k hij hjk hk8 => by rw [sig_pS]; exact mul_pos hk (w0_pos i j k hij hjk hk8))
    (by rw [sig_pS]; exact mul_pos hk w0_in_038)
    (by rw [sig_pS]; exact mul_pos hk w0_in_358)
    (by rw [sig_pS]; exact mul_neg_of_pos_of_neg hk w0_in_058)
  have e : fan8 pS = 2 / eval HP cR * fan8 w0 := by
    simp only [fan8, sig_pS]
    ring
  have e2 : 2 / eval HP cR * eval HP cR = 2 := by field_simp
  have e3 : fan8 pS / 2 = 1 := by
    rw [e, fan8_w0, e2]
    norm_num
  rw [hv, e3, ENNReal.ofReal_one]

/-- alpha, the value at the witness, is the selected root v9 of P9. -/
theorem alphaR_eq_v9 : alphaR = v9 := by
  have hP : ∀ x : ℝ, P9 x = QP.eval P9L x := by
    intro x
    simp only [P9, P9L, QP.eval_cons, QP.eval_nil]
    push_cast
    ring
  have hlo : ((bLo : ℚ) : ℝ) = 640647523079416 / 10 ^ 16 := by norm_num [bLo]
  have hhi : ((bHi : ℚ) : ℝ) = 640647523079418 / 10 ^ 16 := by norm_num [bHi]
  obtain ⟨a1, a2, a3⟩ := alphaR_props
  exact P9_root_existsUnique.unique
    ⟨by rw [← hlo]; exact a1, by rw [← hhi]; exact a2, (hP alphaR).trans a3⟩
    (Classical.choose_spec P9_root_existsUnique.exists)

/-- The bounds that `AdmissibleScore` asks of the value. -/
theorem v9_nonneg_le_one : 0 ≤ v9 ∧ v9 ≤ 1 := by
  obtain ⟨s1, s2, _⟩ := Classical.choose_spec P9_root_existsUnique.exists
  have h1 : (0 : ℝ) < 640647523079416 / 10 ^ 16 := by norm_num
  have h2 : (640647523079418 : ℝ) / 10 ^ 16 < 1 := by norm_num
  exact ⟨le_of_lt (lt_trans h1 s1), le_of_lt (lt_trans s2 h2)⟩

theorem minTri_pS : minTri pS = 2 * v9 := by
  have hk : 0 < 2 / eval HP cR := div_pos two_pos H_pos
  have hne : eval HP cR ≠ 0 := H_pos.ne'
  have habs : ∀ i j k : Fin 9,
      |sig (pS i) (pS j) (pS k)| = 2 / eval HP cR * |sig (w0 i) (w0 j) (w0 k)| := by
    intro i j k
    rw [sig_pS, abs_mul, abs_of_pos hk]
  have hval : 2 / eval HP cR * eval mP cR = 2 * v9 := by
    rw [m_eq, alphaR_eq_v9]
    field_simp
  have hmem : ((0 : Fin 9), (4 : Fin 9), (8 : Fin 9)) ∈ triples 9 := by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  rw [← hval]
  unfold minTri
  apply le_antisymm
  · refine Finset.inf'_le_of_le _ hmem (le_of_eq ?_)
    have e := congrArg (fun p => eval p cR) tie048
    simp only [eval_trim] at e
    show |sig (pS 0) (pS 4) (pS 8)| = 2 / eval HP cR * eval mP cR
    rw [habs, sig_w0, e, abs_of_pos m_pos]
  · refine Finset.le_inf' _ _ fun t ht => ?_
    show 2 / eval HP cR * eval mP cR ≤ |sig (pS t.1) (pS t.2.1) (pS t.2.2)|
    rw [habs]
    have hm : eval mP cR ≤ |sig (w0 t.1) (w0 t.2.1) (w0 t.2.2)| := by
      rw [← minTri_w0]
      unfold minTri
      exact Finset.inf'_le _ ht
    exact mul_le_mul_of_nonneg_left hm hk.le

namespace Solution

/-- Nine points with hull area 1 whose least doubled triangle area is 2 * v9. -/
theorem heilbronn_convex_nine_attained :
    ∃ p : Fin 9 → ℝ × ℝ,
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 ∧
      minTri p = 2 * v9 :=
  ⟨pS, volume_pS, minTri_pS⟩

end Solution

/-- The statement proved here is the statement of `F9/Statement.lean`, word for word. -/
example : (type_of% @F9.Solution.heilbronn_convex_nine_attained) =
    (type_of% @F9.heilbronn_convex_nine_attained) := rfl

end F9
