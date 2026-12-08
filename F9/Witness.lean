/-
F9/Witness.lean: the exact witness (Cantrell's octagon plus one interior point) in the chart of the paper,
Section 4.1, with coordinates in ℚ(c), c a root of the degree-14 polynomial `Qc` in [cLo, cHi].

Proved here (all finite facts are decided by the kernel in `F9/Checks*.lean`, from `F9/WData.lean`):
  * `minTri_w0`: the least |doubled area| of the 84 triangles is m (all 84 checked, the tie 048 attains it);
  * `m_eq`: m = alpha * H, where H is the doubled area of the octagon fan from the interior point 8;
  * `alphaR_props`: alpha (= eval alphaP c) is a root of P9 in the bracket.
The hull's Lebesgue area (H / 2) is in `F9/Hull.lean`, and the final scaling to area 1 in `F9/Attained.lean`.
-/
import F9.Statement
import F9.Root
import F9.ChecksTri
import F9.ChecksAlg

namespace F9
open QP

theorem exists_c : ∃ c : ℝ, c ∈ Set.Icc (cLo : ℝ) cHi ∧ eval Qc c = 0 := by
  have h0 : (0 : ℝ) ≤ cLo := by exact_mod_cast cLo_nonneg
  have hab : (cLo : ℝ) ≤ cHi := by exact_mod_cast cLo_le_cHi
  have hl : eval Qc cLo < 0 :=
    lt_of_le_of_lt (bound_sound cLo cLo Qc cLo h0 le_rfl le_rfl).2 (by exact_mod_cast Qc_lo_neg)
  have hr : 0 < eval Qc cHi :=
    lt_of_lt_of_le (by exact_mod_cast Qc_hi_pos) (bound_sound cHi cHi Qc cHi (h0.trans hab) le_rfl le_rfl).1
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab (continuous_eval Qc).continuousOn ⟨hl.le, hr.le⟩
  exact ⟨c, hc, hc0⟩

noncomputable def cR : ℝ := Classical.choose exists_c
theorem cR_mem : cR ∈ Set.Icc (cLo : ℝ) cHi := (Classical.choose_spec exists_c).1
theorem cR_root : eval Qc cR = 0 := (Classical.choose_spec exists_c).2
theorem cLo_nonneg' : (0 : ℝ) ≤ cLo := by exact_mod_cast cLo_nonneg

/-- The witness in the chart of the paper (unscaled). -/
noncomputable def w0 (i : Fin 9) : ℝ × ℝ := (eval (XP i) cR, eval (YP i) cR)

theorem sig_w0 (i j k : Fin 9) : sig (w0 i) (w0 j) (w0 k) = eval (sigP i j k) cR := by
  simp only [sig, w0, sigP, fsig, eval_sub, eval_fmul Qc _ _ cR cR_root]

theorem checkS_sound (s : QP) (h : checkS s = true) : eval mP cR ≤ |eval s cR| := by
  have hc := cR_mem
  simp only [checkS, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · have e := congrArg (fun p => eval p cR) h
    simp only [eval_trim] at e
    rw [e]; exact le_abs_self _
  · have e := congrArg (fun p => eval p cR) h
    simp only [eval_trim, eval_neg] at e
    rw [e, abs_neg]; exact le_abs_self _
  · have b := (bound_sound cLo cHi (sub s mP) cR cLo_nonneg' hc.1 hc.2).1
    rw [eval_sub] at b
    have : (0 : ℝ) < ((bound cLo cHi (sub s mP)).1 : ℝ) := by exact_mod_cast h
    linarith [le_abs_self (eval s cR)]
  · have b := (bound_sound cLo cHi (sub (neg s) mP) cR cLo_nonneg' hc.1 hc.2).1
    rw [eval_sub, eval_neg] at b
    have : (0 : ℝ) < ((bound cLo cHi (sub (neg s) mP)).1 : ℝ) := by exact_mod_cast h
    linarith [neg_abs_le (eval s cR)]

theorem m_pos : 0 < eval mP cR :=
  lt_of_lt_of_le (by exact_mod_cast m_pos_bound) (bound_sound cLo cHi mP cR cLo_nonneg' cR_mem.1 cR_mem.2).1

theorem minTri_w0 : minTri w0 = eval mP cR := by
  have hmem : ((0 : Fin 9), (4 : Fin 9), (8 : Fin 9)) ∈ triples 9 := by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  unfold minTri
  apply le_antisymm
  · refine Finset.inf'_le_of_le _ hmem (le_of_eq ?_)
    have e := congrArg (fun p => eval p cR) tie048
    simp only [eval_trim] at e
    simp only [sig_w0, e, abs_of_pos m_pos]
  · refine Finset.le_inf' _ _ fun t ht => ?_
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    show eval mP cR ≤ |sig (w0 t.1) (w0 t.2.1) (w0 t.2.2)|
    rw [sig_w0]
    exact checkS_sound _ (all_tri _ _ _ ht.1 ht.2)

noncomputable def alphaR : ℝ := eval alphaP cR

theorem alphaR_props : (bLo : ℝ) < alphaR ∧ alphaR < bHi ∧ eval P9L alphaR = 0 := by
  have b := bound_sound cLo cHi alphaP cR cLo_nonneg' cR_mem.1 cR_mem.2
  have e := congrArg (fun p => eval p cR) P9_alpha_zero
  simp only [eval_trim, eval_fhorner Qc P9L alphaP cR cR_root, eval_nil] at e
  exact ⟨lt_of_lt_of_le (by exact_mod_cast alpha_lo) b.1, lt_of_le_of_lt b.2 (by exact_mod_cast alpha_hi), e⟩

/-- m = alpha * H at the witness. -/
theorem m_eq : eval mP cR = alphaR * eval HP cR := by
  have e := congrArg (fun p => eval p cR) m_eq_alpha_H
  simp only [eval_trim, eval_fmul Qc _ _ cR cR_root] at e
  exact e.symm

end F9
