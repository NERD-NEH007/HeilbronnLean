/-
AreaShare/Nonvacuous.lean: no released theorem holds for an empty reason. For every hypothesis bundle there is an
example that satisfies it, the bounds are met with equality where they claim to be sharp, and the negations at the
next constant are proved.
-/
import AreaShare.Release

namespace AreaShare.Nonvacuous
open AreaShare

/-- The triangle `(0,0), (1,0), (0,1)`. -/
def tri : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

theorem totalZ_tri : totalZ tri = 1 := by decide +kernel
theorem least_tri : ∀ i j k : Fin 3, i < j → j < k → 1 ≤ dblZ (tri i) (tri j) (tri k) ^ 2 := by decide +kernel

/-! Bundle `3 ≤ n`, `Feasible p s` (feasible_le_average) -/

/-- Satisfied at `n = 3` with `s = 1`; there the bound `s * n.choose 3 ≤ 1` is an equality. -/
theorem average_bundle : 3 ≤ 3 ∧ Feasible (ofInt tri) 1 ∧ (1 : ℝ) * (Nat.choose 3 3 : ℝ) = 1 :=
  ⟨le_rfl, feasible_of_int tri 1 1 totalZ_tri (by norm_num) least_tri 1 (by norm_num), by norm_num⟩

/-- Satisfied at `n = 11` with a positive share. -/
theorem average_bundle_eleven : 3 ≤ 11 ∧ Feasible (ofInt z11) (1 / 3456) ∧ (0 : ℝ) < 1 / 3456 :=
  ⟨by norm_num, Release.z11_feasible, by norm_num⟩

/-! Bundle `3 ≤ n` (bddAbove_feasible, C_eq_integer_sup): the two sets are nonempty for every such `n` -/

theorem sets_nonempty {n : ℕ} (h : 3 ≤ n) :
    {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s}.Nonempty ∧
      {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s}.Nonempty :=
  ⟨⟨0, _, parabola_feasible h⟩, ⟨0, _, parabola_feasible h⟩⟩

/-- `C 3 = 1`: the supremum is a genuine positive number, not the default value `sSup ∅ = 0`. -/
theorem C_three : C 3 = 1 := by
  refine le_antisymm (csSup_le (sets_nonempty le_rfl).1 ?_) (le_C le_rfl average_bundle.2.1)
  rintro s ⟨p, hp⟩
  have h := Release.feasible_le_average le_rfl p s hp
  norm_num at h
  exact h

theorem C_pos : 0 < C 10 ∧ 0 < C 11 ∧ 0 < C 12 :=
  ⟨lt_of_lt_of_le (by norm_num) Release.C_ten, lt_of_lt_of_le (by norm_num) Release.C_eleven,
    lt_of_lt_of_le (by norm_num) Release.C_twelve⟩

/-! `Feasible` is not trivially true or false -/

/-- The collinear points `(0,0), (1,0), (2,0)` are not feasible for any `s`, not even a negative one. -/
theorem collinear_not_feasible (s : ℝ) : ¬ Feasible (ofInt ![((0 : ℤ), (0 : ℤ)), (1, 0), (2, 0)]) s := by
  intro h
  have h1 := h.1
  have h2 : totalZ ![((0 : ℤ), (0 : ℤ)), (1, 0), (2, 0)] = 0 := by decide +kernel
  rw [total_ofInt, h2] at h1
  norm_num at h1

/-- The quantifier over triples is not empty. -/
theorem card_triples : (triples 10).card = 120 ∧ (triples 11).card = 165 ∧ (triples 12).card = 220 := by
  decide +kernel

/-- The share of `z10` is exactly `446857321 / 926861733080`, slightly more than `1 / 2075`. -/
theorem z10_share (s : ℝ) : Feasible (ofInt z10) s ↔ s ≤ 446857321 / 926861733080 := by
  rw [feasible_iff_of_int z10 _ _ totalZ_z10 (by norm_num) least_z10 tie_z10, le_div_iff₀ (by norm_num)]
  norm_num

/-- The next unit fraction already fails for each configuration. -/
theorem z10_next : ¬ Feasible (ofInt z10) (1 / 2074) := by rw [z10_share]; norm_num
theorem z11_next : ¬ Feasible (ofInt z11) (1 / 3455) := by rw [Release.z11_exact]; norm_num
theorem z12_next : ¬ Feasible (ofInt z12) (1 / 5183) := by rw [Release.z12_exact]; norm_num

/-! The scatter identity has no hypotheses; both sides are nonzero on `z11` -/

theorem scatter_nonzero : total (ofInt z11) = 13824 := by
  rw [total_ofInt, totalZ_z11]
  norm_num

end AreaShare.Nonvacuous
