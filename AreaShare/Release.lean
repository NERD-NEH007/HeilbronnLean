/-
AreaShare/Release.lean: every pinned theorem of `AreaShare/Statement.lean`, restated word for word and proved in
`AreaShare/Proof.lean`; the `example`s at the end tie each type to the pinned one by `rfl`.
-/
import AreaShare.Proof

namespace AreaShare.Release
open AreaShare

theorem feasible_le_average {n : ℕ} (h : 3 ≤ n) (p : Fin n → ℝ × ℝ) (s : ℝ) (hs : Feasible p s) :
    s * (n.choose 3 : ℝ) ≤ 1 :=
  AreaShare.feasible_le_average_proof h p s hs

theorem bddAbove_feasible {n : ℕ} (h : 3 ≤ n) : BddAbove {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s} :=
  AreaShare.bddAbove_feasible_proof h

theorem z10_feasible : Feasible (ofInt z10) (1 / 2075) :=
  AreaShare.z10_feasible_proof

theorem z11_feasible : Feasible (ofInt z11) (1 / 3456) :=
  AreaShare.z11_feasible_proof

theorem z12_feasible : Feasible (ofInt z12) (1 / 5184) :=
  AreaShare.z12_feasible_proof

/-- The share of `z11` is exactly `1 / 3456`: no larger constant is feasible for it. -/
theorem z11_exact (s : ℝ) : Feasible (ofInt z11) s ↔ s ≤ 1 / 3456 :=
  AreaShare.z11_exact_proof s

theorem z12_exact (s : ℝ) : Feasible (ofInt z12) s ↔ s ≤ 1 / 5184 :=
  AreaShare.z12_exact_proof s

theorem C_ten : (1 : ℝ) / 2075 ≤ C 10 :=
  AreaShare.C_ten_proof

theorem C_eleven : (1 : ℝ) / 3456 ≤ C 11 :=
  AreaShare.C_eleven_proof

theorem C_twelve : (1 : ℝ) / 5184 ≤ C 12 :=
  AreaShare.C_twelve_proof

theorem total_eq_scatter {n : ℕ} (p : Fin n → ℝ × ℝ) :
    total p = n * (∑ i, (p i).1 ^ 2) * (∑ i, (p i).2 ^ 2) + 2 * (∑ i, (p i).1) * (∑ i, (p i).2) * (∑ i, (p i).1 * (p i).2)
      - n * (∑ i, (p i).1 * (p i).2) ^ 2 - (∑ i, (p i).1) ^ 2 * (∑ i, (p i).2 ^ 2)
      - (∑ i, (p i).2) ^ 2 * (∑ i, (p i).1 ^ 2) :=
  AreaShare.total_eq_scatter_proof p

theorem C_eq_integer_sup {n : ℕ} (h : 3 ≤ n) :
    C n = sSup {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s} :=
  AreaShare.C_eq_integer_sup_proof h

example : type_of% @AreaShare.Release.feasible_le_average = type_of% @AreaShare.feasible_le_average := rfl
example : type_of% @AreaShare.Release.bddAbove_feasible = type_of% @AreaShare.bddAbove_feasible := rfl
example : type_of% @AreaShare.Release.z10_feasible = type_of% @AreaShare.z10_feasible := rfl
example : type_of% @AreaShare.Release.z11_feasible = type_of% @AreaShare.z11_feasible := rfl
example : type_of% @AreaShare.Release.z12_feasible = type_of% @AreaShare.z12_feasible := rfl
example : type_of% @AreaShare.Release.z11_exact = type_of% @AreaShare.z11_exact := rfl
example : type_of% @AreaShare.Release.z12_exact = type_of% @AreaShare.z12_exact := rfl
example : type_of% @AreaShare.Release.C_ten = type_of% @AreaShare.C_ten := rfl
example : type_of% @AreaShare.Release.C_eleven = type_of% @AreaShare.C_eleven := rfl
example : type_of% @AreaShare.Release.C_twelve = type_of% @AreaShare.C_twelve := rfl
example : type_of% @AreaShare.Release.total_eq_scatter = type_of% @AreaShare.total_eq_scatter := rfl
example : type_of% @AreaShare.Release.C_eq_integer_sup = type_of% @AreaShare.C_eq_integer_sup := rfl

end AreaShare.Release
