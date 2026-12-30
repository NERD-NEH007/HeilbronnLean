import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Least squared-area share of `n` planar points: the least squared doubled triangle area divided by the sum of all
squared doubled triangle areas. `C n` is its supremum.
-/
namespace AreaShare

/-- Signed doubled area of the triangle `p q s`. -/
def dbl (p q s : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (s.2 - p.2) - (s.1 - p.1) * (q.2 - p.2)

/-- The index triples `i < j < k`. -/
def triples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- Sum of all squared doubled triangle areas. -/
def total {n : ℕ} (p : Fin n → ℝ × ℝ) : ℝ :=
  ∑ t ∈ triples n, dbl (p t.1) (p t.2.1) (p t.2.2) ^ 2

/-- Every triangle has squared doubled area at least `s` times the total, and the points are not all collinear. -/
def Feasible {n : ℕ} (p : Fin n → ℝ × ℝ) (s : ℝ) : Prop :=
  0 < total p ∧ ∀ t ∈ triples n, s * total p ≤ dbl (p t.1) (p t.2.1) (p t.2.2) ^ 2

/-- The least squared-area share constant. -/
noncomputable def C (n : ℕ) : ℝ := sSup {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s}

/-- An integer configuration, read in the real plane. -/
def ofInt {n : ℕ} (z : Fin n → ℤ × ℤ) : Fin n → ℝ × ℝ := fun i => ((z i).1, (z i).2)

def z10 : Fin 10 → ℤ × ℤ :=
  ![(0, 311), (70, 73), (108, 475), (178, 311), (181, 0), (355, 503), (358, 192), (428, 28), (466, 430), (536, 192)]

def z11 : Fin 11 → ℤ × ℤ :=
  ![(0, 2), (1, 4), (2, 0), (2, 2), (3, 4), (3, 6), (4, 1), (4, 3), (5, 6), (6, 3), (6, 5)]

def z12 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (2, 0), (-8, 4), (-6, 4), (-21, 12), (-15, 8), (-19, 12), (-13, 8), (-6, 6), (-14, 10), (0, 2), (-8, 6)]

/-! ### W1: the averaging bound, so that `C n` is a genuine supremum -/

theorem feasible_le_average {n : ℕ} (h : 3 ≤ n) (p : Fin n → ℝ × ℝ) (s : ℝ) (hs : Feasible p s) :
    s * (n.choose 3 : ℝ) ≤ 1 := by sorry

theorem bddAbove_feasible {n : ℕ} (h : 3 ≤ n) : BddAbove {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s} := by sorry

/-! ### W2: explicit lower bounds -/

theorem z10_feasible : Feasible (ofInt z10) (1 / 2075) := by sorry
theorem z11_feasible : Feasible (ofInt z11) (1 / 3456) := by sorry
theorem z12_feasible : Feasible (ofInt z12) (1 / 5184) := by sorry

/-- The share of `z11` is exactly `1 / 3456`: no larger constant is feasible for it. -/
theorem z11_exact (s : ℝ) : Feasible (ofInt z11) s ↔ s ≤ 1 / 3456 := by sorry
theorem z12_exact (s : ℝ) : Feasible (ofInt z12) s ↔ s ≤ 1 / 5184 := by sorry

theorem C_ten : (1 : ℝ) / 2075 ≤ C 10 := by sorry
theorem C_eleven : (1 : ℝ) / 3456 ≤ C 11 := by sorry
theorem C_twelve : (1 : ℝ) / 5184 ≤ C 12 := by sorry

/-! ### W3: the scatter identity (Cauchy–Binet), stated without matrices -/

theorem total_eq_scatter {n : ℕ} (p : Fin n → ℝ × ℝ) :
    total p = n * (∑ i, (p i).1 ^ 2) * (∑ i, (p i).2 ^ 2) + 2 * (∑ i, (p i).1) * (∑ i, (p i).2) * (∑ i, (p i).1 * (p i).2)
      - n * (∑ i, (p i).1 * (p i).2) ^ 2 - (∑ i, (p i).1) ^ 2 * (∑ i, (p i).2 ^ 2)
      - (∑ i, (p i).2) ^ 2 * (∑ i, (p i).1 ^ 2) := by sorry

/-! ### W4: integer configurations lose nothing -/

theorem C_eq_integer_sup {n : ℕ} (h : 3 ≤ n) :
    C n = sSup {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s} := by sorry

end AreaShare
