/-
F9/Statement.lean: the pinned statement of F_9 = alpha (nine points, own convex hull).

Common definitions (`sig`, `triples`, `minTri`, `AdmissibleScore`, `h_convex`, `NonsingularAffine`,
`AffineEquivalent`) are copied verbatim from `HeilbronnChallenge.lean` of T. Stead's `heilbronn-convex` project
(github.com/tejstead/heilbronn-site, proofs/palomar/heilbronn-convex, commit d38539f8; MIT License,
Copyright (c) 2026 Tej Stead). Only the `Fact` instance for n = 9 and the imports are ours: Stead imports all of
Mathlib, and this file imports the few modules the definitions need. The four theorems follow his n = 8 pattern.

New here: `P9`, `v9`, `hullSize`, `StratumBound`, `ExternalStrata`. The four theorems are stated conditional on
`ExternalStrata` (the paper's Section 2 bounds for 3, 4, 5, 6 and 9 hull vertices) until those are formalized,
except `attained`, which needs no hypothesis. Each `sorry` marks work still to do.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Extreme
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import F9.Root

namespace F9

/-! ## Common definitions (verbatim from Stead's `HeilbronnChallenge.lean`) -/
/-- Twice the signed area of the triangle `pqr`. -/
def sig (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

/-- Increasing triples of distinct indices. -/
def triples (n : Nat) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2

instance : Fact ((triples 9).Nonempty) := ⟨by decide⟩

/-- Minimum absolute doubled triangle area. -/
noncomputable def minTri {n : Nat} [Fact ((triples n).Nonempty)]
    (v : Fin n → ℝ × ℝ) : ℝ :=
  (triples n).inf' Fact.out fun t ↦
    |sig (v t.1) (v t.2.1) (v t.2.2)|

/-- A normalized score realized by a unit-hull configuration. -/
def AdmissibleScore (n : Nat) [Fact ((triples n).Nonempty)] (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧
    ∃ p : Fin n → ℝ × ℝ,
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 ∧
      minTri p = 2 * r

/-- The convex Heilbronn function. -/
noncomputable def h_convex (n : Nat) [Fact ((triples n).Nonempty)] : ℝ :=
  sSup {r : ℝ | AdmissibleScore n r}

/-- A nonsingular affine map of the plane. -/
structure NonsingularAffine where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  tx : ℝ
  ty : ℝ
  det_ne : a * d - b * c ≠ 0

def NonsingularAffine.map (T : NonsingularAffine) (p : ℝ × ℝ) : ℝ × ℝ :=
  (T.a * p.1 + T.b * p.2 + T.tx,
    T.c * p.1 + T.d * p.2 + T.ty)

/-- Equivalence by arbitrary relabeling and any nonsingular affine map. -/
def AffineEquivalent {n : Nat} (v u : Fin n → ℝ × ℝ) : Prop :=
  ∃ (sigma : Equiv.Perm (Fin n)) (T : NonsingularAffine),
    u = fun i ↦ T.map (v (sigma i))

/-! ## n = 9 (new) -/
/-- The primitive degree-14 polynomial of the value (paper, Theorem A). -/
def P9 (x : ℝ) : ℝ :=
  4636072741330 * x ^ 14 + 1774549666005 * x ^ 13 - 1233481443979 * x ^ 12
    - 1367692325626 * x ^ 11 - 694825007492 * x ^ 10 + 38268929375 * x ^ 9
    + 102061390459 * x ^ 8 + 123696372 * x ^ 7 - 5255868622 * x ^ 6 + 66844595 * x ^ 5
    + 131075035 * x ^ 4 - 8755802 * x ^ 3 - 171936 * x ^ 2 - 24711 * x + 2645

/-- The selected root is the unique root of `P9` in its narrow bracket. -/
theorem P9_root_existsUnique :
    ∃! x : ℝ, 640647523079416 / 10 ^ 16 < x ∧ x < 640647523079418 / 10 ^ 16 ∧ P9 x = 0 := by
  have hP : ∀ x : ℝ, P9 x = QP.eval P9L x := by
    intro x
    simp only [P9, P9L, QP.eval_cons, QP.eval_nil]
    push_cast
    ring
  have hlo : ((bLo : ℚ) : ℝ) = 640647523079416 / 10 ^ 16 := by norm_num [bLo]
  have hhi : ((bHi : ℚ) : ℝ) = 640647523079418 / 10 ^ 16 := by norm_num [bHi]
  obtain ⟨x, ⟨h1, h2, h3⟩, hu⟩ := P9L_root_existsUnique
  refine ⟨x, ⟨by rw [← hlo]; exact h1, by rw [← hhi]; exact h2, (hP x).trans h3⟩, ?_⟩
  rintro y ⟨k1, k2, k3⟩
  exact hu y ⟨by rw [hlo]; exact k1, by rw [hhi]; exact k2, (hP y).symm.trans k3⟩
noncomputable def v9 : ℝ := Classical.choose P9_root_existsUnique.exists

/-- Number of hull vertices: the extreme points of the convex hull of the points. -/
noncomputable def hullSize {n : Nat} (p : Fin n → ℝ × ℝ) : ℕ :=
  ((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard

/-- Every unit-hull configuration of `n` points with exactly `h` hull vertices has `minTri ≤ 2 * b`. -/
def StratumBound (n h : Nat) [Fact ((triples n).Nonempty)] (b : ℝ) : Prop :=
  ∀ p : Fin n → ℝ × ℝ, MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 →
    hullSize p = h → minTri p ≤ 2 * b

/-- The paper's Section 2: proved bounds for nine points with 3, 4, 5, 6 and 9 hull vertices,
taken as hypotheses until formalized. -/
structure ExternalStrata : Prop where
  h3 : StratumBound 9 3 ((5 - Real.sqrt 17) / 16)
  h4 : StratumBound 9 4 (1 / (10 + 4 * Real.sqrt 3))
  h5 : StratumBound 9 5 (1 / (9 + 4 * Real.sqrt 3))
  h6 : StratumBound 9 6 (58469 / 10 ^ 6)
  h9 : StratumBound 9 9 (4 / 9 * Real.sin (Real.pi / 9) ^ 2)

theorem heilbronn_convex_nine_upper_bound (hx : ExternalStrata)
    (p : Fin 9 → ℝ × ℝ)
    (hvol : MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1) :
    minTri p ≤ 2 * v9 := by
  sorry
theorem heilbronn_convex_nine_attained :
    ∃ p : Fin 9 → ℝ × ℝ,
      MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1 ∧
      minTri p = 2 * v9 := by
  sorry
theorem heilbronn_convex_nine (hx : ExternalStrata) : h_convex 9 = v9 := by
  sorry
theorem heilbronn_convex_nine_unique (hx : ExternalStrata)
    (p q : Fin 9 → ℝ × ℝ)
    (hpvol : MeasureTheory.volume (convexHull ℝ (Set.range p)) = 1)
    (hqvol : MeasureTheory.volume (convexHull ℝ (Set.range q)) = 1)
    (hpopt : minTri p = 2 * v9) (hqopt : minTri q = 2 * v9) :
    AffineEquivalent p q := by
  sorry

end F9
