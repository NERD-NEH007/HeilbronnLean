import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The planar core of the odd-`n` theorem of the Gale paper ("Heilbronn's problem for `n` points in `ℝ^{n-3}`", published
10.5281/zenodo.25382173): Lemma 3.5 (cyclic geometric means) and Theorem 3.2 (least ear of the difference body), in the
edge-vector form in which Section 3.4 proves Theorem 3.2.

`v 0, …, v (n-1)` are one half-turn of the edges of the difference body `Z = P - P`, counterclockwise in an open
half-plane (equivalently: every `cross (v i) (v j)` with `i < j < n` is positive), extended by `v (i + n) = - v i`.
The signs `s i = ±1` record whether `v i` is an edge of `P` or of `-P`; closure of `P` is `∑ s i • v i = 0`. In these
terms `4 V(P, -P) = areaA + areaE`, the least ear of `Z` is `δ / 2` with `δ` the least `d i`, and `b = bcount`
(Section 3.4, Step 1 and equation (3.2)); that translation is not part of this file.
-/
namespace GaleOdd
open Real Finset

/-- The determinant `[p, q]` of two plane vectors. -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- The list extended by `v (k + n) = - v k`, for `k < 2n`. -/
def vext (v : ℕ → ℝ × ℝ) (n k : ℕ) : ℝ × ℝ := if k < n then v k else -v (k - n)

/-- The signs extended by `s (k + n) = - s k`, for `k < 2n`. -/
def sext (s : ℕ → ℝ) (n k : ℕ) : ℝ := if k < n then s k else -s (k - n)

/-- `D i k = [v i, v (i + k)]`, positive for `1 ≤ k < n`. -/
def D (v : ℕ → ℝ × ℝ) (n i k : ℕ) : ℝ := cross (vext v n i) (vext v n (i + k))

/-- The consecutive determinants `d i = D i 1`; the least ear of `Z` is half their minimum. -/
def d (v : ℕ → ℝ × ℝ) (n i : ℕ) : ℝ := D v n i 1

/-- `b`: the number of `i < n` with `s i = s (i + 1)`, where `s n = - s 0`. -/
noncomputable def bcount (s : ℕ → ℝ) (n : ℕ) : ℕ := ((range n).filter (fun i => sext s n i = sext s n (i + 1))).card

/-- `A = |Z| = ∑_{i<j} [v i, v j]`. -/
def areaA (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i < j then cross (v i) (v j) else 0

/-- `E = |Z| - 4 |P| = - ∑_{i<j} s i s j [v i, v j]`. -/
def areaE (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  -∑ i ∈ range n, ∑ j ∈ range n, if i < j then s i * s j * cross (v i) (v j) else 0

/-- Counterclockwise in an open half-plane. -/
def CCW (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop := ∀ i j : ℕ, i < j → j < n → 0 < cross (v i) (v j)

/-- Signs `±1` with the closure of `P`. -/
def Closed (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i < n, s i = 1 ∨ s i = -1) ∧ ∑ i ∈ range n, s i • v i = 0

/-- **Lemma 3.5 (cyclic geometric means)**, without `n`-th roots: if `∏ D i 1 ≥ 1` then
`∏ D i k ≥ (sin (kπ/n) / sin (π/n))^n` for `1 ≤ k < n`. -/
theorem gm_bound (v : ℕ → ℝ × ℝ) (n : ℕ) (hn : 2 ≤ n) (hv : CCW v n)
    (h1 : 1 ≤ ∏ i ∈ range n, D v n i 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (sin (k * π / n) / sin (π / n)) ^ n ≤ ∏ i ∈ range n, D v n i k := by sorry

/-- **Theorem 3.2 (least ear of the difference body)**, edge-vector form: for odd `n ≥ 5` and every lower bound `δ` of
the `d i`, `4 V(P, -P) ≥ δ (n / sin² θ + 4 b / κ²)` with `θ = π / n`, `κ = 4 cos² (θ / 2)`. -/
theorem least_ear (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i) :
    δ * (n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2) ≤ areaA v n + areaE v s n := by sorry

/-- **Equality in Theorem 3.2**: only for alternating signs and a linear image of the regular half-turn
`(cos (iπ/n), sin (iπ/n))`. -/
theorem least_ear_equality (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i)
    (heq : areaA v n + areaE v s n = δ * (n / sin (π / n) ^ 2)) :
    bcount s n = 0 ∧ ∃ a b c e : ℝ, ∀ i < n,
      v i = (a * cos (i * π / n) + b * sin (i * π / n), c * cos (i * π / n) + e * sin (i * π / n)) := by sorry

/-- **Attainment, and satisfiability of the hypotheses**: the regular half-turn with alternating signs meets every
hypothesis of `least_ear`, with `δ = sin (π / n)`, and attains equality. -/
theorem regular_attains (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) :
    let v : ℕ → ℝ × ℝ := fun i => (cos (i * π / n), sin (i * π / n))
    let s : ℕ → ℝ := fun i => (-1) ^ i
    CCW v n ∧ Closed v s n ∧ (∀ i < n, sin (π / n) ≤ d v n i) ∧ bcount s n = 0 ∧
      areaA v n + areaE v s n = sin (π / n) * (n / sin (π / n) ^ 2) := by sorry

end GaleOdd
