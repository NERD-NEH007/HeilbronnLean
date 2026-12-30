import GaleOdd.ProofEq

/-! The four released theorems. Each statement is the pinned text, copied character for character; the released names are
`GaleOdd.Release.*`. The pinned names `GaleOdd.*` in `Statement.lean` still hold `sorry` and are never used in a proof. -/
namespace GaleOdd.Release
open Real Finset

/-- **Lemma 3.5 (cyclic geometric means)**, without `n`-th roots: if `∏ D i 1 ≥ 1` then
`∏ D i k ≥ (sin (kπ/n) / sin (π/n))^n` for `1 ≤ k < n`. -/
theorem gm_bound (v : ℕ → ℝ × ℝ) (n : ℕ) (hn : 2 ≤ n) (hv : CCW v n)
    (h1 : 1 ≤ ∏ i ∈ range n, D v n i 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (sin (k * π / n) / sin (π / n)) ^ n ≤ ∏ i ∈ range n, D v n i k := by 
  have h1' : 1 ≤ ∏ i ∈ range n, Pf.W v n i 1 := by
    rwa [prod_congr rfl fun i hi => Pf.D_eq (v := v) (mem_range.1 hi) (by omega : 1 ≤ n)] at h1
  rw [prod_congr rfl fun i hi => Pf.D_eq (v := v) (mem_range.1 hi) hkn.le, mul_div_assoc]
  exact Pf.gm_main v n hv h1' k hk1 hkn

/-- **Theorem 3.2 (least ear of the difference body)**, edge-vector form: for odd `n ≥ 5` and every lower bound `δ` of
the `d i`, `4 V(P, -P) ≥ δ (n / sin² θ + 4 b / κ²)` with `θ = π / n`, `κ = 4 cos² (θ / 2)`. -/
theorem least_ear (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i) :
    δ * (n / sin (π / n) ^ 2 + 4 * (bcount s n : ℝ) / (4 * cos (π / n / 2) ^ 2) ^ 2) ≤ areaA v n + areaE v s n := by exact Pf.ear_main v s n hv hs δ hδ

/-- **Equality in Theorem 3.2**: only for alternating signs and a linear image of the regular half-turn
`(cos (iπ/n), sin (iπ/n))`. -/
theorem least_ear_equality (v : ℕ → ℝ × ℝ) (s : ℕ → ℝ) (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) (hv : CCW v n)
    (hs : Closed v s n) (δ : ℝ) (hδ : ∀ i < n, δ ≤ d v n i)
    (heq : areaA v n + areaE v s n = δ * (n / sin (π / n) ^ 2)) :
    bcount s n = 0 ∧ ∃ a b c e : ℝ, ∀ i < n,
      v i = (a * cos (i * π / n) + b * sin (i * π / n), c * cos (i * π / n) + e * sin (i * π / n)) := by exact Pf.equality_main v s n hv hs δ hδ heq

/-- **Attainment, and satisfiability of the hypotheses**: the regular half-turn with alternating signs meets every
hypothesis of `least_ear`, with `δ = sin (π / n)`, and attains equality. -/
theorem regular_attains (n : ℕ) (hodd : Odd n) (h5 : 5 ≤ n) :
    let v : ℕ → ℝ × ℝ := fun i => (cos (i * π / n), sin (i * π / n))
    let s : ℕ → ℝ := fun i => (-1) ^ i
    CCW v n ∧ Closed v s n ∧ (∀ i < n, sin (π / n) ≤ d v n i) ∧ bcount s n = 0 ∧
      areaA v n + areaE v s n = sin (π / n) * (n / sin (π / n) ^ 2) := by exact Pf.regular_main n hodd (by omega)

end GaleOdd.Release

/-! The released types are the pinned types. -/
example : type_of% @GaleOdd.Release.gm_bound = type_of% @GaleOdd.gm_bound := rfl
example : type_of% @GaleOdd.Release.least_ear = type_of% @GaleOdd.least_ear := rfl
example : type_of% @GaleOdd.Release.least_ear_equality = type_of% @GaleOdd.least_ear_equality := rfl
example : type_of% @GaleOdd.Release.regular_attains = type_of% @GaleOdd.regular_attains := rfl
