/-
AreaShare/Proof.lean: proofs of the pinned statements of `AreaShare/Statement.lean`.

* V1 (z10, z11, z12): the squared doubled areas and their sum are integers; the kernel evaluates them
  (`decide +kernel`, no `native_decide`), and `dbl_ofInt`, `total_ofInt` carry the values to the reals.
* V2 (averaging bound): sum the inequalities `s * total ≤ dbl ^ 2` over the triples and count the triples.
* V3 (scatter identity): the sum over all ordered triples is six times `total`, and it factors into power sums.
* V4 (integer configurations): a strict inequality survives a small move of the points, so rational points do;
  clearing the denominators multiplies both sides by the same fourth power.
-/
import AreaShare.Statement
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

namespace AreaShare

/-! ### V1: integer arithmetic and the cast -/

/-- Signed doubled area over the integers. -/
def dblZ (p q s : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (s.2 - p.2) - (s.1 - p.1) * (q.2 - p.2)

/-- Sum of all squared doubled areas over the integers. -/
def totalZ {n : ℕ} (z : Fin n → ℤ × ℤ) : ℤ :=
  ∑ t ∈ triples n, dblZ (z t.1) (z t.2.1) (z t.2.2) ^ 2

theorem dbl_ofInt {n : ℕ} (z : Fin n → ℤ × ℤ) (i j k : Fin n) :
    dbl (ofInt z i) (ofInt z j) (ofInt z k) = (dblZ (z i) (z j) (z k) : ℝ) := by
  simp only [dbl, dblZ, ofInt]
  push_cast
  ring

theorem total_ofInt {n : ℕ} (z : Fin n → ℤ × ℤ) : total (ofInt z) = (totalZ z : ℝ) := by
  simp only [total, totalZ, dbl_ofInt]
  push_cast
  rfl

theorem totalZ_z10 : totalZ z10 = 926861733080 := by decide +kernel
theorem totalZ_z11 : totalZ z11 = 13824 := by decide +kernel
theorem totalZ_z12 : totalZ z12 = 82944 := by decide +kernel

/-- The least squared doubled area of `z10` is `446857321 = 21139 ^ 2`. -/
theorem least_z10 : ∀ i j k : Fin 10, i < j → j < k → 446857321 ≤ dblZ (z10 i) (z10 j) (z10 k) ^ 2 := by
  decide +kernel
theorem least_z11 : ∀ i j k : Fin 11, i < j → j < k → 4 ≤ dblZ (z11 i) (z11 j) (z11 k) ^ 2 := by
  decide +kernel
theorem least_z12 : ∀ i j k : Fin 12, i < j → j < k → 16 ≤ dblZ (z12 i) (z12 j) (z12 k) ^ 2 := by
  decide +kernel

/-- A triangle of `z10` with squared doubled area exactly `446857321`. -/
theorem tie_z10 : ∃ t ∈ triples 10, dblZ (z10 t.1) (z10 t.2.1) (z10 t.2.2) ^ 2 = 446857321 :=
  ⟨(1, 4, 7), by decide +kernel, by decide +kernel⟩
/-- A triangle of `z11` with squared doubled area exactly `4`. -/
theorem tie_z11 : ∃ t ∈ triples 11, dblZ (z11 t.1) (z11 t.2.1) (z11 t.2.2) ^ 2 = 4 :=
  ⟨(0, 1, 5), by decide +kernel, by decide +kernel⟩
/-- A triangle of `z12` with squared doubled area exactly `16`. -/
theorem tie_z12 : ∃ t ∈ triples 12, dblZ (z12 t.1) (z12 t.2.1) (z12 t.2.2) ^ 2 = 16 :=
  ⟨(0, 1, 10), by decide +kernel, by decide +kernel⟩

/-- Integer total `T > 0` and integer floor `m`: every `s` with `s * T ≤ m` is feasible. -/
theorem feasible_of_int {n : ℕ} (z : Fin n → ℤ × ℤ) (T m : ℤ) (hT : totalZ z = T) (h0 : 0 < T)
    (hm : ∀ i j k, i < j → j < k → m ≤ dblZ (z i) (z j) (z k) ^ 2) (s : ℝ) (hs : s * T ≤ m) :
    Feasible (ofInt z) s := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [total_ofInt, hT]
    exact_mod_cast h0
  · rw [total_ofInt, hT, dbl_ofInt]
    have hlt := (Finset.mem_filter.1 ht).2
    have h : (m : ℝ) ≤ (dblZ (z t.1) (z t.2.1) (z t.2.2) : ℝ) ^ 2 := by
      exact_mod_cast hm _ _ _ hlt.1 hlt.2
    exact hs.trans h

theorem z10_feasible_proof : Feasible (ofInt z10) (1 / 2075) :=
  feasible_of_int z10 _ _ totalZ_z10 (by norm_num) least_z10 _ (by norm_num)

/-- A floor that is attained: feasibility is exactly `s * T ≤ m`. -/
theorem feasible_iff_of_int {n : ℕ} (z : Fin n → ℤ × ℤ) (T m : ℤ) (hT : totalZ z = T) (h0 : 0 < T)
    (hm : ∀ i j k, i < j → j < k → m ≤ dblZ (z i) (z j) (z k) ^ 2)
    (htie : ∃ t ∈ triples n, dblZ (z t.1) (z t.2.1) (z t.2.2) ^ 2 = m) (s : ℝ) :
    Feasible (ofInt z) s ↔ s * T ≤ m := by
  refine ⟨fun h => ?_, feasible_of_int z T m hT h0 hm s⟩
  obtain ⟨t, ht, hv⟩ := htie
  have h1 := h.2 t ht
  rw [total_ofInt, hT, dbl_ofInt] at h1
  have h2 : (dblZ (z t.1) (z t.2.1) (z t.2.2) : ℝ) ^ 2 = m := by exact_mod_cast hv
  rwa [h2] at h1

theorem z11_exact_proof (s : ℝ) : Feasible (ofInt z11) s ↔ s ≤ 1 / 3456 := by
  rw [feasible_iff_of_int z11 _ _ totalZ_z11 (by norm_num) least_z11 tie_z11]
  push_cast
  constructor <;> intro h <;> linarith

theorem z12_exact_proof (s : ℝ) : Feasible (ofInt z12) s ↔ s ≤ 1 / 5184 := by
  rw [feasible_iff_of_int z12 _ _ totalZ_z12 (by norm_num) least_z12 tie_z12]
  push_cast
  constructor <;> intro h <;> linarith

theorem z11_feasible_proof : Feasible (ofInt z11) (1 / 3456) := (z11_exact_proof _).2 le_rfl
theorem z12_feasible_proof : Feasible (ofInt z12) (1 / 5184) := (z12_exact_proof _).2 le_rfl

/-! ### V2: the averaging bound -/

/-- There are at least `n.choose 3` increasing index triples (every 3-subset is listed by one). -/
theorem choose_le_card_triples (n : ℕ) : n.choose 3 ≤ (triples n).card := by
  have hc : ((Finset.univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_le_card_of_surjOn (fun t : Fin n × Fin n × Fin n => {t.1, t.2.1, t.2.2}) ?_
  intro u hu
  have hu3 : u.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hu)).2
  let e := u.orderEmbOfFin hu3
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  refine ⟨(e 0, e 1, e 2), ?_, ?_⟩
  · simp [triples, h01, h12]
  · have himg : Finset.univ.image e = u := Finset.image_orderEmbOfFin_univ u hu3
    change ({e 0, e 1, e 2} : Finset (Fin n)) = u
    rw [← himg]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]

theorem feasible_le_average_proof {n : ℕ} (_h : 3 ≤ n) (p : Fin n → ℝ × ℝ) (s : ℝ) (hs : Feasible p s) :
    s * (n.choose 3 : ℝ) ≤ 1 := by
  obtain ⟨h0, ht⟩ := hs
  rcases le_or_gt s 0 with hs0 | hs0
  · have : s * (n.choose 3 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (Nat.cast_nonneg _)
    linarith
  · have hsum : ((triples n).card : ℝ) * (s * total p) ≤ total p := by
      have h1 := Finset.card_nsmul_le_sum (triples n)
        (fun t => dbl (p t.1) (p t.2.1) (p t.2.2) ^ 2) (s * total p) ht
      rwa [nsmul_eq_mul] at h1
    have hcard : (n.choose 3 : ℝ) ≤ ((triples n).card : ℝ) := by exact_mod_cast choose_le_card_triples n
    have h2 : (n.choose 3 : ℝ) * (s * total p) ≤ ((triples n).card : ℝ) * (s * total p) :=
      mul_le_mul_of_nonneg_right hcard (mul_pos hs0 h0).le
    have h3 : (s * (n.choose 3 : ℝ)) * total p ≤ 1 * total p := by linarith
    exact le_of_mul_le_mul_right h3 h0

theorem bddAbove_feasible_proof {n : ℕ} (h : 3 ≤ n) :
    BddAbove {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s} := by
  refine ⟨1, ?_⟩
  rintro s ⟨p, hs⟩
  have h1 := feasible_le_average_proof h p s hs
  have hc : (1 : ℝ) ≤ (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos h
  rcases le_or_gt s 0 with hs0 | hs0
  · linarith
  · nlinarith

theorem le_C {n : ℕ} (h : 3 ≤ n) {p : Fin n → ℝ × ℝ} {s : ℝ} (hs : Feasible p s) : s ≤ C n :=
  le_csSup (bddAbove_feasible_proof h) ⟨p, hs⟩

theorem C_ten_proof : (1 : ℝ) / 2075 ≤ C 10 := le_C (by norm_num) z10_feasible_proof
theorem C_eleven_proof : (1 : ℝ) / 3456 ≤ C 11 := le_C (by norm_num) z11_feasible_proof
theorem C_twelve_proof : (1 : ℝ) / 5184 ≤ C 12 := le_C (by norm_num) z12_feasible_proof

/-! ### V3: the scatter identity -/

/-- For a symmetric `f` that vanishes when two indices agree, the sum over all ordered triples is six times
the sum over the increasing ones. -/
theorem sum_all_eq_six {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k, f j i k = f i j k) (h23 : ∀ i j k, f i k j = f i j k) (h0 : ∀ i k, f i i k = 0) :
    ∑ i, ∑ j, ∑ k, f i j k = 6 * ∑ t ∈ triples n, f t.1 t.2.1 t.2.2 := by
  have h0' : ∀ i k, f i k k = 0 := fun i k => by rw [← h12, ← h23]; exact h0 k i
  have h0'' : ∀ i k, f i k i = 0 := fun i k => by rw [← h23]; exact h0 i k
  let g : Fin n → Fin n → Fin n → ℝ := fun i j k => if i < j ∧ j < k then f i j k else 0
  have hT : ∑ t ∈ triples n, f t.1 t.2.1 t.2.2 = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [triples, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  have hpt : ∀ i j k, f i j k = g i j k + g i k j + g j i k + g j k i + g k i j + g k j i := by
    intro i j k
    have e1 : f i k j = f i j k := h23 i j k
    have e2 : f j i k = f i j k := h12 i j k
    have e3 : f j k i = f i j k := by rw [h23, h12]
    have e4 : f k i j = f i j k := by rw [h12, h23]
    have e5 : f k j i = f i j k := by rw [h23, h12, h23]
    simp only [g, e1, e2, e3, e4, e5]
    rcases lt_trichotomy i j with hij | hij | hij <;> rcases lt_trichotomy j k with hjk | hjk | hjk <;>
      rcases lt_trichotomy i k with hik | hik | hik <;>
      first
      | (exfalso; omega)
      | (subst hij; simp [h0])
      | (subst hjk; simp [h0'])
      | (subst hik; simp [h0''])
      | simp [hij, hjk, hik, hij.not_gt, hjk.not_gt, hik.not_gt]
  have s2 : ∑ i, ∑ j, ∑ k, g i k j = ∑ i, ∑ j, ∑ k, g i j k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s3 : ∑ i, ∑ j, ∑ k, g j i k = ∑ i, ∑ j, ∑ k, g i j k := Finset.sum_comm
  have s4 : ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s5 : ∑ i, ∑ j, ∑ k, g k i j = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [← s3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have s6 : ∑ i, ∑ j, ∑ k, g k j i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [← s4]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hT]
  calc ∑ i, ∑ j, ∑ k, f i j k
      = ∑ i, ∑ j, ∑ k, (g i j k + g i k j + g j i k + g j k i + g k i j + g k j i) := by
        simp only [← hpt]
    _ = 6 * ∑ i, ∑ j, ∑ k, g i j k := by
        simp only [Finset.sum_add_distrib, s2, s3, s4, s5, s6]
        ring

/-- Sum of a quadratic polynomial in the two coordinates. -/
theorem sum_quad {n : ℕ} (p : Fin n → ℝ × ℝ) (a b c d e f : ℝ) :
    ∑ i, (a + b * (p i).1 + c * (p i).2 + d * (p i).1 ^ 2 + e * ((p i).1 * (p i).2) + f * (p i).2 ^ 2) =
      n * a + b * ∑ i, (p i).1 + c * ∑ i, (p i).2 + d * ∑ i, (p i).1 ^ 2 + e * ∑ i, (p i).1 * (p i).2
        + f * ∑ i, (p i).2 ^ 2 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem total_eq_scatter_proof {n : ℕ} (p : Fin n → ℝ × ℝ) :
    total p = n * (∑ i, (p i).1 ^ 2) * (∑ i, (p i).2 ^ 2) + 2 * (∑ i, (p i).1) * (∑ i, (p i).2) * (∑ i, (p i).1 * (p i).2)
      - n * (∑ i, (p i).1 * (p i).2) ^ 2 - (∑ i, (p i).1) ^ 2 * (∑ i, (p i).2 ^ 2)
      - (∑ i, (p i).2) ^ 2 * (∑ i, (p i).1 ^ 2) := by
  have h6 := sum_all_eq_six (fun i j k => dbl (p i) (p j) (p k) ^ 2)
    (fun i j k => by simp only [dbl]; ring) (fun i j k => by simp only [dbl]; ring)
    (fun i k => by simp only [dbl]; ring)
  change _ = 6 * total p at h6
  have q := sum_quad p
  generalize (∑ i, (p i).1) = X at q ⊢
  generalize (∑ i, (p i).2) = Y at q ⊢
  generalize (∑ i, (p i).1 ^ 2) = XX at q ⊢
  generalize (∑ i, (p i).1 * (p i).2) = XY at q ⊢
  generalize (∑ i, (p i).2 ^ 2) = YY at q ⊢
  have k1 : ∀ i j, ∑ k, dbl (p i) (p j) (p k) ^ 2 =
      n * ((p i).1 * (p j).2 - (p j).1 * (p i).2) ^ 2
        + 2 * ((p i).1 * (p j).2 - (p j).1 * (p i).2) * ((p i).2 - (p j).2) * X
        + 2 * ((p i).1 * (p j).2 - (p j).1 * (p i).2) * ((p j).1 - (p i).1) * Y
        + ((p i).2 - (p j).2) ^ 2 * XX
        + 2 * ((p i).2 - (p j).2) * ((p j).1 - (p i).1) * XY
        + ((p j).1 - (p i).1) ^ 2 * YY := by
    intro i j
    rw [← q]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dbl]
    ring
  have k2 : ∀ i, ∑ j, ∑ k, dbl (p i) (p j) (p k) ^ 2 =
      n * (XX * (p i).2 ^ 2 - 2 * XY * (p i).1 * (p i).2 + YY * (p i).1 ^ 2)
        + (-2 * X * (p i).2 ^ 2 + 2 * XY * (p i).2 + 2 * Y * (p i).1 * (p i).2 - 2 * YY * (p i).1) * X
        + (2 * X * (p i).1 * (p i).2 - 2 * XX * (p i).2 + 2 * XY * (p i).1 - 2 * Y * (p i).1 ^ 2) * Y
        + (-2 * Y * (p i).2 + YY + n * (p i).2 ^ 2) * XX
        + (2 * X * (p i).2 - 2 * XY + 2 * Y * (p i).1 - 2 * n * (p i).1 * (p i).2) * XY
        + (-2 * X * (p i).1 + XX + n * (p i).1 ^ 2) * YY := by
    intro i
    rw [← q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [k1]
    ring
  have k3 : ∑ i, ∑ j, ∑ k, dbl (p i) (p j) (p k) ^ 2 =
      n * (2 * (XX * YY - XY ^ 2)) + (-4 * (X * YY - XY * Y)) * X + (4 * (X * XY - XX * Y)) * Y
        + (2 * (YY * n - Y ^ 2)) * XX + (-4 * (XY * n - X * Y)) * XY + (2 * (XX * n - X ^ 2)) * YY := by
    rw [← q]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [k2]
    ring
  rw [k3] at h6
  linear_combination (-1 / 6 : ℝ) * h6

/-! ### V4: integer configurations lose nothing -/

theorem continuous_dbl {n : ℕ} (i j k : Fin n) :
    Continuous fun q : Fin n → ℝ × ℝ => dbl (q i) (q j) (q k) := by
  unfold dbl
  fun_prop

theorem continuous_total {n : ℕ} : Continuous fun q : Fin n → ℝ × ℝ => total q := by
  unfold total
  exact continuous_finsetSum _ fun t _ => (continuous_dbl t.1 t.2.1 t.2.2).pow 2

/-- A configuration with rational coordinates, read in the real plane. -/
def ofRat {n : ℕ} (r : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((r i).1, (r i).2)

theorem denseRange_ofRat {n : ℕ} : DenseRange (ofRat : (Fin n → ℚ × ℚ) → Fin n → ℝ × ℝ) := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact DenseRange.piMap fun _ : Fin n => h1

/-- A feasible share is approached by rational configurations. -/
theorem exists_rat {n : ℕ} (p : Fin n → ℝ × ℝ) (s s' : ℝ) (hp : Feasible p s) (hs : s' < s) :
    ∃ r : Fin n → ℚ × ℚ, Feasible (ofRat r) s' := by
  let U : Set (Fin n → ℝ × ℝ) :=
    {q | 0 < total q} ∩ ⋂ t ∈ triples n, {q | s' * total q < dbl (q t.1) (q t.2.1) (q t.2.2) ^ 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_total).inter
      (isOpen_biInter_finset fun t _ =>
        isOpen_lt (continuous_const.mul continuous_total) ((continuous_dbl t.1 t.2.1 t.2.2).pow 2))
  have hpU : p ∈ U :=
    ⟨hp.1, Set.mem_iInter₂.2 fun t ht => (mul_lt_mul_of_pos_right hs hp.1).trans_le (hp.2 t ht)⟩
  obtain ⟨r, hr⟩ := denseRange_ofRat.exists_mem_open hU ⟨p, hpU⟩
  exact ⟨r, hr.1, fun t ht => (Set.mem_iInter₂.1 hr.2 t ht).le⟩

/-- Multiplying by a multiple of the denominator gives an integer. -/
theorem exists_int_mul (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ m : ℤ, (m : ℝ) = N * (q : ℝ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨q.num * k, ?_⟩
  have h1 : (q * q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  have h2 : (q : ℝ) * q.den = q.num := by exact_mod_cast h1
  push_cast
  rw [← h2]
  ring

/-- Scaling by `N ≠ 0` does not change feasibility. -/
theorem feasible_scale {n : ℕ} (p : Fin n → ℝ × ℝ) (s N : ℝ) (hN : 0 < N) (hp : Feasible p s) :
    Feasible (fun i => (N * (p i).1, N * (p i).2)) s := by
  have hd : ∀ i j k, dbl (N * (p i).1, N * (p i).2) (N * (p j).1, N * (p j).2) (N * (p k).1, N * (p k).2) ^ 2
      = N ^ 4 * dbl (p i) (p j) (p k) ^ 2 := by
    intro i j k
    simp only [dbl]
    ring
  have ht : total (fun i => (N * (p i).1, N * (p i).2)) = N ^ 4 * total p := by
    simp only [total, hd, Finset.mul_sum]
  refine ⟨?_, fun t h => ?_⟩
  · rw [ht]
    exact mul_pos (pow_pos hN 4) hp.1
  · rw [ht, hd]
    have h1 := mul_le_mul_of_nonneg_left (hp.2 t h) (pow_pos hN 4).le
    linarith

/-- A share feasible for a rational configuration is feasible for an integer one. -/
theorem exists_int_of_rat {n : ℕ} (r : Fin n → ℚ × ℚ) (s : ℝ) (hr : Feasible (ofRat r) s) :
    ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s := by
  let N : ℕ := ∏ i, (r i).1.den * (r i).2.den
  have hN : 0 < N := Finset.prod_pos fun i _ => Nat.mul_pos (r i).1.den_pos (r i).2.den_pos
  have hdvd : ∀ i, (r i).1.den * (r i).2.den ∣ N := fun i =>
    Finset.dvd_prod_of_mem (fun i => (r i).1.den * (r i).2.den) (Finset.mem_univ i)
  choose a ha using fun i => exists_int_mul (r i).1 N ((Nat.dvd_mul_right _ _).trans (hdvd i))
  choose b hb using fun i => exists_int_mul (r i).2 N ((Nat.dvd_mul_left _ _).trans (hdvd i))
  refine ⟨fun i => (a i, b i), ?_⟩
  have he : ofInt (fun i => (a i, b i)) = fun i => ((N : ℝ) * (ofRat r i).1, (N : ℝ) * (ofRat r i).2) := by
    funext i
    simp only [ofInt, ofRat, ha, hb]
  rw [he]
  exact feasible_scale _ s N (by exact_mod_cast hN) hr

/-- The integer points `(i, i ^ 2)` are not all collinear once `n ≥ 3`, so `0` is feasible for them. -/
theorem parabola_feasible {n : ℕ} (h : 3 ≤ n) :
    Feasible (ofInt fun i : Fin n => ((i : ℤ), (i : ℤ) ^ 2)) 0 := by
  refine ⟨?_, fun t _ => by rw [zero_mul]; positivity⟩
  have hm : ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) : Fin n × Fin n × Fin n) ∈ triples n := by
    simp [triples]
  refine Finset.sum_pos' (fun t _ => by positivity) ⟨_, hm, ?_⟩
  simp only [dbl, ofInt]
  norm_num

theorem C_eq_integer_sup_proof {n : ℕ} (h : 3 ≤ n) :
    C n = sSup {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s} := by
  have hsub : {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s} ⊆
      {s : ℝ | ∃ p : Fin n → ℝ × ℝ, Feasible p s} := fun s ⟨z, hz⟩ => ⟨ofInt z, hz⟩
  have hne : {s : ℝ | ∃ z : Fin n → ℤ × ℤ, Feasible (ofInt z) s}.Nonempty := ⟨0, _, parabola_feasible h⟩
  have hbd := bddAbove_feasible_proof h
  refine le_antisymm (csSup_le (hne.mono hsub) ?_) (csSup_le_csSup hbd hne hsub)
  rintro s ⟨p, hp⟩
  refine le_of_forall_lt_imp_le_of_dense fun s' hs' => ?_
  obtain ⟨r, hr⟩ := exists_rat p s s' hp hs'
  exact le_csSup (hbd.mono hsub) (exists_int_of_rat r s' hr)

end AreaShare
