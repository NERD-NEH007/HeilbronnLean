/-
ComplexTriangle/Proof.lean: proofs of every theorem pinned in `ComplexTriangle/Statement.lean`.
The rectangular Cauchy-Binet identity comes from `RectangularCB` (copied unchanged from FramesLean v1.6.0b).
-/
import ComplexTriangle.Statement
import RectangularCB.Complex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace ComplexTriangle.Proof
open Matrix ComplexTriangle Finset
open scoped ComplexConjugate

/-! ### Preliminaries on determinants of points -/

/-- A complex number whose real and imaginary parts are at most `r` has squared modulus at most `2 r ^ 2`. -/
theorem norm_sq_le {z : ℂ} {r : ℝ} (h1 : |z.re| ≤ r) (h2 : |z.im| ≤ r) : ‖z‖ ^ 2 ≤ 2 * r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have a := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have b := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith

/-- `q` lies within `r` of `p` in each of the four real coordinates. -/
def Near (r : ℝ) (p q : ℂ × ℂ) : Prop :=
  (|(q.1 - p.1).re| ≤ r ∧ |(q.1 - p.1).im| ≤ r) ∧ (|(q.2 - p.2).re| ≤ r ∧ |(q.2 - p.2).im| ≤ r)

theorem norm_cdet_le {r : ℝ} {p q s : ℂ × ℂ} (hq : Near r p q) (hs : Near r p s) :
    ‖cdet p q s‖ ≤ 4 * r ^ 2 := by
  have h1 := norm_sq_le hq.1.1 hq.1.2
  have h2 := norm_sq_le hq.2.1 hq.2.2
  have h3 := norm_sq_le hs.1.1 hs.1.2
  have h4 := norm_sq_le hs.2.1 hs.2.2
  have h := norm_sub_le ((q.1 - p.1) * (s.2 - p.2)) ((s.1 - p.1) * (q.2 - p.2))
  rw [norm_mul, norm_mul] at h
  unfold cdet
  nlinarith [sq_nonneg (‖q.1 - p.1‖ - ‖s.2 - p.2‖), sq_nonneg (‖s.1 - p.1‖ - ‖q.2 - p.2‖)]

theorem near_of_box {p q : ℂ × ℂ} (hp : p ∈ box) (hq : q ∈ box) : Near 1 p q := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := hp
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩⟩ := hq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.sub_re, Complex.sub_im] <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_cdet_le_four {p q s : ℂ × ℂ} (hp : p ∈ box) (hq : q ∈ box) (hs : s ∈ box) :
    ‖cdet p q s‖ ≤ 4 := by
  simpa using norm_cdet_le (near_of_box hp hq) (near_of_box hp hs)

/-! ### H1 -/

theorem triangleFloor_bddAbove {m : ℕ} (h : 3 ≤ m) : BddAbove {t | TriangleFloor m t} := by
  refine ⟨4, ?_⟩
  rintro t ⟨p, hp, ht⟩
  exact (ht ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)).trans
    (norm_cdet_le_four (hp _) (hp _) (hp _))

theorem triangleFloor_zero (m : ℕ) : TriangleFloor m 0 :=
  ⟨fun _ => (0, 0), fun _ => by simp [box], fun _ _ _ _ _ => norm_nonneg _⟩

theorem le_D {m : ℕ} (h : 3 ≤ m) {t : ℝ} (ht : TriangleFloor m t) : t ≤ D m :=
  le_csSup (triangleFloor_bddAbove h) ht

theorem D_le {m : ℕ} {x : ℝ} (h : ∀ t, TriangleFloor m t → t ≤ x) : D m ≤ x :=
  csSup_le ⟨0, triangleFloor_zero m⟩ h

theorem D_nonneg {m : ℕ} (h : 3 ≤ m) : 0 ≤ D m := le_D h (triangleFloor_zero m)

/-- The points `(j / m, (j / m) ^ 2)` of the parabola have all determinants at least `1 / m ^ 3`. -/
theorem triangleFloor_parabola {m : ℕ} (h : 0 < m) : TriangleFloor m (1 / (m : ℝ) ^ 3) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  refine ⟨fun j => (((j : ℝ) / m : ℝ), (((j : ℝ) / m) ^ 2 : ℝ)), fun j => ?_, fun i j k hij hjk => ?_⟩
  · have hj : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast j.2.le
    have h0 : 0 ≤ ((j : ℕ) : ℝ) / m := by positivity
    have h1 : ((j : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm).2 hj
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im] <;> first | positivity | norm_num
    · exact h1
    · first | exact pow_le_one₀ h0 h1 | (rw [← abs_of_nonneg h0] at h1; simpa using h1)
  · have e : cdet (((((i : ℕ) : ℝ) / m : ℝ) : ℂ), ((((i : ℕ) : ℝ) / m) ^ 2 : ℝ))
        ((((j : ℕ) : ℝ) / m : ℝ), ((((j : ℕ) : ℝ) / m) ^ 2 : ℝ))
        ((((k : ℕ) : ℝ) / m : ℝ), ((((k : ℕ) : ℝ) / m) ^ 2 : ℝ)) =
        (((((j : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (j : ℕ)) / (m : ℝ) ^ 3 : ℝ) : ℂ) := by
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      unfold cdet
      push_cast
      field_simp
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have a1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      linarith
    have a2 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) - (j : ℕ) := by
      have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
      linarith
    have a3 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) - (i : ℕ) := by linarith
    refine le_trans ?_ (le_abs_self _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a3) a2

/-- The explicit lower bound from the parabola. -/
theorem D_ge_cube {m : ℕ} (h : 3 ≤ m) : 1 / (m : ℝ) ^ 3 ≤ D m := le_D h (triangleFloor_parabola (by omega))

theorem D_pos {m : ℕ} (h : 3 ≤ m) : 0 < D m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact lt_of_lt_of_le (by positivity) (D_ge_cube h)

theorem D_antitone {a b : ℕ} (ha : 3 ≤ a) (h : a ≤ b) : D b ≤ D a := by
  refine D_le fun t ⟨p, hp, ht⟩ => le_D ha ⟨fun i => p (Fin.castLE h i), fun i => hp _, fun i j k hij hjk => ?_⟩
  exact ht _ _ _ (by simpa using hij) (by simpa using hjk)

theorem colSet_nonempty {n : ℕ} (h : 3 ≤ n) : Nonempty (RectangularCB.ColSet 3 (Fin n)) :=
  ⟨⟨Finset.univ.map (Fin.castLEEmb h), by simp⟩⟩

/-- Every floor of the squared minors of a Parseval frame is at most `1`. -/
theorem minorFloor_le_one {n : ℕ} (h : 3 ≤ n) {t : ℝ} (ht : MinorFloor n t) : t ≤ 1 := by
  obtain ⟨F, hF, ht⟩ := ht
  obtain ⟨s⟩ := colSet_nonempty h
  rw [← RectangularCB.sum_normSq_parseval F hF]
  refine (ht (RectangularCB.cols s)).trans ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f := fun s => Complex.normSq (F.submatrix id (RectangularCB.cols s)).det)
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)

theorem minorFloor_bddAbove {n : ℕ} (h : 3 ≤ n) : BddAbove {t | MinorFloor n t} :=
  ⟨1, fun _ ht => minorFloor_le_one h ht⟩

theorem le_M {n : ℕ} (h : 3 ≤ n) {t : ℝ} (ht : MinorFloor n t) : t ≤ M n :=
  le_csSup (minorFloor_bddAbove h) ht

/-! ### H2 -/

/-- A Hermitian `3 × 3` matrix with positive leading minors is brought to the identity by a congruence. -/
theorem exists_whitening {a b c m d : ℝ} {p q r : ℂ} (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hm' : (a : ℂ) * b - p * conj p = m)
    (hd' : (!![(a : ℂ), p, q; conj p, b, r; conj q, conj r, c]).det = d) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A * !![(a : ℂ), p, q; conj p, b, r; conj q, conj r, c] * Aᴴ = 1 := by
  have key : ∀ u : ℝ, 0 < u → ∃ x : ℝ, (x : ℂ) * x * u = 1 := by
    intro u hu
    refine ⟨(Real.sqrt u)⁻¹, ?_⟩
    have : (Real.sqrt u)⁻¹ * (Real.sqrt u)⁻¹ * u = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hu.le, inv_mul_cancel₀ hu.ne']
    exact_mod_cast this
  obtain ⟨x, hx⟩ := key a ha
  obtain ⟨y, hy⟩ := key (a * m) (by positivity)
  obtain ⟨z, hz⟩ := key (m * d) (by positivity)
  push_cast at hy hz
  rw [Matrix.det_fin_three] at hd'
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_fin_one] at hd'
  refine ⟨!![(x : ℂ), 0, 0; -y * conj p, y * a, 0;
    z * (conj p * conj r - b * conj q), z * (p * conj q - a * conj r), z * (a * b - p * conj p)], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · linear_combination hx
  · ring
  · ring
  · exact Or.inl (by ring)
  · linear_combination hy + y * y * a * hm'
  · ring
  · exact Or.inl (by ring)
  · ring
  · linear_combination hz + z * z * d * hm' + z * z * (a * b - p * conj p) * hd'

/-- The `3 × n` matrix with columns `(1, z, w)`. -/
def pts {n : ℕ} (p : Fin n → ℂ × ℂ) : Matrix (Fin 3) (Fin n) ℂ :=
  Matrix.of ![fun _ => 1, fun j => (p j).1, fun j => (p j).2]

theorem det_pts {n : ℕ} (p : Fin n → ℂ × ℂ) (c : Fin 3 → Fin n) :
    ((pts p).submatrix id c).det = cdet (p (c 0)) (p (c 1)) (p (c 2)) := by
  rw [Matrix.det_fin_three]
  simp [pts, cdet]
  ring

/-- `∑ |n z_j - ∑ z| ^ 2 = n (n ∑ |z| ^ 2 - |∑ z| ^ 2)`. -/
theorem lagrange {n : ℕ} (z : Fin n → ℂ) :
    ∑ j, Complex.normSq (n * z j - ∑ i, z i) =
      n * (n * ∑ j, Complex.normSq (z j) - Complex.normSq (∑ i, z i)) := by
  have h : ((∑ j, Complex.normSq (n * z j - ∑ i, z i) : ℝ) : ℂ) =
      ((n * (n * ∑ j, Complex.normSq (z j) - Complex.normSq (∑ i, z i)) : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj, map_sub, map_mul, Complex.conj_natCast, map_sum]
    set S := ∑ i, z i with hS
    have hS' : ∑ i, conj (z i) = conj S := by rw [hS, map_sum]
    rw [hS']
    have : ∀ j, (n * z j - S) * (n * conj (z j) - conj S) =
        n * n * (z j * conj (z j)) - n * conj S * z j - n * S * conj (z j) + S * conj S := by
      intro j; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hS', ← hS, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  exact_mod_cast h

theorem submatrix_mul_id {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ) (U : Matrix (Fin 3) (Fin n) ℂ) (c : Fin 3 → Fin n) :
    (A * U).submatrix id c = A * U.submatrix id c := by
  ext i j
  simp [Matrix.mul_apply]

/-- Points with least determinant `t > 0` give a Parseval frame with least squared minor at least `t ^ 2 / (16 (n choose 3))`. -/
theorem minorFloor_of_triangleFloor {n : ℕ} (h : 3 ≤ n) {t : ℝ} (ht : 0 < t) (H : TriangleFloor n t) :
    MinorFloor n (t ^ 2 / (16 * (n.choose 3 : ℝ))) := by
  obtain ⟨p, hp, hT⟩ := H
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos h
  have lo : ∀ c : Fin 3 ↪o Fin n, t ^ 2 ≤ Complex.normSq ((pts p).submatrix id c).det := by
    intro c
    rw [det_pts, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ ht.le (hT _ _ _ (c.strictMono (by decide)) (c.strictMono (by decide))) 2
  have hi : ∀ c : Fin 3 ↪o Fin n, Complex.normSq ((pts p).submatrix id c).det ≤ 16 := by
    intro c
    rw [det_pts, Complex.normSq_eq_norm_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_cdet_le_four (hp (c 0)) (hp (c 1)) (hp (c 2))) 2
    norm_num at this ⊢
    exact this
  set d : ℝ := ∑ s : RectangularCB.ColSet 3 (Fin n), Complex.normSq ((pts p).submatrix id (RectangularCB.cols s)).det
    with hd
  have card : (Finset.univ : Finset (RectangularCB.ColSet 3 (Fin n))).card = n.choose 3 := by
    rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
  have d_le : d ≤ 16 * n.choose 3 := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun s => Complex.normSq ((pts p).submatrix id (RectangularCB.cols s)).det) 16 (fun s _ => hi _)
    rw [card, nsmul_eq_mul] at this
    linarith
  have d_pos : 0 < d := by
    have := Finset.card_nsmul_le_sum Finset.univ
      (fun s => Complex.normSq ((pts p).submatrix id (RectangularCB.cols s)).det) (t ^ 2) (fun s _ => lo _)
    rw [card, nsmul_eq_mul] at this
    exact lt_of_lt_of_le (by positivity) this
  have hdet : (d : ℂ) = (pts p * (pts p)ᴴ).det := RectangularCB.sum_normSq (pts p)
  -- the entries of the Gram matrix
  set b : ℝ := ∑ j, Complex.normSq (p j).1 with hb
  set c : ℝ := ∑ j, Complex.normSq (p j).2 with hc
  set r : ℂ := ∑ j, (p j).1 * conj (p j).2 with hr
  set u : ℂ := ∑ j, conj (p j).1 with hu
  set v : ℂ := ∑ j, conj (p j).2 with hv
  have hG : pts p * (pts p)ᴴ = !![((n : ℝ) : ℂ), u, v; conj u, b, r; conj v, conj r, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pts, Matrix.mul_apply, hb, hc, hr, hu, hv, Complex.mul_conj, mul_comm]
  have hm0 : ∃ j, (n : ℂ) * (p j).1 - ∑ i, (p i).1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have eq : ∀ i j, (p i).1 = (p j).1 := by
      intro i j
      have := (sub_eq_zero.1 (hcon i)).trans (sub_eq_zero.1 (hcon j)).symm
      exact mul_left_cancel₀ hn' this
    have := hT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    rw [cdet, eq ⟨1, by omega⟩ ⟨0, by omega⟩, eq ⟨2, by omega⟩ ⟨0, by omega⟩] at this
    simp at this
    linarith
  have hm : 0 < (n : ℝ) * b - Complex.normSq (∑ i, (p i).1) := by
    obtain ⟨j, hj⟩ := hm0
    have h1 : 0 < ∑ j, Complex.normSq ((n : ℂ) * (p j).1 - ∑ i, (p i).1) :=
      Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hj⟩
    rw [lagrange fun j => (p j).1] at h1
    exact pos_of_mul_pos_right h1 hn.le
  obtain ⟨A, hA⟩ := exists_whitening (a := n) (b := b) (c := c) (p := u) (q := v) (r := r) hn hm d_pos
    (by
      have : u = conj (∑ i, (p i).1) := by rw [hu, map_sum]
      rw [this, Complex.conj_conj, mul_comm (conj _), Complex.mul_conj]
      push_cast
      ring)
    (by rw [← hG, ← hdet])
  rw [← hG] at hA
  refine ⟨A * pts p, ?_, fun c => ?_⟩
  · rw [Matrix.conjTranspose_mul, ← hA]
    simp only [Matrix.mul_assoc]
  · have hAd : Complex.normSq A.det * d = 1 := by
      have := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_mul, ← hdet, Matrix.det_conjTranspose, Matrix.det_one] at this
      have h2 : ((Complex.normSq A.det * d : ℝ) : ℂ) = 1 := by
        push_cast
        rw [← Complex.mul_conj, ← this]
        simp only [starRingEnd_apply]
        ring
      exact_mod_cast h2
    rw [submatrix_mul_id, Matrix.det_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul]
    have e : Complex.normSq A.det = 1 / d := by
      rw [eq_div_iff d_pos.ne']; exact hAd
    rw [e, one_div_mul_eq_div]
    exact div_le_div₀ (Complex.normSq_nonneg _) (lo c) d_pos d_le

theorem M_nonempty {n : ℕ} (h : 3 ≤ n) : ∃ t, 0 < t ∧ MinorFloor n t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos h
  exact ⟨_, by positivity, minorFloor_of_triangleFloor h (t := 1 / (n : ℝ) ^ 3) (by positivity)
    (triangleFloor_parabola (by omega))⟩

theorem M_pos {n : ℕ} (h : 3 ≤ n) : 0 < M n := by
  obtain ⟨t, h0, ht⟩ := M_nonempty h
  exact h0.trans_le (le_M h ht)

theorem M_ge {n : ℕ} (h : 3 ≤ n) : D n ^ 2 / (16 * (n.choose 3 : ℝ)) ≤ M n := by
  have hC : (0 : ℝ) < 16 * (n.choose 3 : ℝ) := by
    have : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos h
    positivity
  have hD : D n ≤ Real.sqrt (M n * (16 * (n.choose 3 : ℝ))) := by
    refine D_le fun t ht => ?_
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le ((div_le_iff₀ hC).1 (le_M h (minorFloor_of_triangleFloor h h0 ht)))
  rw [div_le_iff₀ hC]
  calc D n ^ 2 ≤ Real.sqrt (M n * (16 * (n.choose 3 : ℝ))) ^ 2 := pow_le_pow_left₀ (D_nonneg h) hD 2
    _ = _ := Real.sq_sqrt (mul_nonneg (M_pos h).le hC.le)

/-! ### H3 -/

/-- The increasing triple `a < b < c` as an order embedding. -/
def triple {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b, c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    exact hab.trans hbc)

/-- The map of the closed unit disc into the unit square of `ℂ`. -/
noncomputable def shrink (z : ℂ) : ℂ := (z + (1 + Complex.I)) / 2

theorem shrink_mem {z : ℂ} (h : ‖z‖ ≤ 1) :
    (0 ≤ (shrink z).re ∧ (shrink z).re ≤ 1) ∧ (0 ≤ (shrink z).im ∧ (shrink z).im ≤ 1) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans h)
  have e1 : (shrink z).re = (z.re + 1) / 2 := by simp [shrink]
  have e2 : (shrink z).im = (z.im + 1) / 2 := by simp [shrink]
  rw [e1, e2]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The point of the box attached to the column `f` whose largest entry is in row `r`. -/
noncomputable def chart (f : Fin 3 → ℂ) (r : Fin 3) : ℂ × ℂ := (shrink (f (r + 1) / f r), shrink (f (r + 2) / f r))

theorem chart_mem {f : Fin 3 → ℂ} {r : Fin 3} (h : ∀ s, ‖f s‖ ≤ ‖f r‖) : chart f r ∈ box := by
  have key : ∀ s, ‖f s / f r‖ ≤ 1 := fun s => by
    rw [norm_div]; exact div_le_one_of_le₀ (h s) (norm_nonneg _)
  exact ⟨(shrink_mem (key _)).1, (shrink_mem (key _)).2, (shrink_mem (key _)).1, (shrink_mem (key _)).2⟩

/-- In the chart each determinant is divided by `4` and by the three leading entries. -/
theorem det_chart (G : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3) (h : ∀ j s, ‖G s j‖ ≤ ‖G r j‖) :
    G.det = 4 * (G r 0 * G r 1 * G r 2) *
      cdet (chart (fun s => G s 0) r) (chart (fun s => G s 1) r) (chart (fun s => G s 2) r) := by
  have key : ∀ j s, G s j = G r j * (G s j / G r j) := by
    intro j s
    by_cases h0 : G r j = 0
    · have := h j s
      rw [h0, norm_zero] at this
      rw [h0, norm_le_zero_iff.1 this]; simp
    · field_simp
  have k1 := fun j => key j (r + 1)
  have k2 := fun j => key j (r + 2)
  simp only [chart, shrink, cdet]
  generalize hx : (fun j => G (r + 1) j / G r j) = x at *
  generalize hy : (fun j => G (r + 2) j / G r j) = y at *
  have hx' : ∀ j, G (r + 1) j / G r j = x j := fun j => congrFun hx j
  have hy' : ∀ j, G (r + 2) j / G r j = y j := fun j => congrFun hy j
  simp only [hx', hy'] at k1 k2 ⊢
  rw [Matrix.det_fin_three]
  fin_cases r
  · have a : ∀ j, G 1 j = G 0 j * x j := k1
    have b : ∀ j, G 2 j = G 0 j * y j := k2
    simp only [a, b, Fin.zero_eta]
    ring
  · have a : ∀ j, G 2 j = G 1 j * x j := k1
    have b : ∀ j, G 0 j = G 1 j * y j := k2
    simp only [a, b, Fin.mk_one]
    ring
  · have a : ∀ j, G 0 j = G 2 j * x j := k1
    have b : ∀ j, G 1 j = G 2 j * y j := k2
    simp only [a, b, Fin.reduceFinMk]
    ring

/-- At least `n / 6` columns of a Parseval frame are short and share the row of a largest entry. -/
theorem exists_short_columns {n : ℕ} (hn : 0 < n) (F : Matrix (Fin 3) (Fin n) ℂ) (hF : F * Fᴴ = 1) :
    ∃ (r : Fin 3) (e : Fin (n / 6) ↪o Fin n), ∀ i,
      (∀ s, ‖F s (e i)‖ ≤ ‖F r (e i)‖) ∧ ‖F r (e i)‖ ^ 2 ≤ 6 / n := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let w : Fin n → ℝ := fun j => ∑ s, ‖F s j‖ ^ 2
  have hw0 : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg fun _ _ => by positivity
  have hw : ∑ j, w j = 3 := by
    have h1 : ∀ s, ∑ j, ‖F s j‖ ^ 2 = 1 := by
      intro s
      have := congrFun (congrFun hF s) s
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      have h2 : ((∑ j, ‖F s j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← this]; push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_apply, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
      exact_mod_cast h2
    show ∑ j, ∑ s, ‖F s j‖ ^ 2 = 3
    rw [Finset.sum_comm]; simp [h1]
  let S : Finset (Fin n) := Finset.univ.filter fun j => w j ≤ 6 / n
  have hS : n ≤ 2 * S.card := by
    have h1 : (Sᶜ.card : ℝ) * (6 / n) ≤ 3 := by
      rw [← hw, ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum Sᶜ w (6 / n) fun j hj => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw0 j)
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hj.le
    have h2 : (2 * Sᶜ.card : ℝ) ≤ n := by
      rw [mul_div_assoc', div_le_iff₀ hn'] at h1; linarith
    have h3 : 2 * Sᶜ.card ≤ n := by exact_mod_cast h2
    have h4 := Finset.card_compl_add_card S
    rw [Fintype.card_fin] at h4
    omega
  have hρ : ∀ j, ∃ r, ∀ s, ‖F s j‖ ≤ ‖F r j‖ := fun j => Finite.exists_max fun s => ‖F s j‖
  choose ρ hρ using hρ
  obtain ⟨r, hr⟩ : ∃ r, n / 6 ≤ (S.filter fun j => ρ j = r).card := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := ρ) (fun _ _ => by simp)
    rw [Fin.sum_univ_three] at h1
    have a := hcon 0
    have b := hcon 1
    have c := hcon 2
    omega
  refine ⟨r, Finset.orderEmbOfCardLe _ hr, fun i => ?_⟩
  have hi := Finset.orderEmbOfCardLe_mem _ hr i
  rw [Finset.mem_filter] at hi
  obtain ⟨h1, h2⟩ := hi
  rw [Finset.mem_filter] at h1
  refine ⟨fun s => by have := hρ (Finset.orderEmbOfCardLe _ hr i) s; rwa [h2] at this, le_trans ?_ h1.2⟩
  exact Finset.single_le_sum (f := fun s => ‖F s _‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ r)

theorem triangleFloor_of_minorFloor {n : ℕ} (hn : 0 < n) {t : ℝ} (H : MinorFloor n t) :
    TriangleFloor (n / 6) (Real.sqrt (t / (16 * (6 / (n : ℝ)) ^ 3))) := by
  obtain ⟨F, hF, ht⟩ := H
  obtain ⟨r, e, he⟩ := exists_short_columns hn F hF
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => chart (fun s => F s (e i)) r, fun i => chart_mem (he i).1, fun i j k hij hjk => ?_⟩
  rw [Real.sqrt_le_left (norm_nonneg _), div_le_iff₀ (by positivity)]
  have hdet := det_chart (F.submatrix id (triple (e i) (e j) (e k) (e.strictMono hij) (e.strictMono hjk))) r (by
    intro l s
    fin_cases l
    · exact (he i).1 s
    · exact (he j).1 s
    · exact (he k).1 s)
  have h1 := ht (triple (e i) (e j) (e k) (e.strictMono hij) (e.strictMono hjk))
  rw [hdet, norm_mul, norm_mul, norm_mul, norm_mul] at h1
  refine h1.trans ?_
  change (‖(4 : ℂ)‖ * (‖F r (e i)‖ * ‖F r (e j)‖ * ‖F r (e k)‖) *
    ‖cdet (chart (fun s => F s (e i)) r) (chart (fun s => F s (e j)) r) (chart (fun s => F s (e k)) r)‖) ^ 2 ≤ _
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h6 : ‖F r (e i)‖ ^ 2 * ‖F r (e j)‖ ^ 2 * ‖F r (e k)‖ ^ 2 ≤ (6 / (n : ℝ)) ^ 3 := by
    rw [show (6 / (n : ℝ)) ^ 3 = 6 / n * (6 / n) * (6 / n) by ring]
    exact mul_le_mul (mul_le_mul (he i).2 (he j).2 (by positivity) (by positivity)) (he k).2 (by positivity)
      (by positivity)
  rw [h4]
  calc _ = 16 * (‖F r (e i)‖ ^ 2 * ‖F r (e j)‖ ^ 2 * ‖F r (e k)‖ ^ 2) *
        ‖cdet (chart (fun s => F s (e i)) r) (chart (fun s => F s (e j)) r) (chart (fun s => F s (e k)) r)‖ ^ 2 := by
        ring
    _ ≤ 16 * (6 / (n : ℝ)) ^ 3 * _ := by gcongr
    _ = _ := by ring

theorem M_le {n : ℕ} (h : 18 ≤ n) : M n ≤ 16 * (6 / (n : ℝ)) ^ 3 * D (n / 6) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : 3 ≤ n / 6 := by omega
  obtain ⟨t₀, _, ht₀⟩ := M_nonempty (n := n) (by omega)
  refine csSup_le ⟨t₀, ht₀⟩ fun t ht => ?_
  rcases le_or_gt t 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_D h3 (triangleFloor_of_minorFloor (by omega) ht)) 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at h1
    linarith

/-! ### H4 -/

/-- The cell of `x ∈ [0, 1]` among `k` intervals of length `1 / k`. -/
noncomputable def cell (k : ℕ) (hk : 0 < k) (x : ℝ) : Fin k := ⟨min ⌊(k : ℝ) * x⌋₊ (k - 1), by omega⟩

theorem cell_spec {k : ℕ} (hk : 0 < k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((cell k hk x : ℕ) : ℝ) ≤ k * x ∧ k * x ≤ ((cell k hk x : ℕ) : ℝ) + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a := Nat.floor_le (mul_nonneg hk'.le h0)
  have b := (Nat.lt_floor_add_one ((k : ℝ) * x)).le
  show ((min ⌊(k : ℝ) * x⌋₊ (k - 1) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((min ⌊(k : ℝ) * x⌋₊ (k - 1) : ℕ) : ℝ) + 1
  rcases le_total ⌊(k : ℝ) * x⌋₊ (k - 1) with h | h
  · rw [min_eq_left h]; exact ⟨a, b⟩
  · rw [min_eq_right h]
    refine ⟨le_trans (by exact_mod_cast h) a, ?_⟩
    have : (((k - 1 : ℕ) : ℝ)) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
    rw [this]; nlinarith

theorem cell_close {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : cell k hk x = cell k hk y) : |y - x| ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a := cell_spec hk hx0 hx1
  have b := cell_spec hk hy0 hy1
  rw [h] at a
  have : |y - x| * k ≤ 1 := by
    rw [← abs_of_pos hk', ← abs_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact (le_div_iff₀ hk').2 this

/-- With more than `2 k ^ 4` points some determinant is at most `4 / k ^ 2`. -/
theorem triangleFloor_le {m k : ℕ} (hk : 0 < k) (h : 2 * k ^ 4 < m) {t : ℝ} (ht : TriangleFloor m t) :
    t ≤ 4 / (k : ℝ) ^ 2 := by
  classical
  obtain ⟨p, hp, ht⟩ := ht
  let f : Fin m → Fin k × Fin k × Fin k × Fin k := fun i =>
    (cell k hk (p i).1.re, cell k hk (p i).1.im, cell k hk (p i).2.re, cell k hk (p i).2.im)
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc _ = 2 * k ^ 4 := by ring
      _ < m := h)
  let e := Finset.orderEmbOfCardLe _ (Nat.succ_le_of_lt hy)
  have he : ∀ i, f (e i) = y := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt hy) i)).2
  have near : ∀ i j, Near (1 / k) (p (e i)) (p (e j)) := by
    intro i j
    have hij : f (e i) = f (e j) := (he i).trans (he j).symm
    simp only [f, Prod.mk.injEq] at hij
    obtain ⟨c1, c2, c3, c4⟩ := hij
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := hp (e i)
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩⟩ := hp (e j)
    exact ⟨⟨by rw [Complex.sub_re]; exact cell_close hk a1 a2 b1 b2 c1,
      by rw [Complex.sub_im]; exact cell_close hk a3 a4 b3 b4 c2⟩,
      ⟨by rw [Complex.sub_re]; exact cell_close hk a5 a6 b5 b6 c3,
      by rw [Complex.sub_im]; exact cell_close hk a7 a8 b7 b8 c4⟩⟩
  have h1 := ht (e 0) (e 1) (e 2) (e.strictMono (by decide)) (e.strictMono (by decide))
  refine h1.trans ((norm_cdet_le (near 0 1) (near 0 2)).trans (le_of_eq ?_))
  rw [one_div, inv_pow, div_eq_mul_inv]

theorem D_le_elementary {m : ℕ} (h : 3 ≤ m) : D m ≤ 28 / Real.sqrt m := by
  classical
  have ex : ∃ k : ℕ, m ≤ 2 * (k + 1) ^ 4 := ⟨m, by nlinarith [Nat.le_self_pow (n := 4) (by norm_num) (m + 1)]⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, m ≤ 2 * (k + 1) ^ 4 ∧ ∀ l < k, ¬ m ≤ 2 * (l + 1) ^ 4 :=
    ⟨Nat.find ex, Nat.find_spec ex, fun l hl => Nat.find_min ex hl⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; norm_num at hk; omega
    · exact h0
  have hlt : 2 * k ^ 4 < m := by
    have := hmin (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk0] at this
    omega
  refine D_le fun t ht => (triangleFloor_le hk0 hlt ht).trans ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hs7 : Real.sqrt m ≤ 7 * (k : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (m : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 4 := by exact_mod_cast hk
    have h2 : ((k : ℝ) + 1) ^ 4 ≤ (2 * k) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h3 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    nlinarith
  rw [div_le_div_iff₀ (by positivity) hs]
  linarith

/-! ### H5 -/

theorem rpow_transfer {x b : ℝ} (hx : 0 < x) : x ^ (-(3 + 2 * b)) = (x ^ (-b)) ^ 2 / x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (-b)) 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 3, ← Real.rpow_sub hx]
  congr 1
  push_cast
  ring

theorem M_le_of_D_le {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b)) :
    ∃ C' : ℝ, ∀ n : ℕ, 18 ≤ n → M n ≤ C' * (n : ℝ) ^ (-(3 + 2 * b)) := by
  refine ⟨16 * 6 ^ 3 * (C * (12 : ℝ) ^ b) ^ 2, fun n hn => (M_le hn).trans ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : 3 ≤ n / 6 := by omega
  have h1 : (n : ℝ) / 12 ≤ ((n / 6 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ n / 6 * 12)
  have h2 : D (n / 6) ≤ C * (12 : ℝ) ^ b * (n : ℝ) ^ (-b) := by
    refine (h _ hm).trans ?_
    have h3 : ((n / 6 : ℕ) : ℝ) ^ (-b) ≤ ((n : ℝ) / 12) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h4 : ((n : ℝ) / 12) ^ (-b) = (12 : ℝ) ^ b * (n : ℝ) ^ (-b) := by
      rw [Real.div_rpow hn'.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12), div_inv_eq_mul, mul_comm]
    rw [h4] at h3
    calc _ ≤ C * ((12 : ℝ) ^ b * (n : ℝ) ^ (-b)) := mul_le_mul_of_nonneg_left h3 hC
      _ = _ := by ring
  have h5 := pow_le_pow_left₀ (D_nonneg hm) h2 2
  rw [rpow_transfer hn']
  calc 16 * (6 / (n : ℝ)) ^ 3 * D (n / 6) ^ 2
      ≤ 16 * (6 / (n : ℝ)) ^ 3 * (C * (12 : ℝ) ^ b * (n : ℝ) ^ (-b)) ^ 2 := by gcongr
    _ = _ := by field_simp

theorem M_ge_of_D_ge {C b : ℝ} (hC : 0 < C) (h : ∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(3 + 2 * b)) ≤ M n := by
  refine ⟨C ^ 2 / 16, by positivity, fun n hn => le_trans ?_ (M_ge hn)⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hc' : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow n 3
  have h1 := pow_le_pow_left₀ (by positivity) (h n hn) 2
  rw [rpow_transfer hn']
  calc C ^ 2 / 16 * (((n : ℝ) ^ (-b)) ^ 2 / (n : ℝ) ^ 3) = (C * (n : ℝ) ^ (-b)) ^ 2 / (16 * (n : ℝ) ^ 3) := by
        field_simp
    _ ≤ D n ^ 2 / (16 * (n.choose 3 : ℝ)) := by gcongr

end ComplexTriangle.Proof
