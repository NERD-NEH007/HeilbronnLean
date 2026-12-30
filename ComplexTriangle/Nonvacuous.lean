import ComplexTriangle.Release

/-!
Examples for every hypothesis bundle, and counterexamples showing that the numerical hypotheses, constants and exponents
of the pinned theorems matter.
-/
namespace ComplexTriangle.Nonvacuous
open Matrix ComplexTriangle Finset

/-! ### Explicit points and frames -/

/-- Three corners of the box: `(0, 0)`, `(1, i)`, `(i, 1 + i)`. -/
noncomputable def corners : Fin 3 → ℂ × ℂ := ![(0, 0), (1, Complex.I), (Complex.I, 1 + Complex.I)]

theorem corners_mem (i : Fin 3) : corners i ∈ box := by
  fin_cases i <;> simp [corners, box]

theorem cdet_corners : cdet (corners 0) (corners 1) (corners 2) = 2 + Complex.I := by
  simp [corners, cdet]
  ring

theorem normSq_corners : ‖cdet (corners 0) (corners 1) (corners 2)‖ ^ 2 = 5 := by
  rw [cdet_corners, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

theorem floor_corners : TriangleFloor 3 (Real.sqrt 5) := by
  refine ⟨corners, corners_mem, fun i j k hij hjk => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
  rw [← normSq_corners, Real.sqrt_sq (norm_nonneg _)]

theorem D_three_ge : Real.sqrt 5 ≤ D 3 := Proof.le_D le_rfl floor_corners

/-- The identity is a Parseval frame with least squared minor `1`. -/
theorem minorFloor_one : MinorFloor 3 1 := by
  refine ⟨1, by simp, fun c => ?_⟩
  have hc : ⇑c = id := by
    funext i
    have h01 : c 0 < c 1 := c.strictMono (by decide)
    have h12 : c 1 < c 2 := c.strictMono (by decide)
    fin_cases i <;> simp <;> omega
  rw [hc]; simp

theorem M_three : M 3 = 1 :=
  le_antisymm (csSup_le ⟨1, minorFloor_one⟩ fun _ ht => Proof.minorFloor_le_one le_rfl ht)
    (Proof.le_M le_rfl minorFloor_one)

/-! ### The transfer theorems have satisfiable hypotheses: unconditional consequences -/

theorem D_le_half (m : ℕ) (hm : 3 ≤ m) : D m ≤ 28 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact Release.D_le_elementary hm

theorem D_ge_three (m : ℕ) (hm : 3 ≤ m) : 1 * (m : ℝ) ^ (-(3 : ℝ)) ≤ D m := by
  have h := Proof.D_ge_cube hm
  rw [Real.rpow_neg (Nat.cast_nonneg m), one_mul]
  have e : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (m : ℝ) 3
  rw [e, ← one_div]; exact h

/-- `M_le_of_D_le` with `C = 28`, `b = 1 / 2`. -/
theorem M_upper : ∃ C' : ℝ, ∀ n : ℕ, 18 ≤ n → M n ≤ C' * (n : ℝ) ^ (-(3 + 2 * (1 / 2 : ℝ))) :=
  Release.M_le_of_D_le (by norm_num) (by norm_num) D_le_half

/-- `M_ge_of_D_ge` with `C = 1`, `b = 3`. -/
theorem M_lower : ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(3 + 2 * (3 : ℝ))) ≤ M n :=
  Release.M_ge_of_D_ge one_pos D_ge_three

/-! ### The numerical hypotheses matter -/

theorem floor_two (t : ℝ) : TriangleFloor 2 t :=
  ⟨fun _ => (0, 0), fun _ => by simp [box], fun i j k hij hjk => by omega⟩

/-- `triangleFloor_bddAbove` fails at `m = 2`. -/
theorem bddAbove_two_fails : ¬ BddAbove {t | TriangleFloor 2 t} := by
  rintro ⟨x, hx⟩
  have := hx (floor_two (x + 1))
  linarith

theorem D_two : D 2 = 0 := by
  have : {t | TriangleFloor 2 t} = Set.univ := Set.eq_univ_of_forall floor_two
  rw [D, this, Real.sSup_univ]

/-- `D_pos` fails at `m = 2`. -/
theorem D_pos_two_fails : ¬ 0 < D 2 := by rw [D_two]; exact lt_irrefl 0

/-- `D_antitone` fails at `a = 2`, `b = 3`. -/
theorem D_antitone_two_fails : ¬ D 3 ≤ D 2 := by
  rw [D_two]; exact not_le.2 (Release.D_pos le_rfl)

/-- `M_le` fails at `n = 17`. -/
theorem M_le_seventeen_fails : ¬ M 17 ≤ 16 * (6 / ((17 : ℕ) : ℝ)) ^ 3 * D (17 / 6) ^ 2 := by
  have : (17 / 6 : ℕ) = 2 := by norm_num
  rw [this, D_two]
  have := Proof.M_pos (n := 17) (by norm_num)
  simpa using this

/-! ### The constants matter -/

/-- `M_ge` with `4` in place of `16` fails at `n = 3`. -/
theorem M_ge_four_fails : ¬ D 3 ^ 2 / (4 * ((3 : ℕ).choose 3 : ℝ)) ≤ M 3 := by
  rw [M_three]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg 5) D_three_ge 2
  rw [Real.sq_sqrt (by norm_num)] at h
  simp only [Nat.choose_self, Nat.cast_one, mul_one, not_le]
  linarith

/-- `D_le_elementary` with `3` in place of `28` fails at `m = 3`. -/
theorem elementary_three_fails : ¬ D 3 ≤ 3 / Real.sqrt (3 : ℕ) := by
  intro h
  have h3 : (0 : ℝ) < Real.sqrt (3 : ℕ) := Real.sqrt_pos.2 (by norm_num)
  have h1 := (le_div_iff₀ h3).1 (D_three_ge.trans h)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at h2
  norm_num at h2

/-! ### The exponents matter -/

/-- An upper bound `D m ≤ C m ^ (-b)`. -/
def Upper (b : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b)

/-- A lower bound `C m ^ (-b) ≤ D m`. -/
def Lower (b : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m

theorem upper_half : Upper (1 / 2) := ⟨28, by norm_num, D_le_half⟩
theorem lower_three : Lower 3 := ⟨1, one_pos, D_ge_three⟩

/-- `D` has no upper bound of exponent `7 / 2`. -/
theorem not_upper : ¬ Upper (7 / 2) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (C ^ 2))
  have hm3 : 3 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have hmC : C ^ 2 < m := (le_max_right _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 := (D_ge_three m hm3).trans (h m hm3)
  have e : (m : ℝ) ^ (-(3 : ℝ)) = (m : ℝ) ^ (-(7 / 2 : ℝ)) * Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm0]; norm_num
  rw [e, one_mul, mul_comm] at h1
  have h2 : Real.sqrt m ≤ C := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hm0 _)
  have h3 := (Real.sqrt_le_left hC).1 h2
  linarith

/-- `D` has no positive lower bound independent of `m`. -/
theorem not_lower : ¬ Lower 0 := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 ((28 / C) ^ 2))
  have hm3 : 3 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have hmC : (28 / C) ^ 2 < m := (le_max_right _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 := (h m hm3).trans (Release.D_le_elementary hm3)
  rw [neg_zero, Real.rpow_zero, mul_one, le_div_iff₀ (Real.sqrt_pos.2 hm0)] at h1
  have h2 : Real.sqrt m ≤ 28 / C := by rw [le_div_iff₀ hC]; linarith
  have h3 := (Real.sqrt_le_left (by positivity)).1 h2
  linarith

theorem rpow_sq {x c : ℝ} (hx : 0 < x) : (x ^ c) ^ 2 = x ^ (2 * c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

/-- `M_le_of_D_le` with exponent `4 + 2 b` in place of `3 + 2 b` is false. -/
theorem upper_exponent_four_fails : ¬ ∀ C b : ℝ, 0 ≤ C → 0 ≤ b → (∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b)) →
    ∃ C' : ℝ, ∀ n : ℕ, 18 ≤ n → M n ≤ C' * (n : ℝ) ^ (-(4 + 2 * b)) := by
  intro H
  have step : ∀ b : ℝ, 0 ≤ b → Upper b → Upper (b + 1 / 2) := by
    rintro b hb ⟨C, hC, h⟩
    obtain ⟨C', h'⟩ := H C b hC hb h
    refine ⟨max (Real.sqrt (16 * C')) (4 * (18 : ℝ) ^ (b + 1 / 2)), le_max_of_le_left (Real.sqrt_nonneg _), fun m hm => ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hp : 0 < (m : ℝ) ^ (-(b + 1 / 2)) := Real.rpow_pos_of_pos hm0 _
    rcases Nat.lt_or_ge m 18 with hlt | hge
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
      have h4 : D m ≤ 4 := Proof.D_le fun t ⟨p, hp, ht⟩ =>
        (ht ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)).trans
          (Proof.norm_cdet_le_four (hp _) (hp _) (hp _))
      have h5 : (1 : ℝ) ≤ (18 : ℝ) ^ (b + 1 / 2) * (m : ℝ) ^ (-(b + 1 / 2)) := by
        rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hm0 _)]
        exact Real.rpow_le_rpow hm0.le (by exact_mod_cast hlt.le) (by linarith)
      calc D m ≤ 4 * 1 := by linarith
        _ ≤ 4 * ((18 : ℝ) ^ (b + 1 / 2) * (m : ℝ) ^ (-(b + 1 / 2))) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
      have hc : (0 : ℝ) < m.choose 3 := by exact_mod_cast Nat.choose_pos hm
      have hc' : (m.choose 3 : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow m 3
      have h1 := (Release.M_ge hm).trans (h' m hge)
      have hC' : 0 < C' := by
        have := (Proof.M_pos hm).trans_le (h' m hge)
        exact pos_of_mul_pos_left this (Real.rpow_pos_of_pos hm0 _).le
      rw [div_le_iff₀ (by positivity)] at h1
      have e : (m : ℝ) ^ (-(4 + 2 * b)) * (m : ℝ) ^ 3 = ((m : ℝ) ^ (-(b + 1 / 2))) ^ 2 := by
        rw [rpow_sq hm0, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]; congr 1; push_cast; ring
      have hq : 0 < (m : ℝ) ^ (-(4 + 2 * b)) := Real.rpow_pos_of_pos hm0 _
      have h2 : D m ^ 2 ≤ (Real.sqrt (16 * C') * (m : ℝ) ^ (-(b + 1 / 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← e]
        calc D m ^ 2 ≤ C' * (m : ℝ) ^ (-(4 + 2 * b)) * (16 * (m.choose 3 : ℝ)) := h1
          _ ≤ C' * (m : ℝ) ^ (-(4 + 2 * b)) * (16 * (m : ℝ) ^ 3) := by gcongr
          _ = _ := by ring
      exact le_of_sq_le_sq h2 (by positivity)
  have a := step _ (by norm_num) (step _ (by norm_num) (step _ (by norm_num) (step _ (by norm_num)
    (step _ (by norm_num) (step _ (by norm_num) upper_half)))))
  norm_num at a
  exact not_upper a

/-- `M_ge_of_D_ge` with exponent `2 + 2 b` in place of `3 + 2 b` is false. -/
theorem lower_exponent_two_fails : ¬ ∀ C b : ℝ, 0 < C → (∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(2 + 2 * b)) ≤ M n := by
  intro H
  have step : ∀ b : ℝ, Lower b → Lower (b - 1 / 2) := by
    rintro b ⟨C, hC, h⟩
    obtain ⟨C', hC', h'⟩ := H C b hC h
    have h6 : (0 : ℝ) < (6 : ℝ) ^ (-(2 + 2 * b)) := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨Real.sqrt (C' * (6 : ℝ) ^ (-(2 + 2 * b)) / 16), Real.sqrt_pos.2 (by positivity), fun m hm => ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 := (h' (6 * m) (by omega)).trans (Release.M_le (by omega))
    rw [Nat.mul_div_cancel_left m (by norm_num)] at h1
    push_cast at h1
    rw [Real.mul_rpow (by norm_num) hm0.le] at h1
    have e : (m : ℝ) ^ (-(2 + 2 * b)) * (m : ℝ) ^ 3 = ((m : ℝ) ^ (-(b - 1 / 2))) ^ 2 := by
      rw [rpow_sq hm0, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]; congr 1; push_cast; ring
    have e2 : 16 * (6 / (6 * (m : ℝ))) ^ 3 * D m ^ 2 = 16 * D m ^ 2 / (m : ℝ) ^ 3 := by field_simp
    rw [e2, le_div_iff₀ (by positivity)] at h1
    refine le_of_sq_le_sq ?_ (Proof.D_nonneg hm)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← e]
    linarith
  have a := step _ (step _ (step _ (step _ (step _ (step _ lower_three)))))
  norm_num at a
  exact not_lower a

/-- `M_ge_of_D_ge` with `0 ≤ C` in place of `0 < C` is false: take `C = b = 0`. -/
theorem lower_zero_constant_fails : ¬ ∀ C b : ℝ, 0 ≤ C → (∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(3 + 2 * b)) ≤ M n := by
  intro H
  obtain ⟨c, hc, h⟩ := H 0 0 le_rfl fun m hm => by rw [zero_mul]; exact Proof.D_nonneg hm
  obtain ⟨C, hC⟩ := M_upper
  obtain ⟨n, hn⟩ := exists_nat_gt (max 18 (C / c))
  have hn18 : 18 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn).le
  have hnC : C / c < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (h n (by omega)).trans (hC n hn18)
  have e : (n : ℝ) ^ (-(3 + 2 * (0 : ℝ))) = (n : ℝ) ^ (-(3 + 2 * (1 / 2 : ℝ))) * n := by
    rw [← Real.rpow_add_one hn0.ne']; norm_num
  rw [e] at h1
  have hp : 0 < (n : ℝ) ^ (-(3 + 2 * (1 / 2 : ℝ))) := Real.rpow_pos_of_pos hn0 _
  rw [div_lt_iff₀ hc] at hnC
  nlinarith

end ComplexTriangle.Nonvacuous
