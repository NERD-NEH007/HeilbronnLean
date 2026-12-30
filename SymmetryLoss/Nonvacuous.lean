/-
SymmetryLoss/Nonvacuous.lean: every hypothesis bundle of the released theorems is satisfied by an example.
-/
import SymmetryLoss.Release

namespace SymmetryLoss.Nonvacuous
open AreaShare SymmetryLoss

/-! ### `threeSix_upper`: `Feasible (threeSix x a b) s` with `s > 0` -/

/-- The points of `threeSix 2 1 3`. -/
def w9 : Fin 9 → ℤ × ℤ :=
  ![(2, 0), (-1, 1), (-1, -1), (1, 3), (-5, -1), (4, -2), (1, -3), (4, 2), (-5, 1)]

theorem w9_eq : threeSix 2 1 3 = ofInt w9 := by
  funext i
  fin_cases i <;> simp [threeSix, ofInt, w9] <;> norm_num

theorem totalZ_w9 : totalZ w9 = 24300 := by decide +kernel
theorem least_w9 : ∀ i j k : Fin 9, i < j → j < k → 16 ≤ dblZ (w9 i) (w9 j) (w9 k) ^ 2 := by decide +kernel

theorem threeSix_bundle : Feasible (threeSix 2 1 3) (4 / 6075) := by
  rw [w9_eq]
  exact feasible_of_int w9 _ _ totalZ_w9 (by norm_num) least_w9 _ (by norm_num)

/-- A member of the family close to the cap `1 / 1200`: the points of `threeSix 24 15 37`, with share above `1 / 1373`. -/
def v9 : Fin 9 → ℤ × ℤ :=
  ![(24, 0), (-12, 12), (-12, -12), (15, 37), (-63, -11), (48, -26), (15, -37), (48, 26), (-63, 11)]

theorem v9_eq : threeSix 24 15 37 = ofInt v9 := by
  funext i
  fin_cases i <;> simp [threeSix, ofInt, v9] <;> norm_num

theorem totalZ_v9 : totalZ v9 = 576298800 := by decide +kernel
theorem least_v9 : ∀ i j k : Fin 9, i < j → j < k → 419904 ≤ dblZ (v9 i) (v9 j) (v9 k) ^ 2 := by decide +kernel

theorem threeSix_near_cap : Feasible (threeSix 24 15 37) (1 / 1373) := by
  rw [v9_eq]
  exact feasible_of_int v9 _ _ totalZ_v9 (by norm_num) least_v9 _ (by norm_num)

/-! ### `nine_upper`, `symmetry_loses_at_nine`: two different orbits at nine points -/

/-- The example `threeSix 2 1 3` in its Euclidean position. -/
noncomputable def e9 : Fin 9 → ℝ × ℝ := fun i => ((threeSix 2 1 3 i).1, Real.sqrt 3 * (threeSix 2 1 3 i).2)

theorem e9_twoOrbits : TwoOrbits e9 := by
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e₀ : om 3 ^ 0 = ⟨1, 0⟩ := by rw [pow_zero]; rfl
  have e₁ : om 3 ^ 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by rw [pow_one, om_three]
  have e₂ : om 3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [sq, om_three]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> linarith
  have t₀ : toC (e9 0) = om 3 ^ 0 * (⟨2, 0⟩ : ℂ) := by rw [e₀]; apply Complex.ext <;> simp [e9, toC, threeSix]
  have t₁ : toC (e9 1) = om 3 ^ 1 * (⟨2, 0⟩ : ℂ) := by rw [e₁]; apply Complex.ext <;> simp [e9, toC, threeSix]
  have t₂ : toC (e9 2) = om 3 ^ 2 * (⟨2, 0⟩ : ℂ) := by rw [e₂]; apply Complex.ext <;> simp [e9, toC, threeSix]
  set z : ℂ := ⟨1, Real.sqrt 3 * 3⟩ with hz
  have t₃ : toC (e9 3) = om 3 ^ 0 * z := by
    rw [e₀]; apply Complex.ext <;> simp [e9, toC, threeSix, hz]
  have t₄ : toC (e9 4) = om 3 ^ 1 * z := by
    rw [e₁]; apply Complex.ext <;> simp [e9, toC, threeSix, hz] <;> linarith
  have t₅ : toC (e9 5) = om 3 ^ 2 * z := by
    rw [e₂]; apply Complex.ext <;> simp [e9, toC, threeSix, hz] <;> linarith
  have t₆ : toC (e9 6) = om 3 ^ 0 * (starRingEnd ℂ) z := by
    rw [e₀]; apply Complex.ext <;> simp [e9, toC, threeSix, hz]
  have t₇ : toC (e9 7) = om 3 ^ 1 * (starRingEnd ℂ) z := by
    rw [e₁]; apply Complex.ext <;> simp [e9, toC, threeSix, hz] <;> linarith
  have t₈ : toC (e9 8) = om 3 ^ 2 * (starRingEnd ℂ) z := by
    rw [e₂]; apply Complex.ext <;> simp [e9, toC, threeSix, hz] <;> linarith
  have hr : (starRingEnd ℂ) (⟨2, 0⟩ : ℂ) = ⟨2, 0⟩ := by apply Complex.ext <;> simp
  refine ⟨3, ⟨2, 0⟩, z, by norm_num, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (mem_orbit.2 ⟨0, Or.inl t₀⟩)
    · exact Or.inl (mem_orbit.2 ⟨1, Or.inl t₁⟩)
    · exact Or.inl (mem_orbit.2 ⟨2, Or.inl t₂⟩)
    · exact Or.inr (mem_orbit.2 ⟨0, Or.inl t₃⟩)
    · exact Or.inr (mem_orbit.2 ⟨1, Or.inl t₄⟩)
    · exact Or.inr (mem_orbit.2 ⟨2, Or.inl t₅⟩)
    · exact Or.inr (mem_orbit.2 ⟨0, Or.inr t₆⟩)
    · exact Or.inr (mem_orbit.2 ⟨1, Or.inr t₇⟩)
    · exact Or.inr (mem_orbit.2 ⟨2, Or.inr t₈⟩)
  · rintro w (hw | hw)
    · obtain ⟨k, hk, e⟩ := mem_orbit_lt (by norm_num) hw
      rw [hr, or_self] at e
      interval_cases k
      · exact ⟨0, t₀.trans e.symm⟩
      · exact ⟨1, t₁.trans e.symm⟩
      · exact ⟨2, t₂.trans e.symm⟩
    · obtain ⟨k, hk, e⟩ := mem_orbit_lt (by norm_num) hw
      interval_cases k <;> rcases e with e | e
      · exact ⟨3, t₃.trans e.symm⟩
      · exact ⟨6, t₆.trans e.symm⟩
      · exact ⟨4, t₄.trans e.symm⟩
      · exact ⟨7, t₇.trans e.symm⟩
      · exact ⟨5, t₅.trans e.symm⟩
      · exact ⟨8, t₈.trans e.symm⟩

theorem e9_feasible : Feasible e9 (4 / 6075) := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  refine feasible_stretch (c := (Real.sqrt 3)⁻¹) (inv_ne_zero h3) (fun i => ?_) threeSix_bundle
  simp only [e9]
  rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]

theorem nine_bundle : ∃ p : Fin 9 → ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ TwoOrbits p ∧ Feasible p s :=
  ⟨e9, _, by norm_num, e9_twoOrbits, e9_feasible⟩

/-! ### `symmetry_loses_large`: the regular polygon, for every `n ≥ 3` -/

/-- The regular `n`-gon. -/
noncomputable def ngon (n : ℕ) : Fin n → ℝ × ℝ :=
  fun j => (Real.cos ((j : ℕ) * (2 * Real.pi / n)), Real.sin ((j : ℕ) * (2 * Real.pi / n)))

theorem toC_ngon {n : ℕ} (j : Fin n) : toC (ngon n j) = om n ^ (j : ℕ) := by
  have : om n ^ (j : ℕ) = Complex.exp ((((j : ℕ) * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) := by
    rw [om, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

theorem ngon_twoOrbits {n : ℕ} (hn : 0 < n) : TwoOrbits (ngon n) := by
  refine ⟨n, 1, 1, hn, ?_⟩
  rw [Set.union_self]
  refine Set.Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨j, rfl⟩
    exact mem_orbit.2 ⟨j, Or.inl (by simp only [toC_ngon, mul_one])⟩
  · obtain ⟨k, hk, e⟩ := mem_orbit_lt hn hw
    rw [map_one, or_self, mul_one] at e
    exact ⟨⟨k, hk⟩, by simp only [toC_ngon, e]⟩

theorem ngon_dbl_pos {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < dbl (ngon n i) (ngon n j) (ngon n k) := by
  have hk := k.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h₁ : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
  have h₂ : ((j : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast hjk
  have h₃ : ((k : ℕ) : ℝ) < n := by exact_mod_cast hk
  have h₄ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hw : 0 < 2 * Real.pi / n := by positivity
  have hwn : 2 * Real.pi / n * n = 2 * Real.pi := by field_simp
  have hexp : ∀ a b : Fin n, toC (ngon n b) =
      Complex.exp (((((b : ℕ) - (a : ℕ)) * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) * toC (ngon n a) := fun a b => by
    rw [toC_ngon, toC_ngon, om, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [dbl_circle (α := ((j : ℕ) - (i : ℕ)) * (2 * Real.pi / n)) (β := ((k : ℕ) - (j : ℕ)) * (2 * Real.pi / n)) rfl
    (hexp i j) (by rw [hexp i k]; congr 4; ring), sines_eq]
  have hz : 0 < ‖toC (ngon n i)‖ := norm_pos_iff.2 (by rw [toC_ngon]; exact pow_ne_zero _ (om_ne_zero n))
  have hs : ∀ d : ℝ, 0 < d → d < n → 0 < Real.sin (d * (2 * Real.pi / n) / 2) := fun d h₀ h₁ =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have s₁ := hs _ (sub_pos.2 h₁) (by linarith)
  have s₂ := hs _ (sub_pos.2 h₂) (by linarith)
  have s₃ := hs ((k : ℕ) - (i : ℕ)) (by linarith) (by linarith)
  rw [show (((j : ℕ) : ℝ) - (i : ℕ)) * (2 * Real.pi / n) / 2 + (((k : ℕ) : ℝ) - (j : ℕ)) * (2 * Real.pi / n) / 2 =
    (((k : ℕ) : ℝ) - (i : ℕ)) * (2 * Real.pi / n) / 2 by ring]
  positivity

theorem ngon_feasible {n : ℕ} (hn : 3 ≤ n) : ∃ s : ℝ, 0 < s ∧ Feasible (ngon n) s := by
  have hne : (triples n).Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [triples]⟩
  have hpos : ∀ t ∈ triples n, 0 < dbl (ngon n t.1) (ngon n t.2.1) (ngon n t.2.2) ^ 2 := fun t ht => by
    have hlt := (Finset.mem_filter.1 ht).2
    have := ngon_dbl_pos hlt.1 hlt.2
    positivity
  have hT : 0 < total (ngon n) := Finset.sum_pos hpos hne
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (triples n)
    (fun t => dbl (ngon n t.1) (ngon n t.2.1) (ngon n t.2.2) ^ 2) hne
  refine ⟨_, div_pos (hpos t ht) hT, hT, fun u hu => ?_⟩
  rw [div_mul_cancel₀ _ hT.ne']
  exact hmin u hu

theorem large_bundle {n : ℕ} (hn : 7938 ≤ n) :
    ∃ p : Fin n → ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ TwoOrbits p ∧ Feasible p s :=
  let ⟨s, hs, h⟩ := ngon_feasible (by omega : 3 ≤ n)
  ⟨_, s, hs, ngon_twoOrbits (by omega), h⟩

theorem large_bundle_least : ∃ p : Fin 7938 → ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ TwoOrbits p ∧ Feasible p s := large_bundle le_rfl

/-! ### `C_lower`: the hypothesis `3 ≤ n`, and the bound is not the default value -/

theorem C_lower_three : (1 : ℝ) / 2187 ≤ C 3 := by
  have := Release.C_lower (n := 3) le_rfl
  norm_num at this ⊢
  exact this

theorem C_lower_pos {n : ℕ} (hn : 3 ≤ n) : 0 < C n :=
  lt_of_lt_of_le (by have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                     positivity) (Release.C_lower hn)

/-! ### `z9`: the constant `1 / 1150` is a rounding down, and `z9` is not a union of two orbits -/

theorem z9_tie : dblZ (z9 0) (z9 1) (z9 7) ^ 2 = 76317696 := by decide +kernel

theorem z9_next : ¬Feasible (ofInt z9) (1 / 1149) := fun h => by
  have h₁ := h.2 (0, 1, 7) (by decide +kernel)
  rw [total_ofInt, totalZ_z9, dbl_ofInt] at h₁
  have h₂ : (dblZ (z9 0) (z9 1) (z9 7) : ℝ) ^ 2 = 76317696 := by exact_mod_cast z9_tie
  simp only [h₂] at h₁
  norm_num at h₁

theorem z9_not_twoOrbits : ¬TwoOrbits (ofInt z9) := fun h => by
  have := Release.nine_upper _ h _ Release.z9_feasible
  norm_num at this

end SymmetryLoss.Nonvacuous
