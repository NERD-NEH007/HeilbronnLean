/-
StressBound/BoundTri.lean: Theorem 2.2, the bound at a configuration X where some triple S0 of T is nondegenerate
(`rank_le_of_tri`). Paper §2.3, proof of Theorem 2.2: the five trace-free affine velocities lie in the kernel of the
tie matrix and are independent on an affinely spanning set (Lemma 2.3); the coordinates of the uncovered points
(zero columns) add 2(n - n_T) more kernel vectors. Here the spanning set is the nondegenerate triangle S0, which is
the form the perturbation argument of BoundAll.lean needs.

Parameters θ = (t, u): t ∈ ℝ⁵ gives the trace-free affine field x ↦ M x + b with M = [[t0, t1], [t2, -t0]] and
b = (t3, t4); u gives arbitrary velocities of the uncovered points. `field X T θ` is the velocity vector. It lies in
the kernel of the tie matrix (`field_mem_ker`) and is injective when D_{S0}(X) ≠ 0 (`field_inj_of_tri`).
So dim ker ≥ 5 + 2(n - n_T), and rank ≤ 2n - 5 - 2(n - n_T) = 2n_T - 5 (rank-nullity).
-/
import StressBound.StatementChecks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
namespace StressBound

open Matrix

variable {n : ℕ}

/-- The gradient of `D_S` paired with a velocity `v`, written out (it uses `v` only at the three vertices). -/
theorem grad_sum (S : Tri n) (X : Config n) (v : Fin n × Fin 2 → ℝ) :
    ∑ ac, gradD S X ac * v ac =
      (X S.1.2.1 1 - X S.1.2.2 1) * v (S.1.1, 0) + (X S.1.2.2 0 - X S.1.2.1 0) * v (S.1.1, 1)
      + (X S.1.2.2 1 - X S.1.1 1) * v (S.1.2.1, 0) + (X S.1.1 0 - X S.1.2.2 0) * v (S.1.2.1, 1)
      + (X S.1.1 1 - X S.1.2.1 1) * v (S.1.2.2, 0) + (X S.1.2.1 0 - X S.1.1 0) * v (S.1.2.2, 1) := by
  obtain ⟨⟨i, j, k⟩, hij, hjk⟩ := S
  simp only [gradD, Fintype.sum_prod_type, Fin.sum_univ_two, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_ne_zero, if_false, Fin.isValue]
  ring

/-- The tie matrix times a vector, row by row. -/
theorem tie_mulVec (P X : Config n) (T : Finset (Tri n)) (v : Fin n × Fin 2 → ℝ) (S : T) :
    (tieMatrix P X T *ᵥ v) S = sigma P S.1 * ∑ ac, gradD S.1 X ac * v ac := by
  simp only [Matrix.mulVec, dotProduct, tieMatrix, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- The trace-free affine field with parameters t, at the point x. -/
def aff5 (t : Fin 5 → ℝ) (x : Fin 2 → ℝ) (d : Fin 2) : ℝ :=
  if d = 0 then t 0 * x 0 + t 1 * x 1 + t 3 else t 2 * x 0 - t 0 * x 1 + t 4

theorem aff5_zero (t : Fin 5 → ℝ) (x : Fin 2 → ℝ) : aff5 t x 0 = t 0 * x 0 + t 1 * x 1 + t 3 := by
  simp [aff5]

theorem aff5_one (t : Fin 5 → ℝ) (x : Fin 2 → ℝ) : aff5 t x 1 = t 2 * x 0 - t 0 * x 1 + t 4 := by
  simp [aff5]

/-- The uncovered points. -/
abbrev Unc (T : Finset (Tri n)) := ((covered T)ᶜ : Finset (Fin n))

/-- The velocity vector of the parameters (t, u): the affine field on the covered points, u on the others. -/
noncomputable def field (X : Config n) (T : Finset (Tri n)) :
    ((Fin 5 → ℝ) × (Unc T × Fin 2 → ℝ)) →ₗ[ℝ] (Fin n × Fin 2 → ℝ) where
  toFun θ ac := if h : ac.1 ∈ covered T then aff5 θ.1 (X ac.1) ac.2
    else θ.2 (⟨ac.1, Finset.mem_compl.mpr h⟩, ac.2)
  map_add' a b := by
    funext ac
    by_cases h : ac.1 ∈ covered T
    · simp only [Pi.add_apply, dif_pos h, Prod.fst_add, aff5]
      split_ifs <;> ring
    · simp [dif_neg h]
  map_smul' c a := by
    funext ac
    by_cases h : ac.1 ∈ covered T
    · simp only [Pi.smul_apply, dif_pos h, Prod.smul_fst, aff5, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    · simp [dif_neg h]

theorem field_cov (X : Config n) (T : Finset (Tri n)) (θ : (Fin 5 → ℝ) × (Unc T × Fin 2 → ℝ)) {a : Fin n}
    (h : a ∈ covered T) (d : Fin 2) : field X T θ (a, d) = aff5 θ.1 (X a) d := by
  simp only [field, LinearMap.coe_mk, AddHom.coe_mk]
  exact dif_pos h

theorem field_unc (X : Config n) (T : Finset (Tri n)) (θ : (Fin 5 → ℝ) × (Unc T × Fin 2 → ℝ)) {a : Fin n}
    (h : a ∉ covered T) (d : Fin 2) : field X T θ (a, d) = θ.2 (⟨a, Finset.mem_compl.mpr h⟩, d) := by
  simp only [field, LinearMap.coe_mk, AddHom.coe_mk]
  exact dif_neg h

theorem mem_covered_i {T : Finset (Tri n)} {S : Tri n} (hS : S ∈ T) : S.1.1 ∈ covered T :=
  Finset.mem_biUnion.mpr ⟨S, hS, by simp⟩

theorem mem_covered_j {T : Finset (Tri n)} {S : Tri n} (hS : S ∈ T) : S.1.2.1 ∈ covered T :=
  Finset.mem_biUnion.mpr ⟨S, hS, by simp⟩

theorem mem_covered_k {T : Finset (Tri n)} {S : Tri n} (hS : S ∈ T) : S.1.2.2 ∈ covered T :=
  Finset.mem_biUnion.mpr ⟨S, hS, by simp⟩

theorem field_mem_ker (P X : Config n) (T : Finset (Tri n)) (θ : (Fin 5 → ℝ) × (Unc T × Fin 2 → ℝ)) :
    (tieMatrix P X T) *ᵥ field X T θ = 0 := by
  funext S
  rw [tie_mulVec, grad_sum, field_cov X T θ (mem_covered_i S.2), field_cov X T θ (mem_covered_i S.2),
    field_cov X T θ (mem_covered_j S.2), field_cov X T θ (mem_covered_j S.2),
    field_cov X T θ (mem_covered_k S.2), field_cov X T θ (mem_covered_k S.2)]
  simp only [aff5_zero, aff5_one, Pi.zero_apply]
  ring

theorem field_inj_of_tri (X : Config n) (T : Finset (Tri n)) {S0 : Tri n} (hS0 : S0 ∈ T) (hD : D S0 X ≠ 0) :
    Function.Injective (field X T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro θ hθ
  obtain ⟨t, u⟩ := θ
  have hval : ∀ ac, field X T (t, u) ac = 0 := fun ac => congrFun hθ ac
  -- the uncovered part
  have hu : u = 0 := by
    funext p
    obtain ⟨⟨a, ha⟩, d⟩ := p
    have ha' : a ∉ covered T := Finset.mem_compl.mp ha
    have h := hval (a, d)
    rw [field_unc X T (t, u) ha'] at h
    exact h
  -- the affine part: it vanishes at the three vertices of S0, which are affinely independent
  have ev : ∀ a, a ∈ covered T → ∀ d, aff5 t (X a) d = 0 := by
    intro a ha d
    have h := hval (a, d)
    rwa [field_cov X T (t, u) ha] at h
  have ei0 := ev _ (mem_covered_i hS0) 0
  have ei1 := ev _ (mem_covered_i hS0) 1
  have ej0 := ev _ (mem_covered_j hS0) 0
  have ej1 := ev _ (mem_covered_j hS0) 1
  have ek0 := ev _ (mem_covered_k hS0) 0
  have ek1 := ev _ (mem_covered_k hS0) 1
  simp only [aff5_zero, aff5_one] at ei0 ei1 ej0 ej1 ek0 ek1
  rw [D_eq] at hD
  set xi := X S0.1.1 0
  set yi := X S0.1.1 1
  set xj := X S0.1.2.1 0
  set yj := X S0.1.2.1 1
  set xk := X S0.1.2.2 0
  set yk := X S0.1.2.2 1
  have h0 : t 0 * ((xj - xi) * (yk - yi) - (xk - xi) * (yj - yi)) = 0 := by
    linear_combination (yk - yi) * (ej0 - ei0) - (yj - yi) * (ek0 - ei0)
  have h1 : t 1 * ((xj - xi) * (yk - yi) - (xk - xi) * (yj - yi)) = 0 := by
    linear_combination (xj - xi) * (ek0 - ei0) - (xk - xi) * (ej0 - ei0)
  have h2 : t 2 * ((xj - xi) * (yk - yi) - (xk - xi) * (yj - yi)) = 0 := by
    linear_combination (yk - yi) * (ej1 - ei1) - (yj - yi) * (ek1 - ei1)
  have t0 : t 0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have t1 : t 1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  have t2 : t 2 = 0 := (mul_eq_zero.mp h2).resolve_right hD
  have t3 : t 3 = 0 := by rw [t0, t1] at ei0; linarith
  have t4 : t 4 = 0 := by rw [t0, t2] at ei1; linarith
  have ht : t = 0 := by
    funext m
    fin_cases m <;> simp [t0, t1, t2, t3, t4]
  rw [ht, hu]
  rfl

theorem rank_le_of_tri (P X : Config n) (T : Finset (Tri n)) {S0 : Tri n} (hS0 : S0 ∈ T) (hD : D S0 X ≠ 0) :
    ((tieMatrix P X T).rank : ℤ) ≤ 2 * (nT T : ℤ) - 5 := by
  set A := tieMatrix P X T
  have hle : LinearMap.range (field X T) ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨θ, rfl⟩
    exact LinearMap.mem_ker.mpr (field_mem_ker P X T θ)
  have hrange : Module.finrank ℝ (LinearMap.range (field X T)) = 5 + (Unc T).card * 2 := by
    rw [LinearMap.finrank_range_of_inj (field_inj_of_tri X T hS0 hD), Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
  have hmono := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
  have hunc : (Unc T).card = n - nT T := by
    rw [Finset.card_compl, Fintype.card_fin]
    rfl
  have hcov : nT T ≤ n := by
    unfold nT
    simpa using Finset.card_le_univ (covered T)
  have hrank : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  rw [hrank]
  omega

end StressBound
