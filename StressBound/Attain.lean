/-
StressBound/Attain.lean: Theorem 2.2, attainment, `maxwell_attained_proof`, against the pinned `StressBound.maxwell_attained`.
The pinned statement is proved as written; it is NOT strengthened to ties of a common area (see StressBound/README.md).

Construction for m ≥ 3 points: p0 = (0,0), p1 = (1,0), p2 = (0,1), p_a = (a, a) for a ≥ 3. The triples are
(0,1,k) for every k ≥ 2 and (0,2,k) for every k ≥ 3, so |T| = 2m - 5 and every point is covered.
- Upper bound: rank ≤ 2m - 5 (`rank_le_of_tri`, the triple (0,1,2) is nondegenerate).
- Lower bound: a kernel vector v of A_T is fixed by the five numbers v(0,x), v(0,y), v(1,x), v(1,y), v(2,x):
  row (0,1,2) gives v(2,y); then row (0,1,a) gives v(a,y) and row (0,2,a) gives v(a,x) for a ≥ 3.
  So dim ker ≤ 5 and rank ≥ 2m - 5 (rank-nullity).
-/
import StressBound.BoundTri
import StressBound.Proof21
import Mathlib.Tactic.NormNum
namespace StressBound

open Matrix

variable {m : ℕ}

/-- The points of the construction, by index. -/
noncomputable def pt (r : ℕ) : Fin 2 → ℝ :=
  if r = 0 then ![0, 0] else if r = 1 then ![1, 0] else if r = 2 then ![0, 1] else ![(r : ℝ), (r : ℝ)]

noncomputable def Xatt (m : ℕ) : Config m := fun a => pt a.val

def i0 (hm : 3 ≤ m) : Fin m := ⟨0, by omega⟩
def i1 (hm : 3 ≤ m) : Fin m := ⟨1, by omega⟩
def i2 (hm : 3 ≤ m) : Fin m := ⟨2, by omega⟩

@[simp] theorem i0_val (hm : 3 ≤ m) : (i0 hm).val = 0 := rfl
@[simp] theorem i1_val (hm : 3 ≤ m) : (i1 hm).val = 1 := rfl
@[simp] theorem i2_val (hm : 3 ≤ m) : (i2 hm).val = 2 := rfl

/-- The triples: (0,1,k) for k ≥ 2 and (0,2,k) for k ≥ 3. -/
def Tatt (m : ℕ) : Finset (Tri m) := Finset.univ.filter fun S =>
  S.1.1.val = 0 ∧ (S.1.2.1.val = 1 ∨ (S.1.2.1.val = 2 ∧ 3 ≤ S.1.2.2.val))

def t01 (hm : 3 ≤ m) (a : Fin m) (ha : 2 ≤ a.val) : Tri m :=
  ⟨(i0 hm, i1 hm, a), show 0 < 1 by omega, show 1 < a.val by omega⟩

def t02 (hm : 3 ≤ m) (a : Fin m) (ha : 3 ≤ a.val) : Tri m :=
  ⟨(i0 hm, i2 hm, a), show 0 < 2 by omega, show 2 < a.val by omega⟩

theorem mem01 (hm : 3 ≤ m) (a : Fin m) (ha : 2 ≤ a.val) : t01 hm a ha ∈ Tatt m := by
  simp [Tatt, t01]

theorem mem02 (hm : 3 ≤ m) (a : Fin m) (ha : 3 ≤ a.val) : t02 hm a ha ∈ Tatt m := by
  simp [Tatt, t02, ha]

theorem covered_att (hm : 3 ≤ m) : covered (Tatt m) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  rw [covered, Finset.mem_biUnion]
  by_cases h : 2 ≤ a.val
  · refine ⟨t01 hm a h, mem01 hm a h, ?_⟩
    simp [t01]
  · refine ⟨t01 hm (i2 hm) (by simp), mem01 hm (i2 hm) (by simp), ?_⟩
    simp only [t01, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0_val, i1_val, i2_val]
    omega

theorem nT_att (hm : 3 ≤ m) : nT (Tatt m) = m := by
  rw [nT, covered_att hm, Finset.card_univ, Fintype.card_fin]

theorem D_att_ne (S : Tri m) (hS : S ∈ Tatt m) : D S (Xatt m) ≠ 0 := by
  obtain ⟨⟨i, j, k⟩, hij, hjk⟩ := S
  have hjk' : j.val < k.val := hjk
  simp only [Tatt, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨hi, hj⟩ := hS
  rw [D_eq]
  simp only [Xatt]
  rw [hi]
  rcases hj with hj | ⟨hj, hk⟩
  · rw [hj]
    by_cases hk2 : k.val = 2
    · rw [hk2]
      norm_num [pt]
    · have hkr : (k.val : ℝ) ≠ 0 := by exact_mod_cast (show k.val ≠ 0 by omega)
      simp [pt, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, hk2, hkr]
  · rw [hj]
    have hkr : (k.val : ℝ) ≠ 0 := by exact_mod_cast (show k.val ≠ 0 by omega)
    simp [pt, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 2 by omega, hkr]

theorem spans_att (hm : 3 ≤ m) : spans (Xatt m) (Tatt m) := by
  unfold spans
  rw [covered_att hm]
  set s : Set (Fin 2 → ℝ) := (fun i => Xatt m i) '' ((Finset.univ : Finset (Fin m)) : Set (Fin m))
  have h0 : Xatt m (i0 hm) ∈ s := ⟨i0 hm, by simp, rfl⟩
  have h1 : Xatt m (i1 hm) ∈ s := ⟨i1 hm, by simp, rfl⟩
  have h2 : Xatt m (i2 hm) ∈ s := ⟨i2 hm, by simp, rfl⟩
  have hne : ((affineSpan ℝ s : AffineSubspace ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)).Nonempty :=
    ⟨_, mem_affineSpan ℝ h0⟩
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp ?_
  rw [direction_affineSpan, eq_top_iff]
  intro w _
  have hw : w = w 0 • (Xatt m (i1 hm) -ᵥ Xatt m (i0 hm)) + w 1 • (Xatt m (i2 hm) -ᵥ Xatt m (i0 hm)) := by
    funext d
    fin_cases d <;> simp [Xatt, pt]
  rw [hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h1 h0))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h2 h0))

/-- A kernel vector satisfies each row's equation (the signs are nonzero). -/
theorem row_eq {v : Fin m × Fin 2 → ℝ} (hv : tieMatrix (Xatt m) (Xatt m) (Tatt m) *ᵥ v = 0) (S : Tri m)
    (hS : S ∈ Tatt m) : ∑ ac, gradD S (Xatt m) ac * v ac = 0 := by
  have h := congrFun hv ⟨S, hS⟩
  rw [tie_mulVec, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (sigma_ne_zero (D_att_ne S hS))

theorem row01 (hm : 3 ≤ m) {v : Fin m × Fin 2 → ℝ} (hv : tieMatrix (Xatt m) (Xatt m) (Tatt m) *ᵥ v = 0)
    (a : Fin m) (ha : 2 ≤ a.val) (h00 : v (i0 hm, 0) = 0) (h01 : v (i0 hm, 1) = 0) (h10 : v (i1 hm, 0) = 0)
    (h11 : v (i1 hm, 1) = 0) : v (a, 1) = 0 := by
  have h := row_eq hv _ (mem01 hm a ha)
  rw [grad_sum] at h
  simp only [t01] at h
  rw [h00, h01, h10, h11] at h
  simp [Xatt, pt] at h
  linarith

theorem row02 (hm : 3 ≤ m) {v : Fin m × Fin 2 → ℝ} (hv : tieMatrix (Xatt m) (Xatt m) (Tatt m) *ᵥ v = 0)
    (a : Fin m) (ha : 3 ≤ a.val) (h00 : v (i0 hm, 0) = 0) (h01 : v (i0 hm, 1) = 0) (h20 : v (i2 hm, 0) = 0)
    (h21 : v (i2 hm, 1) = 0) : v (a, 0) = 0 := by
  have h := row_eq hv _ (mem02 hm a ha)
  rw [grad_sum] at h
  simp only [t02] at h
  rw [h00, h01, h20, h21] at h
  simp [Xatt, pt] at h
  linarith

theorem ker_att (hm : 3 ≤ m) {v : Fin m × Fin 2 → ℝ} (hv : tieMatrix (Xatt m) (Xatt m) (Tatt m) *ᵥ v = 0)
    (h00 : v (i0 hm, 0) = 0) (h01 : v (i0 hm, 1) = 0) (h10 : v (i1 hm, 0) = 0) (h11 : v (i1 hm, 1) = 0)
    (h20 : v (i2 hm, 0) = 0) : v = 0 := by
  have h21 : v (i2 hm, 1) = 0 := row01 hm hv (i2 hm) (by simp) h00 h01 h10 h11
  funext ⟨a, d⟩
  have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  have hsmall : a.val ≤ 2 → a = i0 hm ∨ a = i1 hm ∨ a = i2 hm := by
    intro h
    simp only [Fin.ext_iff, i0_val, i1_val, i2_val]
    omega
  show v (a, d) = 0
  rcases hd with rfl | rfl
  · by_cases h : 3 ≤ a.val
    · exact row02 hm hv a h h00 h01 h20 h21
    · rcases hsmall (by omega) with rfl | rfl | rfl
      · exact h00
      · exact h10
      · exact h20
  · by_cases h : 2 ≤ a.val
    · exact row01 hm hv a h h00 h01 h10 h11
    · rcases hsmall (by omega) with rfl | rfl | rfl
      · exact h01
      · exact h11
      · exact absurd (show 2 ≤ (i2 hm).val by simp) h

/-- The five free coordinates of a kernel vector. -/
def coord (hm : 3 ≤ m) : Fin 5 → Fin m × Fin 2 :=
  ![(i0 hm, 0), (i0 hm, 1), (i1 hm, 0), (i1 hm, 1), (i2 hm, 0)]

theorem maxwell_attained_proof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (T : Finset (Tri m)) (X : Config m),
      covered T = Finset.univ ∧ spans X T ∧ ((tieMatrix X X T).rank : ℤ) = 2 * (m : ℤ) - 5 := by
  refine ⟨Tatt m, Xatt m, covered_att hm, spans_att hm, ?_⟩
  apply le_antisymm
  · have h := rank_le_of_tri (Xatt m) (Xatt m) (Tatt m) (mem01 hm (i2 hm) (by simp))
      (D_att_ne _ (mem01 hm (i2 hm) (by simp)))
    rwa [nT_att hm] at h
  · set A := tieMatrix (Xatt m) (Xatt m) (Tatt m)
    let ψ : (Fin m × Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi fun r => LinearMap.proj (coord hm r)
    let f := ψ ∘ₗ (LinearMap.ker A.mulVecLin).subtype
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      have hc : ∀ r, w.1 (coord hm r) = 0 := fun r => congrFun hw r
      have hv : A *ᵥ w.1 = 0 := by
        have := LinearMap.mem_ker.mp w.2
        rwa [Matrix.mulVecLin_apply] at this
      apply Subtype.ext
      exact ker_att hm hv (hc 0) (hc 1) (hc 2) (hc 3) (hc 4)
    have hker := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
    have hrank : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
    rw [hrank]
    omega

/-- The proof has exactly the pinned statement's type. -/
example : (type_of% @maxwell_attained_proof) = (type_of% @maxwell_attained) := rfl

end StressBound
