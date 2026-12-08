/-
ConjM1/Release.lean: the four theorems of `ConjM1/Statement.lean` (the Conjecture M paper v1.2, Theorems 2.1 and
2.2), restated word for word under `ConjM1.Release`, each tied to the pinned statement by `rfl` on its type and closed
by its proof (Proof21, BoundAll, Attain, ProofInv). ConjM1/Statement.lean itself keeps its own `sorry`s;
`#print axioms` on the pinned names shows sorryAx, which is the audit's built-in check.
The axiom audit (ConjM1/AxiomAudit.lean) runs on the names below.
-/
import ConjM1.Proof21
import ConjM1.ProofInv
import ConjM1.BoundAll
import ConjM1.Attain

namespace ConjM1.Release
open ConjM1 Matrix

variable {n : ℕ}

/-- **Theorem 2.1 (identity stresses).** -/
theorem identity_stresses (P : Config n) (T : Finset (Tri n)) (hP : ∀ S ∈ T, D S P ≠ 0) :
    (∀ z ∈ Z2 T, (fun S : T => z S * sigma P S.1) ∈ selfStresses P T) ∧
    Set.InjOn (fun z : T → ℝ => fun S : T => z S * sigma P S.1) (Z2 T : Set (T → ℝ)) ∧
    (∀ z ∈ Z2 T, ∑ S : T, (z S * sigma P S.1) * sigma P S.1 * D S.1 P = 0) ∧
    ((b2 T : ℕ) : ℤ) ≤ sint P T :=
  identity_stresses_proof P T hP

example : (type_of% @ConjM1.Release.identity_stresses) = (type_of% @ConjM1.identity_stresses) := rfl

/-- **Theorem 2.2 (Maxwell bound for ties), bound.** -/
theorem maxwell_bound (P : Config n) (T : Finset (Tri n)) (hspan : spans P T) :
    (∀ X : Config n, ((tieMatrix P X T).rank : ℤ) ≤ 2 * (nT T : ℤ) - 5) ∧
    (T.card : ℤ) - (2 * (nT T : ℤ) - 5) ≤ sint P T :=
  maxwell_bound_proof P T hspan

example : (type_of% @ConjM1.Release.maxwell_bound) = (type_of% @ConjM1.maxwell_bound) := rfl

/-- **Theorem 2.2, attainment.** -/
theorem maxwell_attained (m : ℕ) (hm : 3 ≤ m) :
    ∃ (T : Finset (Tri m)) (X : Config m),
      covered T = Finset.univ ∧ spans X T ∧ ((tieMatrix X X T).rank : ℤ) = 2 * (m : ℤ) - 5 :=
  maxwell_attained_proof m hm

example : (type_of% @ConjM1.Release.maxwell_attained) = (type_of% @ConjM1.maxwell_attained) := rfl

/-- **Theorem 2.2, invariance.** -/
theorem stresses_affine_invariant (P : Config n) (T : Finset (Tri n)) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin 2 → ℝ) (hB : B.det ≠ 0) :
    selfStresses (fun i => B *ᵥ P i + c) T = selfStresses P T :=
  stresses_affine_invariant_proof P T B c hB

example : (type_of% @ConjM1.Release.stresses_affine_invariant) = (type_of% @ConjM1.stresses_affine_invariant) :=
  rfl

end ConjM1.Release
