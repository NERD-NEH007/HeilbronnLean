/-
StressBound/Statement.lean: the pinned statement of Section 2 (Theorems 2.1 and 2.2) of the published paper
v1.2, "The smallest triangles at a Heilbronn optimum: a stress bound and a rank conjecture", 10.5281/zenodo.24961371
(Sections 2.1-2.3).

Definitions (paper Section 2.1-2.2), all concrete:
* A configuration of n labeled points in the plane: `Config n = Fin n → Fin 2 → ℝ` (point i = (X i 0, X i 1)).
* A triple S = (i, j, k): `Tri n`, the triples with i < j < k. Each triangle (tie) is listed ONCE, by its increasing
  labels (DEVIATION 1 below).
* `D S X = det(p_j - p_i, p_k - p_i)` (twice the signed area), with Mathlib's 2 x 2 determinant (rows p_j - p_i and
  p_k - p_i; the determinant of the transpose is the same).
* `sigma P S = sign D_S(P)` (Mathlib `Real.sign`).
* `gradD S X` = the gradient of D_S at X, one entry per coordinate (point a, axis c), written out. That it IS the
  gradient is checked in StressBound/StatementChecks.lean (`D_expand`: D_S(X + h V) = D_S(X) + h <gradD S X, V> + h² D_S(V)).
* The tie matrix `tieMatrix P X T` (rows S ∈ T, columns (a, c)): row S = sigma_S(P) ∇D_S(X). The paper's A_T at P is
  `tieMatrix P P T`; at another configuration X the paper keeps the signs of P (the rank does not depend on them).
* Self-stresses: `selfStresses P T` = {μ ∈ ℝ^T : μᵀ A_T(P) = 0}; `sint P T = |T| - rank A_T(P)` (an integer).
* The complex: oriented edges are antisymmetric vectors on Fin n × Fin n (`edge a b = [a,b] - [b,a]`); the boundary of
  the triangle (i, j, k) is [j,k] - [i,k] + [i,j]; `Z2 T` = the kernel of z ↦ ∑ z_S ∂S; `b2 T = dim Z2`.
* `covered T` = the points used by T, `nT T` its size; `spans X T`: the covered points of X span the plane affinely.

Statements (each `sorry` is a theorem still to prove; nothing here is a claim of proof):
* `identity_stresses` = Theorem 2.1, in four parts: z ↦ (z_S sigma_S)_S maps Z_2 into the self-stresses, injectively;
  each image μ has ∑ μ_S sigma_S D_S(P) = 0; hence s_int ≥ b_2. Hypothesis: D_S(P) ≠ 0 on T (the paper's t > 0).
* `maxwell_bound` = Theorem 2.2, first and third sentences: if the covered points of P span the plane affinely, then
  rank A_T ≤ 2 n_T - 5 at EVERY configuration X, and s_int ≥ |T| - (2 n_T - 5).
* `maxwell_attained` = Theorem 2.2, "the bound is attained for every n_T ≥ 3".
* `stresses_affine_invariant` = Theorem 2.2, last clause: the self-stresses are invariant under affine maps x ↦ Bx + c
  with det B ≠ 0 (each configuration with its own signs).

DEVIATIONS from the paper's wording:
1. Ties are listed by increasing labels, so T is a SET of triangles, as in the paper's complex whose triangles are the
   ties. sigma_S D_S = |D_S| does not depend on the order, and the orientation of the boundary is the one of (i, j, k).
2. Generality: T is any family of triples with D_S(P) ≠ 0 (Theorem 2.1) or any family (Theorem 2.2); the paper's T is
   a family of ties (one common area t), a special case. Nothing in either proof uses the common area except the
   rewriting D_S(P) = 2 sigma_S t, which the stated second claim does not need.
3. "At every configuration" (Theorem 2.2) is stated literally, for every X, also those whose covered points do not
   span the plane. The paper's proof covers spanning X; the rest needs lower semicontinuity of the rank.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Data.Real.Sign

namespace StressBound

open Matrix

/-- A configuration of `n` labeled points in the plane: point `i` is `(X i 0, X i 1)`. -/
abbrev Config (n : ℕ) := Fin n → Fin 2 → ℝ

/-- A triple `S = (i, j, k)` with `i < j < k`: one triangle, listed once. -/
abbrev Tri (n : ℕ) := {S : Fin n × Fin n × Fin n // S.1 < S.2.1 ∧ S.2.1 < S.2.2}

variable {n : ℕ}

/-- `D_S(X) = det(p_j - p_i, p_k - p_i)`, twice the signed area of the triangle `S = (i, j, k)`. -/
noncomputable def D (S : Tri n) (X : Config n) : ℝ :=
  Matrix.det (Matrix.of ![X S.1.2.1 - X S.1.1, X S.1.2.2 - X S.1.1])

/-- `σ_S = sign D_S(P)`. -/
noncomputable def sigma (P : Config n) (S : Tri n) : ℝ := Real.sign (D S P)

/-- The gradient of `D_S` at `X`, entry `(a, c)` = ∂D_S/∂(coordinate c of point a), written out. -/
def gradD (S : Tri n) (X : Config n) : Fin n × Fin 2 → ℝ := fun ac =>
  (if ac.1 = S.1.1 then (if ac.2 = 0 then X S.1.2.1 1 - X S.1.2.2 1 else X S.1.2.2 0 - X S.1.2.1 0) else 0)
  + (if ac.1 = S.1.2.1 then (if ac.2 = 0 then X S.1.2.2 1 - X S.1.1 1 else X S.1.1 0 - X S.1.2.2 0) else 0)
  + (if ac.1 = S.1.2.2 then (if ac.2 = 0 then X S.1.1 1 - X S.1.2.1 1 else X S.1.2.1 0 - X S.1.1 0) else 0)

/-- The tie matrix with the signs of `P`, evaluated at the configuration `X`: row `S` is `σ_S(P) ∇D_S(X)`.
The paper's `A_T` is `tieMatrix P P T`. -/
noncomputable def tieMatrix (P X : Config n) (T : Finset (Tri n)) : Matrix T (Fin n × Fin 2) ℝ :=
  Matrix.of fun S ac => sigma P S.1 * gradD S.1 X ac

/-- The self-stresses of `T` at `P`: `μ ∈ ℝ^T` with `μᵀ A_T = 0`. -/
noncomputable def selfStresses (P : Config n) (T : Finset (Tri n)) : Submodule ℝ (T → ℝ) :=
  LinearMap.ker (Matrix.vecMulLinear (tieMatrix P P T))

/-- `s_int = |T| - rank A_T(P)`. -/
noncomputable def sint (P : Config n) (T : Finset (Tri n)) : ℤ :=
  (T.card : ℤ) - ((tieMatrix P P T).rank : ℤ)

/-- The oriented edge `[a, b] = -[b, a]`, as an antisymmetric vector on `Fin n × Fin n`. -/
def edge (a b : Fin n) : Fin n × Fin n → ℝ := fun e =>
  (if e = (a, b) then 1 else 0) - (if e = (b, a) then 1 else 0)

/-- The boundary matrix: row `S = (i, j, k)` is `∂S = [j,k] - [i,k] + [i,j]`. -/
def bdry (T : Finset (Tri n)) : Matrix T (Fin n × Fin n) ℝ :=
  Matrix.of fun S e => edge S.1.1.2.1 S.1.1.2.2 e - edge S.1.1.1 S.1.1.2.2 e + edge S.1.1.1 S.1.1.2.1 e

/-- The real 2-cycles of the complex whose triangles are `T`: `z` with `∑ z_S ∂S = 0`. -/
noncomputable def Z2 (T : Finset (Tri n)) : Submodule ℝ (T → ℝ) :=
  LinearMap.ker (Matrix.vecMulLinear (bdry T))

/-- `b_2 = dim Z_2`. -/
noncomputable def b2 (T : Finset (Tri n)) : ℕ := Module.finrank ℝ (Z2 T)

/-- The points covered by `T`. -/
def covered (T : Finset (Tri n)) : Finset (Fin n) :=
  T.biUnion fun S => {S.1.1, S.1.2.1, S.1.2.2}

/-- `n_T`, the number of covered points. -/
def nT (T : Finset (Tri n)) : ℕ := (covered T).card

/-- The covered points of `X` span the plane affinely. -/
def spans (X : Config n) (T : Finset (Tri n)) : Prop :=
  affineSpan ℝ ((fun i => X i) '' (covered T : Set (Fin n))) = ⊤

/-- **Theorem 2.1 (identity stresses).** `z ↦ (z_S σ_S)_S` sends `Z_2` injectively into the self-stresses of `T`,
each of these `μ` has `∑ μ_S σ_S D_S(P) = 0`, and hence `s_int ≥ b_2`. -/
theorem identity_stresses (P : Config n) (T : Finset (Tri n)) (hP : ∀ S ∈ T, D S P ≠ 0) :
    (∀ z ∈ Z2 T, (fun S : T => z S * sigma P S.1) ∈ selfStresses P T) ∧
    Set.InjOn (fun z : T → ℝ => fun S : T => z S * sigma P S.1) (Z2 T : Set (T → ℝ)) ∧
    (∀ z ∈ Z2 T, ∑ S : T, (z S * sigma P S.1) * sigma P S.1 * D S.1 P = 0) ∧
    ((b2 T : ℕ) : ℤ) ≤ sint P T := by
  sorry

/-- **Theorem 2.2 (Maxwell bound for ties), bound.** If the covered points of `P` span the plane affinely, then
`rank A_T ≤ 2 n_T - 5` at every configuration, and `T` has at least `|T| - (2 n_T - 5)` self-stresses. -/
theorem maxwell_bound (P : Config n) (T : Finset (Tri n)) (hspan : spans P T) :
    (∀ X : Config n, ((tieMatrix P X T).rank : ℤ) ≤ 2 * (nT T : ℤ) - 5) ∧
    (T.card : ℤ) - (2 * (nT T : ℤ) - 5) ≤ sint P T := by
  sorry

/-- **Theorem 2.2, attainment.** For every `m ≥ 3` some family of triples covering `m` points that span the plane
has `rank A_T = 2m - 5`. -/
theorem maxwell_attained (m : ℕ) (hm : 3 ≤ m) :
    ∃ (T : Finset (Tri m)) (X : Config m),
      covered T = Finset.univ ∧ spans X T ∧ ((tieMatrix X X T).rank : ℤ) = 2 * (m : ℤ) - 5 := by
  sorry

/-- **Theorem 2.2, invariance.** The self-stresses are invariant under affine maps `x ↦ B x + c`, `det B ≠ 0`. -/
theorem stresses_affine_invariant (P : Config n) (T : Finset (Tri n)) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin 2 → ℝ) (hB : B.det ≠ 0) :
    selfStresses (fun i => B *ᵥ P i + c) T = selfStresses P T := by
  sorry

end StressBound
