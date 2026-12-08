# StressBound: Section 2 of "The smallest triangles at a Heilbronn optimum: a stress bound and a rank conjecture" (10.5281/zenodo.24961371)

Theorem 2.1 (identity stresses) and Theorem 2.2 (Maxwell bound for ties) of the paper, machine-checked in Lean 4 with
Mathlib.

## Scope
- **What is machine-checked:** Theorems 2.1 and 2.2 of the paper, in the pinned form (checked by an independent
  statement read). The deviations are listed below.
- **What is not:** the paper's rank conjecture (Conjecture 4.1), which is open.
- **Attainment:** the bound is attained, for every m ≥ 3, by a family of 2m − 5 triangles covering m points (a
  rank pattern; neither a common area nor general position is claimed). In the attaining configuration, p0 and every
  p_a = (a, a) lie on the line y = x, so it is not in general position and has no least area t > 0 as in §2.1. Its
  triangles do not share one area.

## What is checked
The source is the published v1.2 paper, "The smallest triangles at a Heilbronn optimum: a stress bound and a rank
conjecture", 10.5281/zenodo.24961371, §2.1–2.3. Notation as in Section 2 of the paper: P = (p_1, …, p_n) has least
triangle area t > 0; for a triple S, D_S is twice its signed area and σ_S = sign D_S(P); a tie is a triple of area t;
for a family T of ties, the tie matrix A_T has row σ_S∇D_S at P; a self-stress is a vector μ with μᵀA_T = 0, and
s_int = |T| − rank A_T(P) is their number; Z_2 is the space of real 2-cycles of the complex whose triangles are the
ties, and b_2 is its dimension.

`StressBound/Statement.lean` (pinned before any proof; its sha256 is in SHA256SUMS) states:

| Paper | Lean (namespace `StressBound`) |
|---|---|
| Theorem 2.1 (identity stresses): z ↦ (z_S σ_S) maps Z_2 injectively into the self-stresses; each image μ has ∑ μ_S σ_S D_S(P) = 0; hence s_int ≥ b_2 | `identity_stresses` |
| Theorem 2.2, bound: rank A_T ≤ 2n_T − 5 at every configuration; at least \|T\| − (2n_T − 5) self-stresses | `maxwell_bound` |
| Theorem 2.2, attainment for every n_T ≥ 3 | `maxwell_attained` (scope: Attainment above, N1 below) |
| Theorem 2.2, the self-stresses are invariant under affine maps | `stresses_affine_invariant` |

`StressBound/Release.lean` restates the four theorems word for word under `StressBound.Release`. Each restatement is
tied to the pinned statement by `rfl` on its type, and is closed by its proof:

| Theorem | Proof module |
|---|---|
| `identity_stresses` | `Proof21.lean` |
| `maxwell_bound` | `BoundTri.lean` (bound at X with a nondegenerate triple), `BoundAll.lean` (every X) |
| `maxwell_attained` | `Attain.lean` |
| `stresses_affine_invariant` | `ProofInv.lean` |

`StressBound/AxiomAudit.lean` prints the axioms of the four released names. They must be exactly
[propext, Classical.choice, Quot.sound]. The pinned names keep the pin's own `sorry` and must show sorryAx; this is the
audit's built-in check.

## Deviations from the paper's wording (each confirmed by an independent statement read)
1. **Triples as increasing triples.** Each triangle is listed once, as i < j < k. Neither σ_S∇D_S nor the 2-cycle
   space depends on the order: reversing the orientation negates z_S and σ_S together.
2. **T is any family of triples, not only a family of ties.**
   - Theorem 2.1 assumes D_S(P) ≠ 0 on T, which is weaker than the paper's t > 0 and is what injectivity needs.
   - The bound of Theorem 2.2 has no tie hypothesis, a strengthening.
   - For attainment the generalization weakens an existential; see Attainment above and N1.
3. **"At every configuration" is taken literally**, including X whose covered points do not span the plane. This
   literal form is the one pinned and proved. The paper's proof covers spanning X. The Lean proof reaches every X by
   perturbation: it keeps r independent rows of A_T(X), whose Gram determinant stays nonzero near X, and moves one
   triple of T to a nondegenerate position (`BoundAll.lean`).
4. **The rows at another configuration X keep the signs of P** (`tieMatrix P X T`). The paper defines A_T at P;
   nonzero row signs do not change the rank, and a zero sign only lowers it.

## Notes
- **N1 (attainment scope).** `maxwell_attained` gives, for every m ≥ 3, a family of triples covering m points that
  span the plane, with rank exactly 2m − 5. It does not require the triples to have one common area. The
  construction: p0 = (0,0), p1 = (1,0), p2 = (0,1), p_a = (a, a) for a ≥ 3, with the triples (0,1,k) for k ≥ 2 and
  (0,2,k) for k ≥ 3 (doubled areas 1, a and −a).
- **N2.** Deviations 1–4 and N1 are listed above. Deviation 3's literal form is the one pinned.
- **Remark on the Lean file (not a claim about the paper).** `rank_le_every` in `BoundAll.lean` proves the bound
  for every nonempty family T at every X, slightly more than the pin. The span hypothesis at P is used only to get
  T ≠ ∅.
