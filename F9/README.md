# F9: nine points in a convex region, the lower bound F_9 ≥ α

Paper: "Nine points and their convex hull: a proof of optimality for Heilbronn's problem", 10.5281/zenodo.24868606.

## What is checked
"In Lean 4 with Mathlib we have verified the lower bound of Theorem A: there are nine points whose convex hull has area
1 and whose smallest triangle has area exactly α (Lean: `heilbronn_convex_nine_attained`, stated on the definitions of
T. Stead's `heilbronn-convex` project, copied verbatim; the proof uses only the standard axioms propext,
Classical.choice and Quot.sound). The witness is Cantrell's configuration. The upper bound F_9 ≤ α and the uniqueness
are not yet formalized."

- "Unconditional" applies to this theorem only. It takes no hypothesis about the strata of the paper's Section 2, and
  it is never attached to F_9 = α.
- The pinned statement `F9/Statement.lean` (its sha256 is in SHA256SUMS) also states the upper bound, the value and the
  uniqueness. Those three keep the pin's `sorry`. `#print axioms` shows `sorryAx` for them; this is expected.
- `F9/Bridge.lean` checks that the copied definitions elaborate identically to Stead's original challenge file
  (`F9/Challenge/HeilbronnChallenge.lean`, unmodified, under full `import Mathlib`). That file's own `sorry`
  placeholders (29) are Stead's open challenge statements; nothing in this folder's claim depends on them.

## Modules, in build order
| Module | Imports | Content |
|---|---|---|
| `Comp` | core only | rational polynomials as lists: add, mul, reduction modulo a polynomial, interval Horner bounds |
| `WData` | core only | generated data (from the paper's certificate packet): the degree-14 polynomial of c, an isolating interval, the witness coordinates in ℚ(c), m, alpha, P9 |
| `Checks`, `ChecksAlg`, `ChecksTri`, `ChecksHull` | core only | every finite fact, decided by the kernel (`decide +kernel`): interval signs, the two field identities, the 84 triangles, the convex octagon and the interior point |
| `QPoly` | Mathlib | soundness of `Comp` over ℝ |
| `Root` | Mathlib | P9 has exactly one root in the bracket |
| `Statement` | Mathlib | **the pinned statement** (definitions from Stead's challenge file, verbatim) |
| `Witness` | Mathlib | the witness: least doubled area m, m = alpha · H, alpha = the root |
| `TriVolume`, `PolyVolume8` | Mathlib | triangle area and the fan area of a convex octagon (adapted from Stead; see THIRD_PARTY_NOTICES.txt) |
| `Hull`, `Attained` | Mathlib | hull area of the witness, scaling to area 1, `F9.Solution.heilbronn_convex_nine_attained` |
| `Release` | Mathlib | the pinned theorems restated, each tied to the pinned statement by `rfl` on its type |
| `Challenge/HeilbronnChallenge`, `Bridge` | all of Mathlib | Stead's file, unmodified, and the definitional comparison `bridge_affineEquivalent` |
| `AxiomAudit`, `AxiomAuditRelease`, `BridgeAudit` | | `#print axioms` |

No `native_decide`, no custom axioms.
