/-
ExactShare/Checker.lean: the executable check of the energy certificates and of the sign cover at six points.
Definitions and small table checks only; `Proof.lean` proves what an accepted certificate means over the reals.
-/
import ExactShare.Certs

namespace AreaShare

/-- The twenty index triples: the ten through point `0` first, then the other ten. -/
def tri6 : ℕ → Fin 6 × Fin 6 × Fin 6 := fun k =>
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 4, 5),
   (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5), (1, 4, 5), (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)].getD k
    (0, 0, 0)

/-- Row `k` writes the doubled area of triple `k` in the ten areas through point `0`. -/
def rowA (k i : ℕ) : ℤ :=
  (([[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, -1, 0, 0, 1], [1, 0, -1, 0, 0, 1], [1, 0, 0, -1, 0, 0, 1], [0, 1, -1, 0, 0, 0, 0, 1],
    [0, 1, 0, -1, 0, 0, 0, 0, 1], [0, 0, 1, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, -1, 0, 1],
    [0, 0, 0, 0, 1, 0, -1, 0, 1], [0, 0, 0, 0, 0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, -1, 1]] :
    List (List ℤ)).getD k []).getD i 0

/-- Sign of triple `k` in the sign word `w`: positive through point `0`, otherwise read from bit `k - 10`. -/
def sgn (w k : ℕ) : ℤ := if k < 10 then 1 else if w.testBit (k - 10) then -1 else 1

/-- The coordinate form `x ↦ x a`. -/
def unitV (a i : ℕ) : ℤ := if i = a then 1 else 0

/-- Slack forms in the ten areas and `m` (coordinate `10`): `|D_k| - m` for `k < 20`, then `m`, then `15 m - 2 |D_k|`. -/
def slackV (w k i : ℕ) : ℤ :=
  if k < 20 then (if i < 10 then sgn w k * rowA k i else -1)
  else if k = 20 then unitV 10 i
  else (if i < 10 then -2 * sgn w (k - 21) * rowA (k - 21) i else 15)

/-- The five Plücker relations among the areas through point `0`. -/
def plu0 : List (List (ℤ × ℕ × ℕ)) :=
  [[(1, 0, 7), (-1, 1, 5), (1, 2, 4)], [(1, 0, 8), (-1, 1, 6), (1, 3, 4)], [(1, 0, 9), (-1, 2, 6), (1, 3, 5)],
   [(1, 1, 9), (-1, 2, 8), (1, 3, 7)], [(1, 4, 9), (-1, 5, 8), (1, 6, 7)]]

/-- A weighted product of two linear forms. -/
abbrev Term := ℤ × (ℕ → ℤ) × (ℕ → ℤ)

/-- The energy minus `73 m ^ 2`, as weighted squares. -/
def enTerms : List Term := (-73, unitV 10, unitV 10) :: (List.range 20).map fun k => (1, rowA k, rowA k)
def pairTerms (w : ℕ) (c : Cert) : List Term := c.b.map fun t => (-t.2.2, slackV w t.1, slackV w t.2.1)
def pluTerms (c : Cert) : List Term :=
  (List.zipWith (fun e g => g.map fun t : ℤ × ℕ × ℕ => (-(e * t.1), unitV t.2.1, unitV t.2.2)) c.e plu0).flatten
def sqTerms (c : Cert) : List Term := c.l.map fun v => (-1, fun i => v.getD i 0, fun i => v.getD i 0)

/-- Everything that is subtracted in the certificate identity. -/
def certTerms (w : ℕ) (c : Cert) : List Term := pairTerms w c ++ (pluTerms c ++ sqTerms c)

/-- Coefficient `(i, j)` of the symmetric matrix of a list of weighted products (twice the quadratic form). -/
def coef (T : List Term) (i j : ℕ) : ℤ := (T.map fun t => t.1 * (t.2.1 i * t.2.2 j + t.2.1 j * t.2.2 i)).sum

/-- The matrix of `enTerms`, written out (`enM_eq`). -/
def enM (i j : ℕ) : ℤ :=
  (([[8, -2, -2, -2, 2, 2, 2, 0, 0, 0, 0],
    [-2, 8, -2, -2, -2, 0, 0, 2, 2, 0, 0],
    [-2, -2, 8, -2, 0, -2, 0, -2, 0, 2, 0],
    [-2, -2, -2, 8, 0, 0, -2, 0, -2, -2, 0],
    [2, -2, 0, 0, 8, -2, -2, 2, 2, 0, 0],
    [2, 0, -2, 0, -2, 8, -2, -2, 0, 2, 0],
    [2, 0, 0, -2, -2, -2, 8, 0, -2, -2, 0],
    [0, 2, -2, 0, 2, -2, 0, 8, -2, 2, 0],
    [0, 2, 0, -2, 2, 0, -2, -2, 8, -2, 0],
    [0, 0, 2, -2, 0, 2, -2, 2, -2, 8, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -146]] :
    List (List ℤ)).getD i []).getD j 0

theorem enM_eq : ∀ i < 11, ∀ j < 11, enM i j = coef enTerms i j := by decide +kernel

/-- What the certificate leaves over; it must be diagonally dominant. -/
def rem (w : ℕ) (c : Cert) (i j : ℕ) : ℤ := c.N * enM i j + coef (certTerms w c) i j

/-- The checker: positive factor, nonnegative weights, diagonally dominant remainder. -/
def certOK (w : ℕ) (c : Cert) : Bool :=
  decide (0 < c.N) && c.b.all (fun t => decide (0 ≤ t.2.2)) &&
    (List.range 11).all fun i =>
      decide (((List.range 11).map fun j => if j = i then 0 else ((rem w c i j).natAbs : ℤ)).sum ≤ rem w c i i)

/-- Three-term Plücker relations with pivots `1` to `5`, as signed products of two of the twenty areas. -/
def plu : List ((ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) :=
  [((-1, 0, 13), (1, 1, 11), (-1, 2, 10)), ((-1, 0, 14), (1, 1, 12), (-1, 3, 10)), ((-1, 0, 15), (1, 2, 12), (-1, 3, 11)),
   ((-1, 1, 15), (1, 2, 14), (-1, 3, 13)), ((1, 10, 15), (-1, 11, 14), (1, 12, 13)), ((1, 0, 16), (-1, 4, 11), (1, 5, 10)),
   ((1, 0, 17), (-1, 4, 12), (1, 6, 10)), ((1, 0, 18), (-1, 5, 12), (1, 6, 11)), ((-1, 4, 18), (1, 5, 17), (-1, 6, 16)),
   ((-1, 10, 18), (1, 11, 17), (-1, 12, 16)), ((-1, 1, 16), (1, 4, 13), (-1, 7, 10)), ((-1, 1, 17), (1, 4, 14), (-1, 8, 10)),
   ((1, 1, 19), (-1, 7, 14), (1, 8, 13)), ((1, 4, 19), (-1, 7, 17), (1, 8, 16)), ((1, 10, 19), (-1, 13, 17), (1, 14, 16)),
   ((1, 2, 16), (-1, 5, 13), (1, 7, 11)), ((-1, 2, 18), (1, 5, 15), (-1, 9, 11)), ((-1, 2, 19), (1, 7, 15), (-1, 9, 13)),
   ((-1, 5, 19), (1, 7, 18), (-1, 9, 16)), ((-1, 11, 19), (1, 13, 18), (-1, 15, 16)), ((1, 3, 17), (-1, 6, 14), (1, 8, 12)),
   ((1, 3, 18), (-1, 6, 15), (1, 9, 12)), ((1, 3, 19), (-1, 8, 15), (1, 9, 14)), ((1, 6, 19), (-1, 8, 18), (1, 9, 17)),
   ((1, 12, 19), (-1, 14, 18), (1, 15, 17))]

/-- Sign of a signed product in the word `w`. -/
def sgnT (w : ℕ) (t : ℤ × ℕ × ℕ) : ℤ := t.1 * (sgn w t.2.1 * sgn w t.2.2)

/-- The word violates a relation: its three products all have the same sign. -/
def badWord (w : ℕ) : Bool := plu.any fun g => sgnT w g.1 == sgnT w g.2.1 && sgnT w g.1 == sgnT w g.2.2

/-- The sign cover: each of the 1024 words violates a relation, is the convex word `0`, or has a certificate. -/
theorem words_cover : (List.range 1024).all (fun w => badWord w || w == 0 || (certs.map Prod.fst).contains w) = true := by
  decide +kernel

end AreaShare
