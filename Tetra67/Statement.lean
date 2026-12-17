/-
Tetra67/Statement.lean: ATTAINMENT for six and seven points in a tetrahedron.

`sdet a b c d` is the 3 × 3 determinant with rows b - a, c - a, d - a, and `vol a b c d = |sdet a b c d| / 6` is the
volume of the tetrahedron a b c d. `T` is the fixed tetrahedron with vertices (0,0,0), (1,0,0), (0,1,0), (0,0,1);
`volT = vol (T 0) (T 1) (T 2) (T 3)` (it equals 1/6). Membership in T is membership in the convex hull of its four
vertices (equivalently: the four barycentric coordinates are ≥ 0).

`LeastVolume X m` says that every four-subset i < j < k < l of X spans a tetrahedron of volume ≥ m and that some
four-subset has volume exactly m, i.e. m is the least of the C(n,4) tetrahedron volumes of X.

The two configurations are given as barycentric rows (b0, b1, b2, b3) over 45 (six points) and over 6 (seven
points); for the container T above the point with barycentric row (b0, b1, b2, b3) is (b1, b2, b3), which is how the
rows below were obtained (in reduced form). All coordinates are exact rationals, cast to ℝ.

This is attainment only: nothing is claimed about other configurations (no optimality).
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Rat.Cast.Order

namespace Tetra67

/-- Points of ℝ³. -/
abbrev P3 := Fin 3 → ℝ

/-- The signed 3 × 3 determinant with rows b - a, c - a, d - a (six times the signed volume). -/
noncomputable def sdet (a b c d : P3) : ℝ := (Matrix.of ![b - a, c - a, d - a]).det

/-- The volume of the tetrahedron a b c d. -/
noncomputable def vol (a b c d : P3) : ℝ := |sdet a b c d| / 6

/-- The fixed tetrahedron T: vertices (0,0,0), (1,0,0), (0,1,0), (0,0,1). -/
def T : Fin 4 → P3 := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The volume of T. -/
noncomputable def volT : ℝ := vol (T 0) (T 1) (T 2) (T 3)

/-- `m` is the least tetrahedron volume of the points `X`. -/
def LeastVolume {n : ℕ} (X : Fin n → P3) (m : ℝ) : Prop :=
  (∀ i j k l : Fin n, i < j → j < k → k < l → m ≤ vol (X i) (X j) (X k) (X l)) ∧
    ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ vol (X i) (X j) (X k) (X l) = m

/-- The six points (exact rationals): barycentric rows (0,0,35,10), (0,45,0,0), (0,18,7,20), (15,0,0,30),
(45,0,0,0), (15,9,21,0) over 45. -/
def P6q : Fin 6 → Fin 3 → ℚ :=
  ![![0, 7/9, 2/9], ![1, 0, 0], ![2/5, 7/45, 4/9], ![0, 0, 2/3], ![0, 0, 0], ![1/5, 7/15, 0]]

/-- The seven points (exact rationals): barycentric rows (0,0,6,0), (0,1,2,3), (0,5,0,1), (1,0,0,5), (3,0,2,1),
(5,1,0,0), (1,3,2,0) over 6. -/
def P7q : Fin 7 → Fin 3 → ℚ :=
  ![![0, 1, 0], ![1/6, 1/3, 1/2], ![5/6, 0, 1/6], ![0, 0, 5/6], ![0, 1/3, 1/6], ![1/6, 0, 0], ![1/2, 1/3, 0]]

/-- The six points in ℝ³. -/
noncomputable def P6 (i : Fin 6) : P3 := fun j => (P6q i j : ℝ)

/-- The seven points in ℝ³. -/
noncomputable def P7 (i : Fin 7) : P3 := fun j => (P7q i j : ℝ)

/-- Six points: the six points lie in T and their least tetrahedron volume is (14/135) · vol(T). -/
def six_attainment : Prop :=
  (∀ i, P6 i ∈ convexHull ℝ (Set.range T)) ∧ LeastVolume P6 (14 / 135 * volT)

/-- Seven points: the seven points lie in T and their least tetrahedron volume is (7/108) · vol(T). -/
def seven_attainment : Prop :=
  (∀ i, P7 i ∈ convexHull ℝ (Set.range T)) ∧ LeastVolume P7 (7 / 108 * volT)

/-- Six points, existential form. -/
def six_exists : Prop :=
  ∃ X : Fin 6 → P3, (∀ i, X i ∈ convexHull ℝ (Set.range T)) ∧ LeastVolume X (14 / 135 * volT)

/-- Seven points, existential form. -/
def seven_exists : Prop :=
  ∃ X : Fin 7 → P3, (∀ i, X i ∈ convexHull ℝ (Set.range T)) ∧ LeastVolume X (7 / 108 * volT)

end Tetra67
