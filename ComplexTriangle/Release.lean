import ComplexTriangle.Statement
import ComplexTriangle.Proof

/-!
The nine theorems pinned in `ComplexTriangle/Statement.lean`, each restated word for word and proved from
`ComplexTriangle/Proof.lean`. After each one, an `example` fails the build unless the released theorem has the type of the pinned one
(`type_of% ... = type_of% ... := rfl`).
-/

namespace ComplexTriangle.Release
open Matrix ComplexTriangle

/-! ### H1: both quantities are genuine suprema -/

theorem triangleFloor_bddAbove {m : ℕ} (h : 3 ≤ m) : BddAbove {t | TriangleFloor m t} :=
  ComplexTriangle.Proof.triangleFloor_bddAbove h

example : type_of% @ComplexTriangle.Release.triangleFloor_bddAbove = type_of% @ComplexTriangle.triangleFloor_bddAbove := rfl

theorem minorFloor_bddAbove {n : ℕ} (h : 3 ≤ n) : BddAbove {t | MinorFloor n t} :=
  ComplexTriangle.Proof.minorFloor_bddAbove h

example : type_of% @ComplexTriangle.Release.minorFloor_bddAbove = type_of% @ComplexTriangle.minorFloor_bddAbove := rfl

theorem D_pos {m : ℕ} (h : 3 ≤ m) : 0 < D m :=
  ComplexTriangle.Proof.D_pos h

example : type_of% @ComplexTriangle.Release.D_pos = type_of% @ComplexTriangle.D_pos := rfl

theorem D_antitone {a b : ℕ} (ha : 3 ≤ a) (h : a ≤ b) : D b ≤ D a :=
  ComplexTriangle.Proof.D_antitone ha h

example : type_of% @ComplexTriangle.Release.D_antitone = type_of% @ComplexTriangle.D_antitone := rfl

/-! ### H2: from points to frames -/

theorem M_ge {n : ℕ} (h : 3 ≤ n) : D n ^ 2 / (16 * (n.choose 3 : ℝ)) ≤ M n :=
  ComplexTriangle.Proof.M_ge h

example : type_of% @ComplexTriangle.Release.M_ge = type_of% @ComplexTriangle.M_ge := rfl

/-! ### H3: from frames to points -/

theorem M_le {n : ℕ} (h : 18 ≤ n) : M n ≤ 16 * (6 / (n : ℝ)) ^ 3 * D (n / 6) ^ 2 :=
  ComplexTriangle.Proof.M_le h

example : type_of% @ComplexTriangle.Release.M_le = type_of% @ComplexTriangle.M_le := rfl

/-! ### H4: the elementary bound that any theorem on `D` has to beat -/

theorem D_le_elementary {m : ℕ} (h : 3 ≤ m) : D m ≤ 28 / Real.sqrt m :=
  ComplexTriangle.Proof.D_le_elementary h

example : type_of% @ComplexTriangle.Release.D_le_elementary = type_of% @ComplexTriangle.D_le_elementary := rfl

/-! ### H5: how a power bound transfers -/

theorem M_le_of_D_le {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : ∀ m : ℕ, 3 ≤ m → D m ≤ C * (m : ℝ) ^ (-b)) :
    ∃ C' : ℝ, ∀ n : ℕ, 18 ≤ n → M n ≤ C' * (n : ℝ) ^ (-(3 + 2 * b)) :=
  ComplexTriangle.Proof.M_le_of_D_le hC hb h

example : type_of% @ComplexTriangle.Release.M_le_of_D_le = type_of% @ComplexTriangle.M_le_of_D_le := rfl

theorem M_ge_of_D_ge {C b : ℝ} (hC : 0 < C) (h : ∀ m : ℕ, 3 ≤ m → C * (m : ℝ) ^ (-b) ≤ D m) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → C' * (n : ℝ) ^ (-(3 + 2 * b)) ≤ M n :=
  ComplexTriangle.Proof.M_ge_of_D_ge hC h

example : type_of% @ComplexTriangle.Release.M_ge_of_D_ge = type_of% @ComplexTriangle.M_ge_of_D_ge := rfl

end ComplexTriangle.Release
