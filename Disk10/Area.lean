/-
Disk10/Area.lean: the determinant `F9.sig` on points of the unit circle and on the center.
For nonagon vertices `i < j < k`, `sig = 4 S (j - i) S (k - j) S (9 - (k - i))`;
for two vertices `i < j` and the center, `sig = S (2 (j - i))` (step 3).
-/
import Disk10.Trig
import Disk10.Statement

namespace Disk10
open Real

/-- The nonagon vertex at angle `2 π n / 9`. -/
noncomputable def P (n : ℕ) : ℝ × ℝ := (Real.cos (2 * π * n / 9), Real.sin (2 * π * n / 9))

theorem W_of_lt (m : Fin 10) (h : (m : ℕ) < 9) : W m = P m := by
  simp [W, P, h.ne]

theorem W_of_eq (m : Fin 10) (h : (m : ℕ) = 9) : W m = (0, 0) := by
  simp [W, h]

/-- Step 1: three points of the unit circle. -/
theorem sig_circle (a b c : ℝ) :
    F9.sig (cos a, sin a) (cos b, sin b) (cos c, sin c) = sin (b - a) + sin (c - b) + sin (a - c) := by
  simp only [F9.sig, sin_sub]
  ring

/-- Two points of the unit circle and the center. -/
theorem sig_center (a b : ℝ) : F9.sig (cos a, sin a) (cos b, sin b) (0, 0) = sin (b - a) := by
  simp only [F9.sig, sin_sub]
  ring

/-- Step 2: a triple of nonagon vertices with gaps `j - i`, `k - j`, `9 - (k - i)`. -/
theorem sig_vertex {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < 9) :
    F9.sig (P i) (P j) (P k) = 4 * S (j - i) * S (k - j) * S (9 - (k - i)) := by
  unfold P S
  rw [sig_circle]
  have e1 : 2 * π * (j : ℝ) / 9 - 2 * π * i / 9 = 2 * (((j - i : ℕ) : ℝ) * π / 9) := by
    rw [Nat.cast_sub hij.le]; ring
  have e2 : 2 * π * (k : ℝ) / 9 - 2 * π * j / 9 = 2 * (((k - j : ℕ) : ℝ) * π / 9) := by
    rw [Nat.cast_sub hjk.le]; ring
  have e3 : 2 * π * (i : ℝ) / 9 - 2 * π * k / 9 = 2 * (((9 - (k - i) : ℕ) : ℝ) * π / 9) - 2 * π := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2, e3, sin_sub_two_pi]
  apply sin_two_mul_add_three
  rw [Nat.cast_sub hij.le, Nat.cast_sub hjk.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- Step 3: two nonagon vertices `i < j` and the center. -/
theorem sig_vertex_center {i j : ℕ} (hij : i < j) :
    F9.sig (P i) (P j) (0, 0) = S (2 * (j - i)) := by
  unfold P S
  rw [sig_center]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hij.le]; push_cast; ring

end Disk10

