/-
Disk7/Area.lean: the determinant `F9.sig` on points of the unit circle at heptagon angles and on the center.
For heptagon vertices `i < j < k`, `sig = 4 S (j - i) S (k - j) S (7 - (k - i))`;
for two vertices `i < j` and the center, `sig = S (2 (j - i))`. Shared by Disk7 and Disk8.
-/
import Disk7.Trig
import F9.Statement

namespace Disk7
open Real

/-- The heptagon vertex at angle `2 π n / 7`. -/
noncomputable def P (n : ℕ) : ℝ × ℝ := (Real.cos (2 * π * n / 7), Real.sin (2 * π * n / 7))

theorem P_inDisk (n : ℕ) : (P n).1 ^ 2 + (P n).2 ^ 2 ≤ 1 := by
  simp only [P]
  rw [cos_sq_add_sin_sq]

/-- Three points of the unit circle. -/
theorem sig_circle (a b c : ℝ) :
    F9.sig (cos a, sin a) (cos b, sin b) (cos c, sin c) = sin (b - a) + sin (c - b) + sin (a - c) := by
  simp only [F9.sig, sin_sub]
  ring

/-- Two points of the unit circle and the center. -/
theorem sig_center (a b : ℝ) : F9.sig (cos a, sin a) (cos b, sin b) (0, 0) = sin (b - a) := by
  simp only [F9.sig, sin_sub]
  ring

/-- A triple of heptagon vertices with gaps `j - i`, `k - j`, `7 - (k - i)`. -/
theorem sig_vertex {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < 7) :
    F9.sig (P i) (P j) (P k) = 4 * S (j - i) * S (k - j) * S (7 - (k - i)) := by
  unfold P S
  rw [sig_circle]
  have e1 : 2 * π * (j : ℝ) / 7 - 2 * π * i / 7 = 2 * (((j - i : ℕ) : ℝ) * π / 7) := by
    rw [Nat.cast_sub hij.le]; ring
  have e2 : 2 * π * (k : ℝ) / 7 - 2 * π * j / 7 = 2 * (((k - j : ℕ) : ℝ) * π / 7) := by
    rw [Nat.cast_sub hjk.le]; ring
  have e3 : 2 * π * (i : ℝ) / 7 - 2 * π * k / 7 = 2 * (((7 - (k - i) : ℕ) : ℝ) * π / 7) - 2 * π := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2, e3, sin_sub_two_pi]
  apply sin_two_mul_add_three
  rw [Nat.cast_sub hij.le, Nat.cast_sub hjk.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- Two heptagon vertices `i < j` and the center. -/
theorem sig_vertex_center {i j : ℕ} (hij : i < j) :
    F9.sig (P i) (P j) (0, 0) = S (2 * (j - i)) := by
  unfold P S
  rw [sig_center]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hij.le]; push_cast; ring

/-- Every vertex triple: `S 1 * S 1 * S 2 ≤ S a * S b * S c` when `a, b, c ≥ 1` and `a + b + c = 7`
(one gap lies in [2, 5], since three gaps from {1, 6} cannot sum to 7). -/
theorem prod_lower {u v X Y Z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : u ≤ X) (hY : u ≤ Y)
    (hZ : v ≤ Z) : u * u * v ≤ X * Y * Z :=
  mul_le_mul (mul_le_mul hX hY hu (hu.trans hX)) hZ hv (mul_nonneg (hu.trans hX) (hu.trans hY))

theorem S_prod_lower {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a + b + c = 7) :
    S 1 * S 1 * S 2 ≤ S a * S b * S c := by
  have h1 := S_one_pos.le
  have h2 := S_two_pos.le
  have ga := S_ge_one ha (by omega)
  have gb := S_ge_one hb (by omega)
  have gc := S_ge_one hc (by omega)
  rcases (show (2 ≤ c ∧ c ≤ 5) ∨ (2 ≤ a ∧ a ≤ 5) ∨ (2 ≤ b ∧ b ≤ 5) by omega) with hc' | ha' | hb'
  · exact prod_lower h1 h2 ga gb (S_ge_two hc'.1 hc'.2)
  · have := prod_lower h1 h2 gb gc (S_ge_two ha'.1 ha'.2)
    linarith [show S a * S b * S c = S b * S c * S a by ring]
  · have := prod_lower h1 h2 gc ga (S_ge_two hb'.1 hb'.2)
    linarith [show S a * S b * S c = S c * S a * S b by ring]

/-- The ear `(0, 1, 2)`: `sig = 4 S 1 S 1 S 2`. -/
theorem sig_ear : F9.sig (P 0) (P 1) (P 2) = 4 * S 1 * S 1 * S 2 := by
  have h5 : S 5 = S 2 := by simpa using S_reflect 2 (by norm_num)
  have hv := sig_vertex (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hv
  rw [hv, h5]

end Disk7
