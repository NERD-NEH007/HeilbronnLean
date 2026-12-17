/-
FiveTri/Basic.lean: the standard triangle (0,0), (1,0), (0,1) and three containment bounds.

For points of the standard triangle (doubled area 1), every doubled triangle area, every quadrilateral shoelace sum and
every pentagon shoelace sum is at most 1, in any order of the points. Each sum is affine in each point separately, so it
is at most its largest value at the vertices (`aff`), and those 3, 81 and 243 vertex values are checked by `norm_num`.
-/
import F9.Statement
import Mathlib.Tactic.LinearCombination

namespace FiveTri

/-- `p` lies in the closed standard triangle with vertices (0,0), (1,0), (0,1). -/
def InStd (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1

/-- Twice the signed area of the quadrilateral `abcd` (shoelace, fan from `a`). -/
def S4 (a b c d : ℝ × ℝ) : ℝ := F9.sig a b c + F9.sig a c d

/-- Twice the signed area of the pentagon `abcde` (shoelace, fan from `a`). -/
def S5 (a b c d e : ℝ × ℝ) : ℝ := F9.sig a b c + F9.sig a c d + F9.sig a d e

/-- A function affine on the standard triangle that is at most 1 at the three vertices is at most 1 on it. -/
theorem aff {g : ℝ × ℝ → ℝ}
    (hg : ∀ x : ℝ × ℝ, g x = (1 - x.1 - x.2) * g (0, 0) + x.1 * g (1, 0) + x.2 * g (0, 1))
    {p : ℝ × ℝ} (hp : InStd p) (h0 : g (0, 0) ≤ 1) (h1 : g (1, 0) ≤ 1) (h2 : g (0, 1) ≤ 1) : g p ≤ 1 := by
  obtain ⟨ha, hb, hc⟩ := hp
  rw [hg p]
  nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - p.1 - p.2),
    mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem sig_le {a b c : ℝ × ℝ} (ha : InStd a) (hb : InStd b) (hc : InStd c) : F9.sig a b c ≤ 1 := by
  refine aff (g := fun x => F9.sig x b c) (fun x => by dsimp only [F9.sig]; ring) ha ?_ ?_ ?_ <;>
  refine aff (g := fun x => F9.sig _ x c) (fun x => by dsimp only [F9.sig]; ring) hb ?_ ?_ ?_ <;>
  refine aff (g := fun x => F9.sig _ _ x) (fun x => by dsimp only [F9.sig]; ring) hc ?_ ?_ ?_ <;>
  norm_num [F9.sig]

theorem S4_le {a b c d : ℝ × ℝ} (ha : InStd a) (hb : InStd b) (hc : InStd c) (hd : InStd d) :
    S4 a b c d ≤ 1 := by
  refine aff (g := fun x => S4 x b c d) (fun x => by dsimp only [S4, F9.sig]; ring) ha ?_ ?_ ?_ <;>
  refine aff (g := fun x => S4 _ x c d) (fun x => by dsimp only [S4, F9.sig]; ring) hb ?_ ?_ ?_ <;>
  refine aff (g := fun x => S4 _ _ x d) (fun x => by dsimp only [S4, F9.sig]; ring) hc ?_ ?_ ?_ <;>
  refine aff (g := fun x => S4 _ _ _ x) (fun x => by dsimp only [S4, F9.sig]; ring) hd ?_ ?_ ?_ <;>
  norm_num [S4, F9.sig]

theorem S5_le {a b c d e : ℝ × ℝ} (ha : InStd a) (hb : InStd b) (hc : InStd c) (hd : InStd d) (he : InStd e) :
    S5 a b c d e ≤ 1 := by
  refine aff (g := fun x => S5 x b c d e) (fun x => by dsimp only [S5, F9.sig]; ring) ha ?_ ?_ ?_ <;>
  refine aff (g := fun x => S5 _ x c d e) (fun x => by dsimp only [S5, F9.sig]; ring) hb ?_ ?_ ?_ <;>
  refine aff (g := fun x => S5 _ _ x d e) (fun x => by dsimp only [S5, F9.sig]; ring) hc ?_ ?_ ?_ <;>
  refine aff (g := fun x => S5 _ _ _ x e) (fun x => by dsimp only [S5, F9.sig]; ring) hd ?_ ?_ ?_ <;>
  refine aff (g := fun x => S5 _ _ _ _ x) (fun x => by dsimp only [S5, F9.sig]; ring) he ?_ ?_ ?_ <;>
  norm_num [S5, F9.sig]

/-- Pentagon step (Gauss's identity). With ears `E i`, middle triangles `M i = P - E (i-1) - E (i+1)` and doubled
area `P ≤ 1`, the ten triangles cannot all exceed `t = (5 - √5)/10`. -/
theorem pent (t P E0 E1 E2 E3 E4 M0 M1 M2 M3 M4 : ℝ) (ht2 : 5 * t ^ 2 - 5 * t + 1 = 0)
    (hlo : 2763 / 10000 < t) (hhi : t < 2764 / 10000) (hP : P ≤ 1)
    (hE0 : t < E0) (hE1 : t < E1) (hE2 : t < E2) (hE3 : t < E3) (hE4 : t < E4)
    (hM0 : t < M0) (hM1 : t < M1) (hM2 : t < M2) (hM3 : t < M3) (hM4 : t < M4)
    (hD0 : M0 = P - E4 - E1) (hD1 : M1 = P - E0 - E2) (hD2 : M2 = P - E1 - E3) (hD3 : M3 = P - E2 - E4)
    (hD4 : M4 = P - E3 - E0)
    (hG : P ^ 2 - P * (E0 + E1 + E2 + E3 + E4) + (E0 * E1 + E1 * E2 + E2 * E3 + E3 * E4 + E4 * E0) = 0) :
    False := by
  have hP0 : 0 < P := by linarith
  have htp : t * P ≤ t := by nlinarith
  have x0 : 0 < E0 - t * P := by linarith
  have x1 : 0 < E1 - t * P := by linarith
  have x2 : 0 < E2 - t * P := by linarith
  have x3 : 0 < E3 - t * P := by linarith
  have x4 : 0 < E4 - t * P := by linarith
  have s0 : 0 ≤ (1 - 3 * t) * P - (E4 - t * P) - (E1 - t * P) := by linarith
  have s1 : 0 ≤ (1 - 3 * t) * P - (E0 - t * P) - (E2 - t * P) := by linarith
  have s2 : 0 ≤ (1 - 3 * t) * P - (E1 - t * P) - (E3 - t * P) := by linarith
  have s3 : 0 ≤ (1 - 3 * t) * P - (E2 - t * P) - (E4 - t * P) := by linarith
  have s4 : 0 ≤ (1 - 3 * t) * P - (E3 - t * P) - (E0 - t * P) := by linarith
  have key : (E0 - t * P) * (E1 - t * P) + (E1 - t * P) * (E2 - t * P) + (E2 - t * P) * (E3 - t * P)
      + (E3 - t * P) * (E4 - t * P) + (E4 - t * P) * (E0 - t * P)
      = (1 - 2 * t) * P * ((E0 - t * P) + (E1 - t * P) + (E2 - t * P) + (E3 - t * P) + (E4 - t * P)) := by
    linear_combination hG - P ^ 2 * ht2
  have pos : 0 < (1 - t) * P * ((E0 - t * P) + (E1 - t * P) + (E2 - t * P) + (E3 - t * P) + (E4 - t * P)) :=
    mul_pos (mul_pos (by linarith) hP0) (by linarith)
  nlinarith [mul_nonneg x0.le s0, mul_nonneg x1.le s1, mul_nonneg x2.le s2, mul_nonneg x3.le s3,
    mul_nonneg x4.le s4]

/-- Non-realizable sign patterns: a three-term Grassmann-Plücker relation with three positive terms. -/
theorem gp3 (x1 y1 x2 y2 x3 y3 : ℝ) (h : x1 * y1 + x2 * y2 + x3 * y3 = 0)
    (h1 : 0 < x1) (h1' : 0 < y1) (h2 : 0 < x2) (h2' : 0 < y2) (h3 : 0 < x3) (h3' : 0 < y3) : False := by
  nlinarith [mul_pos h1 h1', mul_pos h2 h2', mul_pos h3 h3']

end FiveTri
