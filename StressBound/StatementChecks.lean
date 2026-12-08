/-
StressBound/StatementChecks.lean: sanity checks of the DEFINITIONS in StressBound/Statement.lean. They prove nothing of the
paper; they check that the definitions mean what the paper says.
* `D_eq`: D_S is the familiar (x_j - x_i)(y_k - y_i) - (x_k - x_i)(y_j - y_i).
* `D_expand`: D_S(X + h V) = D_S(X) + h <gradD S X, V> + h² D_S(V). The linear term of D_S at X is therefore
  <gradD S X, ·>, i.e. `gradD` IS the gradient of D_S (D_S is quadratic, so this identity determines it).
-/
import StressBound.Statement

namespace StressBound

variable {n : ℕ}

theorem D_eq (S : Tri n) (X : Config n) :
    D S X = (X S.1.2.1 0 - X S.1.1 0) * (X S.1.2.2 1 - X S.1.1 1)
      - (X S.1.2.2 0 - X S.1.1 0) * (X S.1.2.1 1 - X S.1.1 1) := by
  simp [D, Matrix.det_fin_two]
  ring

theorem D_expand (S : Tri n) (X V : Config n) (h : ℝ) :
    D S (X + h • V) = D S X + h * ∑ ac : Fin n × Fin 2, gradD S X ac * V ac.1 ac.2 + h ^ 2 * D S V := by
  obtain ⟨⟨i, j, k⟩, hij, hjk⟩ := S
  have hne1 : i ≠ j := ne_of_lt hij
  have hne2 : j ≠ k := ne_of_lt hjk
  have hne3 : i ≠ k := ne_of_lt (lt_trans hij hjk)
  simp only [D_eq, gradD, Fintype.sum_prod_type, Fin.sum_univ_two, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, one_ne_zero, if_false, Fin.isValue]
  ring

end StressBound
