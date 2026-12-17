/-
F11/Statement.lean: eleven points, own convex hull. Cantrell's eleven points give the lower bound
2/47 ≤ h_convex 11.

`F9.h_convex`, `F9.AdmissibleScore`, `F9.minTri`, `F9.triples` and `F9.sig` are the library's pinned definitions
(`F9/Statement.lean`, copied from T. Stead's `HeilbronnChallenge.lean`). New here: only the `Fact` instance that the
165 triples of `Fin 11` are nonempty, which `F9.minTri` and `F9.h_convex` need at n = 11.
The proofs are in `F11/Release.lean`; the `sorry`s below are the pinned placeholders.
-/
import F9.Statement

namespace F11

/-- The 165 triples `i < j < k` of `Fin 11` are nonempty. -/
instance triples_nonempty : Fact ((F9.triples 11).Nonempty) :=
  ⟨⟨(0, 1, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩⟩

/-- Some eleven points with convex hull of area 1 have least doubled triangle area 2 · (2/47). -/
theorem cantrell_admissible : F9.AdmissibleScore 11 (2 / 47) := by
  sorry

/-- Cantrell's lower bound for the convex Heilbronn function at n = 11. -/
theorem cantrell_eleven : (2 : ℝ) / 47 ≤ F9.h_convex 11 := by
  sorry

end F11
