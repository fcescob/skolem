module

public import NonCancellation.Skolem

@[expose] public section

namespace Effective

open NonCancellation

set_option autoImplicit false

/-- Coefficients are in the order `u (n + d) = ∑ i, c[i] * u (n + i)` with `d = c.length`.
The first `d` terms are read from `a`, padding with zeros and ignoring extra entries.
For order zero the recurrence itself requires `u n = 0` for every `n`. -/
def StandardSolution (c a : List ℤ) (u : ℕ → ℤ) : Prop :=
  (LinearRecurrence.mk c.length c.get).IsSolution u ∧
    ∀ i : Fin c.length, u i = a.getD i 0

/-- Does the integer recurrence with these coefficients and initial values ever vanish? -/
def standardSkolem (p : List ℤ × List ℤ) : Prop :=
  ∃ u : ℕ → ℤ, StandardSolution p.1 p.2 u ∧ ∃ k, u k = 0

/-- One algorithm returns the entire zero set for each input: a finite list of indices
and a finite list of progressions given by their first term and step. -/
def StandardSkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
    ∀ (p : List ℤ × List ℤ) (u : ℕ → ℤ), StandardSolution p.1 p.2 u → ∀ k,
      u k = 0 ↔ k ∈ (Z p).1 ∨ ∃ q ∈ (Z p).2, ∃ t : ℕ, k = q.1 + q.2 * t

theorem standardSolution_iff_eq_recSeqList (c a : List ℤ) (u : ℕ → ℤ) :
    StandardSolution c a u ↔ u = recSeqList c a := by
  let E := LinearRecurrence.mk c.length c.get
  let init : Fin c.length → ℤ := fun i => a.getD i 0
  constructor
  · exact fun h => E.eq_mk_of_is_sol_of_eq_init' h.1 h.2
  · rintro rfl
    exact ⟨E.is_sol_mkSol init, E.mkSol_eq_init init⟩

theorem standardSolution_existsUnique (c a : List ℤ) : ∃! u, StandardSolution c a u :=
  ⟨recSeqList c a, (standardSolution_iff_eq_recSeqList _ _ _).mpr rfl,
    fun _ hu => (standardSolution_iff_eq_recSeqList _ _ _).mp hu⟩

end Effective
