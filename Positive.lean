module

public import Positive.Orbit
public import Positive.Signs
public import Positive.Threshold

/-!
# Positivity of simple integer linear recurrences

`positivity_decision` is total on all list pairs. Correctness is required
for simple inputs with the prescribed initial length and nonzero constant
coefficient. The two thresholds are computable; no closed form is claimed.
-/

public section
namespace Positive

theorem thresholds : ∃ T : ℕ → ℕ → ℕ, Computable₂ T ∧
    PositivityThresholdWith T ∧ PositivityFiniteWith T := by
  obtain ⟨_,hB,orb⟩ := Orbit.bound
  obtain ⟨_,ht,hs⟩ := signs_of_orbit hB orb
  exact threshold_of_signs ht hs

theorem positivity_decision : positivityDecision := by
  obtain ⟨_,ht,_,hf⟩ := thresholds
  exact decide_of_finite ht hf

end Positive
