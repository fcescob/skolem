module

public import Effective.Spec
import Effective.Rigidity
import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer
import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerBound
import OAI.NumberTheory.EffectiveVojta.Extraction.Dictionary

public section
namespace Effective
open OAI.NumberTheory.EffectiveVojta ManySortedModel Transfer

private noncomputable def arithmetic : ArithmeticEvent.{1} :=
  transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound

-- The symbol dictionary must agree on every tag used in the arithmetic
-- event and the new query, not just those in the upstream Vojta solver.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem dictionary : Traceable (request arithmetic rigidity).trail := by agree_dict

/-- The proof search terminates for every k, uniformly over fields and places. -/
theorem local_bound : ∃ B : ℕ → ℕ, Computable B ∧ LocalBound B :=
  effective_bound arithmetic rigidity dictionary

theorem unit_bound : ∃ B : ℕ → ℕ, Computable B ∧ UnitBound B := by
  obtain ⟨B,hB,h⟩ := local_bound
  refine ⟨B,hB,?_⟩
  intro k K _ _ s x H hH hs hd hp hne hz hh hsep
  simpa only [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step, add_zero] using
    h k K s x H (.inf Classical.ofNonempty) hH hs hd hp hne (.inl hz) hh hsep

end Effective
