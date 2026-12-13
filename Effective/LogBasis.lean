module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section
noncomputable section

namespace Effective

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields Module

theorem log_basis {K ι : Type} [Field K] [CharZero K] [Fintype ι] (z : ι → K)
    (hz : IntermediateField.adjoin ℚ (Set.range z) = ⊤) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I K Ω[K⁄ℚ]) (r : I → ι),
      ∀ j, b j = dlog ℚ (z (r j)) := by
  obtain ⟨I, r, hr, hspan, hli⟩ := exists_linearIndependent' K (dlog ℚ ∘ z)
  have htop : Submodule.span K (Set.range ((dlog ℚ ∘ z) ∘ r)) = ⊤ := by
    rw [hspan, Set.range_comp, span_dlog_eq, ← dSpan_adjoin, hz]
    exact dSpan_univ ℚ
  exact ⟨I, Fintype.ofInjective r hr, Basis.mk hli htop.ge, r, fun j => Basis.mk_apply _ _ j⟩

theorem derivative_relation {K I ι : Type} [Field K] [CharZero K] [Fintype ι]
    (z : ι → K) (b : Basis I K Ω[K⁄ℚ]) (i : I) :
    ∑ j, b.repr (dlog ℚ (z j)) i * z j =
      b.repr (dlog ℚ (∑ j, z j)) i * ∑ j, z j := by
  calc
    _ = b.coord i (∑ j, z j • dlog ℚ (z j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      simp only [self_smul_dlog, ← map_sum]
      rw [← self_smul_dlog, map_smul, smul_eq_mul, mul_comm]
      rfl

theorem algebraic_quotient {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : dlog ℚ x = dlog ℚ y) :
    IsAlgebraic ℚ (x / y) := by
  rw [← D_eq_zero, ← self_smul_dlog, dlog_div ℚ hx hy, he, sub_self, smul_zero]

end Effective
