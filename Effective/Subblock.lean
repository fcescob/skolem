module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace Effective

/-- A bound for one summand in every nonempty subblock controls every summand
in the full block. Each removal costs at most a factor of `exp (2 * H)`. -/
theorem smallest_to_largest {K ι : Type} [Field K] (v : AbsoluteValue K ℝ)
    (s : Finset ι) (x : ι → K) (H : ℝ) (hH : 1 ≤ H)
    (h : ∀ t ⊆ s, t.Nonempty → ∃ j ∈ t, v (x j) ≤ Real.exp H * v (∑ i ∈ t, x i)) :
    ∀ i ∈ s, v (x i) ≤ Real.exp (2 * s.card * H) * v (∑ j ∈ s, x j) := by
  classical
  have hstep : 1 + Real.exp H ≤ Real.exp (2 * H) := by
    rw [two_mul, Real.exp_add]
    have htwo : 2 ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
    nlinarith
  induction s using Finset.eraseInduction with
  | _ s ih =>
    intro i hi
    obtain ⟨j, hj, hjx⟩ := h s (Finset.Subset.refl s) ⟨i, hi⟩
    by_cases hij : i = j
    · subst i
      have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
      refine hjx.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (v.nonneg _))
      nlinarith
    have hrem : v (∑ k ∈ s.erase j, x k) ≤ Real.exp (2 * H) * v (∑ k ∈ s, x k) := by
      rw [Finset.sum_erase_eq_sub hj]
      calc
        _ ≤ v (∑ k ∈ s, x k) + v (x j) := v.sub_le_add _ _
        _ ≤ (1 + Real.exp H) * v (∑ k ∈ s, x k) := by
          rw [add_mul, one_mul]
          exact add_le_add le_rfl hjx
        _ ≤ _ := mul_le_mul_of_nonneg_right hstep (v.nonneg _)
    refine (ih j hj (fun t ht => h t (ht.trans (Finset.erase_subset _ _))) i
      (Finset.mem_erase.mpr ⟨hij, hi⟩)).trans ?_
    refine (mul_le_mul_of_nonneg_left hrem (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, ← Finset.card_erase_add_one hj, Nat.cast_add, Nat.cast_one]
    ring_nf

end Effective
