module

public import Effective.Decision
public import Effective.Growth
public import Effective.ZeroThreshold
public import Effective.Progression

/-!
# Effective Skolem–Mahler–Lech for integer recurrences

Run `sh verify.sh` from the repository root. Start with `Audit.lean` for the
statements in terms of Mathlib's `LinearRecurrence.IsSolution`, `ComputablePred`
and `Computable`. Orders are unbounded; neither simplicity nor nondegeneracy is
assumed. This is a computability proof, not an implementation of a fast solver.

* `Effective.Search` applies the many-sorted proof search and arithmetic
  Jacobian bound of OpenAI's `openai/math` to a local cancellation event.
  `Effective.Rigidity` rules out a limiting counterexample by differentiating
  a minimal relation. `Effective.Growth` gives the local lower bound.
* For exact zeros, `Effective.Progression` treats one residue class at a time,
  grouping roots with torsion ratios and retaining polynomial factors for
  repeated roots. This uses the linear recurrence results of TauCeti and
  Google DeepMind's PaperLib. `Effective.ZeroThreshold` makes the cutoff uniform.
* `Effective.Decision` turns this into a finite prefix and one period of
  progression starts, using Mathlib's coefficient order throughout.
-/

public section
namespace Effective
open NonCancellation

theorem progression_threshold : ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
    ∀ (N M : ℕ) (c u : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u i| ≤ M) →
      ∀ r < skolemPeriod N, (∀ m : ℕ, recSeq N c u (N + skolemPeriod N * m + r) = 0) ∨
        ∀ m : ℕ, f N M < m → recSeq N c u (N + skolemPeriod N * m + r) ≠ 0 := by
  obtain ⟨B,hB,hunit⟩ := unit_bound
  obtain ⟨T,hT,ht⟩ := uniform_threshold B hB hunit
  obtain ⟨size,hsize,expand⟩ := uniform_expansion
  refine ⟨_,hT.comp₂ hsize,?_⟩
  intro N M c u hc hu r hr
  obtain ⟨e⟩ := expand N M c u hc hu r hr
  rcases e.s.eq_zero_or_pos with hz | hp
  · left
    intro m
    have : IsEmpty (Fin e.s) := ⟨fun i => (Nat.not_lt_zero i.val) (hz ▸ i.isLt)⟩
    have he := e.eqn m
    rw [Fintype.sum_empty] at he
    exact Int.cast_eq_zero.mp he
  · exact Or.inr (ht e hp)

/-- A uniform computable first-zero bound and periodicity threshold depending
only on the order and a common bound for the input coefficients and values. -/
theorem skolem_bound : ∃ b : ℕ → ℕ → ℕ, Computable₂ b ∧ SkolemBound b := by
  obtain ⟨f,hf,ctrl⟩ := progression_threshold
  let b (n m : ℕ) := n + skolemPeriod n * (f n m + 1)
  have hb : Computable₂ b := Primrec.nat_add.to_comp.comp₂ Primrec₂.left.to_comp
    (Primrec.nat_mul.to_comp.comp₂ (primrec_skolemPeriod.to_comp.comp₂ Primrec₂.left.to_comp)
      (Computable.succ.comp₂ hf))
  refine ⟨b, hb, ?_⟩
  intro n m c u sol hc hu
  have h := threshold_spec (skolemPeriod_pos _) (ctrl n m c (fun i => u i) hc hu)
  rw [recSeq_eq_of_solution sol] at h
  exact ⟨skolemPeriod_pos _, h.2.mpr, h.1⟩

/-- Decidability and a computable description of the entire zero set. -/
theorem skolem : ComputablePred standardSkolem ∧ StandardSkolemZeroSet := by
  obtain ⟨_, hb, bound⟩ := skolem_bound
  exact decide_of_bound hb bound

theorem skolem_decidable : ComputablePred standardSkolem := skolem.1

theorem skolem_zero_set : StandardSkolemZeroSet := skolem.2

end Effective
