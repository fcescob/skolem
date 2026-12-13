import Positive

-- These statements avoid all project-defined predicates and all solver
-- parameters. Run `lake env lean Audit.lean` after the default `lake build`.
set_option autoImplicit false

namespace Audit

theorem decision : ComputablePred (fun p : List ℤ × List ℤ =>
    ∃ u : ℕ → ℤ, ((LinearRecurrence.mk p.1.length p.1.get).IsSolution u ∧
      ∀ i : Fin p.1.length, u i = p.2.getD i 0) ∧ ∃ n, u n = 0) :=
  Effective.skolem_decidable

theorem zero_set :
    ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
      ∀ (p : List ℤ × List ℤ) (u : ℕ → ℤ),
        ((LinearRecurrence.mk p.1.length p.1.get).IsSolution u ∧
          ∀ i : Fin p.1.length, u i = p.2.getD i 0) → ∀ n,
        u n = 0 ↔ n ∈ (Z p).1 ∨ ∃ q ∈ (Z p).2, ∃ t : ℕ, n = q.1 + q.2 * t :=
  Effective.skolem_zero_set

theorem well_posed (c a : List ℤ) :
    ∃! u : ℕ → ℤ, (LinearRecurrence.mk c.length c.get).IsSolution u ∧
      ∀ i : Fin c.length, u i = a.getD i 0 :=
  Effective.standardSolution_existsUnique c a

theorem uniform_bound :
    ∃ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P ∧ Computable₂ B ∧
      ∀ (N M : ℕ) (c : Fin N → ℤ) (u : ℕ → ℤ), (LinearRecurrence.mk N c).IsSolution u →
        (∀ i, |c i| ≤ M) → (∀ i : Fin N, |u i| ≤ M) → 0 < P N ∧
        ((∃ n, u n = 0) → ∃ n ≤ B N M, u n = 0) ∧
        ∀ n m, B N M < n → B N M < m → n ≡ m [MOD P N] → (u n = 0 ↔ u m = 0) := by
  obtain ⟨B,hB,h⟩ := Effective.skolem_bound
  exact ⟨_, B, NonCancellation.primrec_skolemPeriod.to_comp, hB, h⟩

/-- On every promised input, the Boolean answer refers to the unique Mathlib
solution. No effectiveness assumption on the roots or the torus is supplied. -/
theorem positivity : ∃ f : List ℤ × List ℤ → Bool, Computable f ∧
    ∀ a init : List ℤ, init.length = a.length →
      (LinearRecurrence.mk a.length (fun i => (a.get i : ℚ))).charPoly.Separable →
      (LinearRecurrence.mk a.length (fun i => (a.get i : ℚ))).charPoly.coeff 0 ≠ 0 →
      ∀ u : ℕ → ℤ, (LinearRecurrence.mk a.length a.get).IsSolution u →
        (∀ i : Fin a.length, u i = init.getD i 0) →
        (f (a, init) = true ↔ ∀ m, 0 ≤ u m) := by
  obtain ⟨f,hf,hs⟩ := Positive.positivity_decision
  exact ⟨f, hf, fun a init len sep hn u sol hi => hs a init len sep hn u ⟨sol, hi⟩⟩

end Audit

#print LinearRecurrence.IsSolution
#print NonCancellation.recSeq
#print Audit.decision
#print Audit.zero_set
#print Audit.uniform_bound
#print Audit.positivity
#print Positive.IsSimpleRecurrence
#check Positive.thresholds
#check Effective.nonCancellation
#check Effective.skolem_bound

open Lean in
run_elab do
  for name in #[``Audit.decision, ``Audit.zero_set, ``Audit.well_posed, ``Audit.uniform_bound,
      ``Audit.positivity, ``Positive.positivity_decision, ``Positive.thresholds, ``Positive.Orbit.bound,
      ``Effective.skolem_decidable, ``Effective.skolem_zero_set, ``Effective.skolem_bound,
      ``Effective.nonCancellation, ``Effective.local_bound] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"
    logInfo m!"{name}: {deps}"
