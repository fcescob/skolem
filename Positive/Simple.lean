module

public import Positive.Defs
import Effective.Cramer
import Effective.Discriminant

public section
noncomputable section
namespace Positive
open Effective NonCancellation OAI.NumberTheory.Transcendence.Arith Polynomial Module

/-- A power sum with nonzero coefficients and pairwise nontorsion root ratios.
The empty sum represents an identically zero progression. -/
structure SimpleExpansion (k : ℕ) (u : ℕ → ℤ) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  degree : finrank ℚ K ≤ k
  disc : Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ k
  s : ℕ
  length : s ≤ k
  a : Fin s → K
  b : Fin s → K
  coeffs : ∀ i, a i ≠ 0
  roots : ∀ i, b i ≠ 0
  coeffHeight : ∀ i, height (a i) ≤ k
  rootHeight : ∀ i, height (b i) ≤ k
  free : ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (b i / b j) ^ m ≠ 1
  eqn : ∀ m : ℕ, (u m : K) = ∑ i, a i * b i ^ m

attribute [instance] SimpleExpansion.field SimpleExpansion.nf

private theorem simple_multiplicity {N M : ℕ} {c : Fin N → ℤ}
    (hsep : (system c ℚ).charPoly.Separable) (E : Spectrum c M) (z : E.K) :
    (system c E.K).charPoly.rootMultiplicity z ≤ 1 := by
  have hmap : (system c ℚ).charPoly.map (algebraMap ℚ E.K) = (system c E.K).charPoly := by
    rw [← LinearRecurrence.charPoly_map]
    simp [LinearRecurrence.map, system, Function.comp_def]
  rw [← hmap]
  exact rootMultiplicity_le_one_of_separable hsep.map z

/-- On each progression a separable recurrence has constant polynomial factors,
with all arithmetic parameters bounded by a single computable function. -/
theorem simple_expansion : ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
    ∀ (N M : ℕ) (c u : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u i| ≤ M) →
      (system c ℚ).charPoly.Separable → ∀ r < skolemPeriod N,
        Nonempty (SimpleExpansion (f N M)
          (fun m => recSeq N c u (N + skolemPeriod N * m + r))) := by
  obtain ⟨D, hD, disc⟩ := disc_bound
  obtain ⟨A, hA, coeff⟩ := coefficient_bound
  let f (k : ℕ) := k + D k + A k
  have hf : Computable f := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp .id hD) hA
  refine ⟨fun n m => f (rawSize n m), hf.comp₂ rawSize_computable, ?_⟩
  intro N M c u hc hu hsep r hr
  obtain ⟨e, he⟩ := raw_expansion_of_multiplicity c u hc hu hr (Nat.zero_le N)
    (simple_multiplicity hsep)
  have hC (i) : e.Q i = C ((e.Q i).coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (he i))
  let k := rawSize N M
  have hk : k ≤ f k := by unfold f; omega
  refine ⟨{ K := e.K
            degree := e.degree.trans hk
            disc := (disc e).trans (Nat.cast_le.mpr (show D k ≤ f k by unfold f; omega))
            s := e.s
            length := e.length.trans hk
            a := fun i => (e.Q i).coeff 0
            b := e.b
            coeffs := ?_
            roots := e.roots
            coeffHeight := fun i => (coeff e i 0).trans
              (Nat.cast_le.mpr (show A k ≤ f k by unfold f; omega))
            rootHeight := fun i => (e.rootHeight i).trans (Nat.cast_le.mpr hk)
            free := e.free
            eqn := ?_ }⟩
  · intro i hi
    exact e.polys i ((hC i).trans (by rw [hi, map_zero]))
  · intro m
    rw [e.eqn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev := congrArg (Polynomial.eval (m : e.K)) (hC i)
    rw [eval_C] at hev
    rw [hev]

end Positive
