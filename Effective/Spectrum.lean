module

public import Effective.Spec
public import NonCancellation.Skolem
public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
namespace Effective
open NonCancellation OAI.NumberTheory.Transcendence.Arith Polynomial Module

def system {N : ℕ} (c : Fin N → ℤ) (L : Type) [Field L] : LinearRecurrence L :=
  ⟨N, fun i => (c i : L)⟩

structure Spectrum {N : ℕ} (c : Fin N → ℤ) (M : ℕ) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  degree : finrank ℚ K ≤ N.factorial
  split : (system c K).charPoly.Splits
  integral : ∀ z ∈ (system c K).charPoly.roots, IsIntegral ℤ z
  height_le : ∀ z ∈ (system c K).charPoly.roots, height z ≤ (N + M + 2 : ℝ)^3
  generates : IntermediateField.adjoin ℚ {z : K | z ∈ (system c K).charPoly.roots} = ⊤

attribute [instance] Spectrum.field Spectrum.nf

def samples {K : Type} [Field K] {s : ℕ} (k : ℕ) (b : Fin s → K) :
    Matrix (Fin s × Fin (k+1)) (Fin s × Fin (k+1)) K :=
  Matrix.of fun r j => ((finProdFinEquiv r : ℕ) : K) ^ j.2.val * b j.1 ^ (finProdFinEquiv r : ℕ)

end Effective
