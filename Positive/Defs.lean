module

public import Effective
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Positive
open OAI.NumberTheory.Transcendence.Arith Polynomial Module
open scoped ComplexConjugate

/-- A bounded integer equation, in ascending degree order. -/
def Small (k : ℕ) (z : ℂ) : Prop :=
  ∃ (d : ℕ) (c : ℕ → ℤ), d ≤ k ∧ c d ≠ 0 ∧ (∀ j ≤ d, |c j| ≤ k) ∧
    ∑ j ∈ Finset.range (d+1), (c j : ℂ) * z ^ j = 0

/-- A witness to a negative value on a torus orbit, after any given starting index. -/
def OrbitBound (B : ℕ → ℕ) : Prop :=
  ∀ (k s t : ℕ), s ≤ k → t ≤ k → ∀ (a b w : Fin s → ℂ),
    (∀ i, Small k (a i)) → (∀ i, Small k (b i)) → (∀ i, b i ≠ 0) →
    (∀ i, ‖w i‖ = 1) → (∀ i, w i ^ 2 * conj (b i) = b i) →
    (∃ n ≥ t, (∑ i, a i * w i ^ n).re < 0) →
    ∃ n ≥ t, n ≤ B k ∧ (∑ i, a i * w i ^ n).re < 0

/-- Sign detection and finite verification for a simple power sum. -/
def SignBound (B : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
    Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ k →
    ∀ (s : ℕ), s ≤ k → ∀ (a b : Fin s → K),
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → (∀ i, height (a i) ≤ k) →
    (∀ i, height (b i) ≤ k) →
    (∀ i j, i ≠ j → ∀ r : ℕ, 0 < r → (b i / b j) ^ r ≠ 1) →
    ∀ u : ℕ → ℤ, (∀ m : ℕ, (u m : K) = ∑ i, a i * b i ^ m) →
    ((∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, B k ≤ m → 0 ≤ u m) ∧
    ((∀ m ≤ B k, 0 ≤ u m) → ∀ m, 0 ≤ u m)

/-- Coordinates of a complex field over an ordered field, including nonstandard models. -/
structure Plane (F R : Type) [Field F] [Field R] where
  re : F → R
  im : F → R
  bar : F → F
  incl : R →+* F
  I : F
  I_sq : I ^ 2 = -1
  coords : ∀ x, x = incl (re x) + incl (im x) * I
  star : ∀ x, bar x = incl (re x) - incl (im x) * I
  re_incl : ∀ x, re (incl x) = x
  im_incl : ∀ x, im (incl x) = 0
  re_I : re I = 0
  im_I : im I = 1
  re_add : ∀ x y, re (x+y) = re x + re y
  im_add : ∀ x y, im (x+y) = im x + im y
  re_mul : ∀ x y, re (x*y) = re x * re y - im x * im y
  im_mul : ∀ x y, im (x*y) = re x * im y + im x * re y
  re_bar : ∀ x, re (bar x) = re x
  im_bar : ∀ x, im (bar x) = -im x

end Positive
