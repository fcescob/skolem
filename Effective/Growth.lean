module

public import Effective.LocalGrowth
public import Effective.UnitBound
import Effective.LowerHeight

public section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Module

/-- Uniform effective non-cancellation. A single natural parameter bounds the
number-field data, the place step, the polynomial and root data, and inverse
precision. No bound on heights of exceptional subspaces is assumed. -/
theorem nonCancellation :
    ∃ T : ℕ → ℕ, Computable T ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
        Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ k →
      ∀ (v : Place K), ArithmeticJacobian.step v ≤ k →
      ∀ (s : ℕ), 1 ≤ s → s ≤ k → ∀ (Q : Fin s → Polynomial K) (b : Fin s → K),
        (∀ i, b i ≠ 0) → (∀ i, Q i ≠ 0) → (∀ i, (Q i).natDegree ≤ k) →
        (∀ i j, height ((Q i).coeff j) ≤ k) → (∀ i, height (b i) ≤ k) →
        (∀ i j, i ≠ j → ∀ r : ℕ, 0 < r → (b i / b j) ^ r ≠ 1) →
      ∀ ε : ℝ, 1 / (k : ℝ) ≤ ε → ∀ m : ℕ, T k < m → ∀ i,
        v.abv (b i) ^ m * Real.exp (-ε * m) ≤ v.abv (∑ j, (Q j).eval (m : K) * b j ^ m) := by
  obtain ⟨B,hB,h⟩ := local_bound
  obtain ⟨T,hT,ht⟩ := effective_growth B hB h
  obtain ⟨L,hL,sep⟩ := height_separation
  refine ⟨fun k => T (k + L k), hT.comp (Primrec.nat_add.to_comp.comp .id hL), ?_⟩
  intro k hk K _ _ hd hD v hv s hs hsk Q b hb hq hqd hqc hbh hfree ε he m hm i
  have hkl : k ≤ k + L k := Nat.le_add_right ..
  have hkr : (k : ℝ) ≤ ↑(k + L k) := Nat.cast_le.mpr hkl
  have hg (i j) (hij : i ≠ j) : 1 ≤ (↑(k + L k) : ℝ) * height (b i / b j) := by
    exact (sep k K hd _ (div_ne_zero (hb i) (hb j)) (hfree i j hij)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) (height_nonneg _))
  refine le_trans ?_ (ht _ (hk.trans hkl) K (hd.trans hkl) (hD.trans hkr) v (hv.trans hkr) s hs
    (hsk.trans hkl) Q b hb hq (fun j => (hqd j).trans hkl) (fun j r => (hqc j r).trans hkr)
    (fun j => (hbh j).trans hkr) hg m hm i)
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hl := (one_div_le_one_div_of_le hpos hkr).trans he
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (v.abv.nonneg _) _)
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) m),
    (show -(m : ℝ) / ↑(k + L k) = -(1 / (↑(k + L k) : ℝ)) * m by ring)]

end Effective
