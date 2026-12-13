module

public import Positive.Defs
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower

public section
noncomputable section
namespace Positive

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields

private theorem dlog_monomial {F : Type} [Field F] [CharZero F] {s : ℕ}
    (z : Fin s → F) (hz : ∀ i, z i ≠ 0) (E : Fin s → ℕ) (t : Finset (Fin s)) :
    dlog ℚ (∏ i ∈ t, z i ^ E i) = ∑ i ∈ t, (E i : F) • dlog ℚ (z i) := by
  have hpow (i : Fin s) (n : ℕ) : dlog ℚ (z i ^ n) = (n : F) • dlog ℚ (z i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, dlog_mul ℚ (pow_ne_zero n (hz i)) (hz i), ih, Nat.cast_succ,
        add_smul, one_smul]
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : ∏ k ∈ t, z k ^ E k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hz k)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      dlog_mul ℚ (pow_ne_zero _ (hz i)) ht, ih, hpow]

/-- A critical value of a Laurent sum subject to monomial relations is algebraic. -/
theorem critical_algebraic {F : Type} [Field F] [CharZero F] {s d : ℕ}
    (a b z : Fin s → F) (A B : Fin d → Fin s → ℕ) (μ : Fin d → F)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hb : ∀ i, IsAlgebraic ℚ (b i))
    (hz : ∀ i, z i ≠ 0)
    (hrel : ∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i)
    (hc : ∀ i, a i * z i - b i / z i = ∑ j, μ j * ((A j i : F) - B j i)) :
    IsAlgebraic ℚ (∑ i, (a i * z i + b i / z i)) := by
  have hterm (i : Fin s) : KaehlerDifferential.D ℚ F (a i * z i + b i / z i) =
      (a i * z i - b i / z i) • dlog ℚ (z i) := by
    simp only [map_add, div_eq_mul_inv, Derivation.leibniz, D_eq_zero.mpr (ha i),
      D_eq_zero.mpr (hb i), smul_zero, add_zero, ← self_smul_dlog, dlog_inv,
      smul_smul, smul_neg, sub_smul, ← sub_eq_add_neg]
  rw [← D_eq_zero, map_sum]
  simp only [hterm, hc, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.smul_sum]
  simp only [sub_smul, Finset.sum_sub_distrib, ← dlog_monomial z hz, hrel j,
    sub_self, smul_zero]

end Positive
