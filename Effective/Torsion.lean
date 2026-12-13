module

public import Effective.Spectrum
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section
namespace Effective
open NonCancellation Polynomial

private theorem le_torsionBound {n d : ℕ} (hn : 0 < n) (h : n.totient ≤ d) :
    n ≤ torsionBound d := by
  have ht := Nat.totient_pos.mpr hn
  have hp (p : ℕ) (hm : p ∈ n.primeFactors) : 1 < p ∧ p ≤ d + 1 := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hm
    have hl := (Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd hdvd)).trans h
    rw [Nat.totient_prime hprime] at hl
    exact ⟨hprime.one_lt, by omega⟩
  have hc : n.primeFactors.card ≤ d := by
    have hs : n.primeFactors ⊆ Finset.Ioc 1 (d + 1) := fun p hm =>
      Finset.mem_Ioc.mpr (hp p hm)
    simpa using Finset.card_le_card hs
  calc
    n ≤ n * ∏ p ∈ n.primeFactors, (p - 1) := Nat.le_mul_of_pos_right _
      (Finset.prod_pos fun p hm => Nat.sub_pos_of_lt (hp p hm).1)
    _ = n.totient * ∏ p ∈ n.primeFactors, p := (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ (2 * d) * ∏ _p ∈ n.primeFactors, (2 * d) := by
      refine Nat.mul_le_mul (by omega) (Finset.prod_le_prod fun p hm => ?_)
      have := (hp p hm).2
      omega
    _ ≤ torsionBound d := by
      rw [Finset.prod_const, torsionBound, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hc)

theorem period_free {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hd : Module.finrank ℚ K ≤ N.factorial) {x y : K}
    (hy : y ^ skolemPeriod N ≠ 0)
    (hne : x ^ skolemPeriod N ≠ y ^ skolemPeriod N) (m : ℕ) (hm : 0 < m) :
    (x ^ skolemPeriod N / y ^ skolemPeriod N) ^ m ≠ 1 := by
  intro h
  rw [← div_pow, ← pow_mul] at h
  have ho : 0 < orderOf (x / y) := Nat.pos_of_dvd_of_pos
    (orderOf_dvd_iff_pow_eq_one.mpr h) (Nat.mul_pos (skolemPeriod_pos N) hm)
  have ht : (orderOf (x / y)).totient ≤ N.factorial := by
    rw [← natDegree_cyclotomic _ ℚ, cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf _) ho]
    exact (minpoly.natDegree_le _).trans hd
  have hdvd : orderOf (x / y) ∣ skolemPeriod N :=
    Nat.dvd_factorial ho (le_torsionBound ho ht)
  have he := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [div_pow, div_eq_one_iff_eq hy] at he
  exact hne he

end Effective
