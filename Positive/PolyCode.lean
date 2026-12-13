module

public import Positive.Defs
import NonCancellation.Skolem
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
noncomputable section
namespace Positive
open OAI.NumberTheory.Transcendence.Arith Polynomial Module

theorem Small.mono {k l : ℕ} {a : ℂ} (ha : Small k a) (h : k ≤ l) : Small l a := by
  obtain ⟨d, c, hd, hc, hb, he⟩ := ha
  exact ⟨d, c, hd.trans h, hc, fun j hj => (hb j hj).trans (Int.ofNat_le.mpr h), he⟩

/-- The same affine height bounds a common denominator and the archimedean
size of every coefficient. Clearing that denominator costs at most their product. -/
private lemma small_of_affineHeight {k h : ℕ} {p : ℚ[X]} {z : ℂ}
    (hm : p.Monic) (hk : p.natDegree ≤ k) (hh : affineHeight p.coeff ≤ h)
    (hz : aeval z p = 0) : Small (k + 3 ^ h * 3 ^ h) z := by
  have hb : Real.exp (jointDegree p.coeff * affineHeight p.coeff) ≤ ((3 ^ h : ℕ) : ℝ) := by
    rw [jointDegree_rat, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ Real.exp (h * 1) := Real.exp_le_exp.mpr (by simpa using hh)
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  obtain ⟨d, hd, hd', hi⟩ := exists_nat_denom p.finite_range_coeff
  choose c hc using fun j => IsIntegrallyClosed.algebraMap_eq_of_integral (hi j)
  have he (j : ℕ) : (c j : ℂ) = d * algebraMap ℚ ℂ (p.coeff j) := by
    have hj : (c j : ℚ) = d * p.coeff j := hc j
    simpa only [map_intCast, map_mul, map_natCast] using congrArg (algebraMap ℚ ℂ) hj
  refine ⟨p.natDegree, c, hk.trans (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · intro hzero
    have hl := he p.natDegree
    rw [hzero, Int.cast_zero, hm.coeff_natDegree, map_one, mul_one] at hl
    exact (Nat.cast_ne_zero.mpr hd.ne') hl.symm
  · intro j _
    have hj : ‖algebraMap ℚ ℂ (p.coeff j)‖ ≤ ((3 ^ h : ℕ) : ℝ) :=
      (Emb.abv_le_affineHeight ⟨none, algebraMap ℚ ℂ⟩ p.finite_range_coeff j).trans hb
    have hnorm : ‖(c j : ℂ)‖ ≤ ((k + 3 ^ h * 3 ^ h : ℕ) : ℝ) := by
      rw [he, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_mul]
      exact (mul_le_mul (hd'.trans hb) hj (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [Complex.norm_intCast] at hnorm
    exact_mod_cast hnorm
  · rw [aeval_eq_sum_range] at hz
    simp only [Algebra.smul_def] at hz
    simp_rw [he, mul_assoc]
    rw [← Finset.mul_sum, hz, mul_zero]

theorem small_uniform : ∃ L : ℕ → ℕ, Computable L ∧ ∀ k : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
    ∀ (σ : K →+* ℂ) (a : K), height a ≤ k → Small (L k) (σ a) := by
  let B (k : ℕ) := 3 ^ (k * (1 + k))
  refine ⟨fun k => k + B k * B k, ?_, ?_⟩
  · have hb : Primrec B := NonCancellation.primrec_pow.comp (.const 3)
      (Primrec.nat_mul.comp .id (Primrec.nat_add.comp (.const 1) .id))
    exact (Primrec.nat_add.comp .id (Primrec.nat_mul.comp hb hb)).to_comp
  intro k K _ _ hk σ a ha
  have hd : (minpoly ℚ a).natDegree ≤ k := by
    rw [← jointDegree_const (ι := Unit)]
    exact (jointDegree_le _).trans hk
  refine small_of_affineHeight (h := k * (1 + k))
    (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral) hd ?_ ?_
  · let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    have hh := affineHeight_minpoly_le (τ a)
    rw [minpoly.algHom_eq τ τ.injective a, height_map] at hh
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact hh.trans (mul_le_mul (Nat.cast_le.mpr hd)
      (add_le_add (by linarith [Real.log_two_lt_d9]) ha)
      (add_nonneg (Real.log_nonneg (by norm_num)) (height_nonneg _)) (by positivity))
  · rw [← minpoly.algHom_eq σ.toRatAlgHom σ.toRatAlgHom.injective a]
    exact minpoly.aeval _ _

end Positive
