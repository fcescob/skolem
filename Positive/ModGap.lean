module

public import Positive.Defs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

public section
noncomputable section
namespace Positive
open OAI.NumberTheory.Transcendence.Arith Module
open scoped ComplexConjugate

private def gapExponent (k : ℕ) : ℕ := k * k * (1 + 4 * k)

/-- The two conjugate images need not lie in the same copy of the number field.
Their compositum has degree at most `k * k`. -/
private lemma squared_gap {k : ℕ} {K : Type} [Field K] [NumberField K]
    (hk : finrank ℚ K ≤ k) (σ : K →+* ℂ) (t : K) (ht : height t ≤ 2 * k)
    (hz : ‖σ t‖ < 1) : 1 / (3 : ℝ) ^ gapExponent k ≤ 1 - ‖σ t‖ ^ 2 := by
  let τ := (starRingEnd ℂ).comp σ
  let v := Sum.elim (fun _ : Unit => σ t) (fun _ : Unit => τ t)
  have halg (φ : K →+* ℂ) : IsAlgebraic ℚ (φ t) :=
    (Algebra.IsAlgebraic.isAlgebraic t).algHom φ.toRatAlgHom
  have : NumberField (jointField v) := by
    apply jointDegree_pos_iff.mp
    apply (jointDegree_pos_iff_of_finite (Set.finite_range v)).mpr
    rintro (i | i)
    · exact halg σ
    · exact halg τ
  have hd (φ : K →+* ℂ) : jointDegree (fun _ : Unit => φ t) ≤ k := by
    rw [jointDegree_map φ (fun _ : Unit => t)]
    exact (jointDegree_le _).trans hk
  have hv : jointDegree v ≤ k * k :=
    (jointDegree_sumElim_le _ _).trans (Nat.mul_le_mul (hd σ) (hd τ))
  let ι := (jointField v).val.toRingHom
  let u := jointRep v (Sum.inl ())
  let w := jointRep v (Sum.inr ())
  let x := 1 - u * w
  have hu : ι u = σ t := rfl
  have hw : ι w = τ t := rfl
  have hdeg : (minpoly ℚ x).natDegree ≤ k * k := by
    rw [← jointDegree_const (ι := Unit)]
    exact (jointDegree_le _).trans hv
  have hheight : height x ≤ 1 + 4 * k := by
    refine (height_sub_le 1 (u * w)).trans ?_
    rw [height_one]
    have hmul := height_mul_le u w
    rw [← height_map ι u, ← height_map ι w, hu, hw, height_map, height_map] at hmul
    linarith only [hmul, ht, Real.log_two_lt_d9]
  have hp : 0 < 1 - ‖σ t‖ ^ 2 := by nlinarith only [hz, norm_nonneg (σ t)]
  have hnorm : ‖ι x‖ = 1 - ‖σ t‖ ^ 2 := by
    rw [show x = 1 - u * w from rfl, map_sub, map_one, map_mul, hu, hw]
    change ‖1 - σ t * conj (σ t)‖ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hnorm
    exact hp.ne hnorm
  rw [← hnorm, one_div]
  refine le_trans ?_ (le_norm_map ι hx)
  rw [Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc
    _ ≤ Real.exp ((gapExponent k : ℝ) * 1) := by
      apply Real.exp_le_exp.mpr
      simpa only [gapExponent, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one]
        using mul_le_mul (Nat.cast_le.mpr hdeg) hheight (height_nonneg x) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Distinct moduli of bounded-height numbers have a uniform, computable
multiplicative gap at every complex embedding. -/
theorem modulus_gap : ∃ L : ℕ → ℕ, Computable L ∧ ∀ k : ℕ, 1 ≤ L k ∧
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
      ∀ (σ : K →+* ℂ) (a b : K), height a ≤ k → height b ≤ k → ‖σ a‖ < ‖σ b‖ →
        ‖σ a‖ ≤ ‖σ b‖ * Real.exp (-(1 / (L k : ℝ))) := by
  let L (k : ℕ) := 3 ^ gapExponent k * 2
  refine ⟨L, ?_, ?_⟩
  · have he : Primrec gapExponent := Primrec.nat_mul.comp (Primrec.nat_mul.comp .id .id)
      (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (.const 4) .id))
    exact (Primrec.nat_mul.comp (NonCancellation.primrec_pow.comp (.const 3) he) (.const 2)).to_comp
  intro k
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by unfold L; positivity), ?_⟩
  intro K _ _ hk σ a b ha hb hlt
  have hbpos := (norm_nonneg _).trans_lt hlt
  have hz : ‖σ (a / b)‖ < 1 := by
    rw [map_div₀, norm_div]
    exact (div_lt_one hbpos).mpr hlt
  have ht : height (a / b) ≤ 2 * k := (height_div_le a b).trans (by linarith)
  have hg := squared_gap hk σ (a / b) ht hz
  rw [mul_comm, ← div_le_iff₀ hbpos, ← norm_div, ← map_div₀]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show (L k : ℝ) = (3 : ℝ) ^ gapExponent k * 2 by simp [L], ← div_div]
  linarith only [hg, sq_nonneg (1 - ‖σ (a / b)‖)]

end Positive
