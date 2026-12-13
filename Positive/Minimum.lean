module

public import Positive.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

public section
noncomputable section
namespace Positive
open scoped ComplexConjugate

variable {s d : ℕ}

private def fiber (A B : Fin d → Fin s → ℕ) : Set (Fin s → ℂ) :=
  {z | ∀ i, ‖z i‖ = 1} ∩ {z | ∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i}

private theorem compact_fiber (A B : Fin d → Fin s → ℕ) : IsCompact (fiber A B) := by
  apply IsCompact.inter_right
  · simpa only [Metric.mem_sphere, dist_zero_right] using
      (isCompact_pi_infinite (X := fun _ : Fin s => ℂ) (s := fun _ => Metric.sphere 0 1)
        (fun _ => isCompact_sphere _ _))
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

private def rotate (z : Fin s → ℂ) (x : Fin s → ℝ) (t : ℂ) (i : Fin s) : ℂ :=
  z i * Complex.exp (x i * t * Complex.I)

private theorem prod_rotate (z : Fin s → ℂ) (x : Fin s → ℝ) (t : ℂ) (r : Fin s → ℕ) :
    ∏ i, rotate z x t i ^ r i =
      (∏ i, z i ^ r i) * Complex.exp ((↑(∑ i, x i * r i) : ℂ) * t * Complex.I) := by
  simp only [rotate, mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem rotate_mem {A B : Fin d → Fin s → ℕ} {z : Fin s → ℂ} (hz : z ∈ fiber A B)
    (x : Fin s → ℝ) (hx : ∀ j, ∑ i, x i * ((A j i : ℝ) - B j i) = 0) (t : ℝ) :
    rotate z x t ∈ fiber A B := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [rotate, norm_mul, hz.1 i, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have h := hx j
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
    rw [prod_rotate, prod_rotate, h, hz.2 j]

-- Restrict the objective to a one-parameter subgroup through the minimizer.
private theorem tangent_zero {A B : Fin d → Fin s → ℕ} (a : Fin s → ℂ) {z : Fin s → ℂ}
    (hz : z ∈ fiber A B) (hmin : IsMinOn (fun w => (∑ i, a i * w i).re) (fiber A B) z)
    (x : Fin s → ℝ) (hx : ∀ j, ∑ i, x i * ((A j i : ℝ) - B j i) = 0) :
    ∑ i, x i * (a i * z i).im = 0 := by
  have h : IsLocalMin (fun t : ℝ => (∑ i, a i * rotate z x t i).re) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : rotate z x (↑(0 : ℝ)) = z := by funext i; simp [rotate]
    simp only [h0]
    exact isMinOn_iff.mp hmin _ (rotate_mem hz x hx t)
  have hd : HasDerivAt (fun t : ℂ => ∑ i, a i * rotate z x t i)
      (∑ i, (a i * z i) * (x i : ℂ) * Complex.I) (↑(0 : ℝ)) := by
    refine HasDerivAt.fun_sum (A := fun i t => a i * rotate z x t i) ?_
    intro i _
    have hi := ((hasDerivAt_id' (0 : ℂ)).const_mul (x i : ℂ)).mul_const Complex.I
    simpa [rotate, mul_assoc] using (hi.cexp.const_mul (z i)).const_mul (a i)
  have heq := h.hasDerivAt_eq_zero hd.real_of_complex
  simpa only [Complex.re_sum, Complex.mul_I_re, Complex.im_mul_ofReal,
    Finset.sum_neg_distrib, neg_eq_zero, mul_comm (G := ℝ)] using heq

-- A functional vanishing on all simultaneous tangents is a linear combination of the rows.
private theorem row_combination (u : Fin s → ℝ) (v : Fin d → Fin s → ℝ)
    (h : ∀ x : Fin s → ℝ, (∀ j, ∑ i, x i * v j i = 0) → ∑ i, x i * u i = 0) :
    ∃ c : Fin d → ℝ, ∀ i, ∑ j, c j * v j i = u i := by
  let L := fun j => Fintype.linearCombination ℝ (v j)
  let K := Fintype.linearCombination ℝ u
  have hker : ⨅ j, LinearMap.ker (L j) ≤ LinearMap.ker K := by
    intro x hx
    exact h x fun j => (Submodule.mem_iInf _).mp hx j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨c, fun i => ?_⟩
  simpa only [L, K, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Fintype.linearCombination_apply_single, smul_eq_mul, one_mul] using
    LinearMap.congr_fun hc (Pi.single i (1 : ℝ))

theorem negative_critical {s d : ℕ} (a : Fin s → ℂ) (A B : Fin d → Fin s → ℕ)
    (y : Fin s → ℂ) (hy : ∀ i, ‖y i‖ = 1)
    (hrel : ∀ j, ∏ i, y i ^ A j i = ∏ i, y i ^ B j i)
    (hneg : (∑ i, a i * y i).re < 0) :
    ∃ (z : Fin s → ℂ) (μ : Fin d → ℂ), (∀ i, z i * conj (z i) = 1) ∧
      (∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i) ∧ (∑ i, a i * z i).re < 0 ∧
      ∀ i, a i * z i - conj (a i * z i) = ∑ j, μ j * ((A j i : ℂ) - B j i) := by
  have hy' : y ∈ fiber A B := ⟨hy, hrel⟩
  have hcont : Continuous (fun w : Fin s → ℂ => (∑ i, a i * w i).re) := by fun_prop
  obtain ⟨z, hz, hmin⟩ := (compact_fiber A B).exists_isMinOn ⟨y, hy'⟩ hcont.continuousOn
  obtain ⟨c, hc⟩ := row_combination (fun i => (a i * z i).im)
    (fun j i => (A j i : ℝ) - B j i) (tangent_zero a hz hmin)
  refine ⟨z, fun j => (2 * c j : ℝ) * Complex.I, ?_, hz.2,
    lt_of_le_of_lt (isMinOn_iff.mp hmin y hy') hneg, fun i => ?_⟩
  · intro i
    simp [Complex.mul_conj', hz.1 i]
  · rw [Complex.sub_conj, ← hc i, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring

end Positive
