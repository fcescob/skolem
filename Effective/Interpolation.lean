module

public import Effective.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

public section
noncomputable section
namespace Effective
open Polynomial

private theorem samples_mul_poly {K : Type} [Field K] {s : ℕ} (k : ℕ) (b : Fin s → K)
    (Q : Fin s → degreeLT K (k + 1)) :
    (samples k b).mulVec (fun j => degreeLTEquiv K _ (Q j.1) j.2) = fun r =>
      ∑ i, (Q i : K[X]).eval ((finProdFinEquiv r : ℕ) : K) * b i ^ (finProdFinEquiv r : ℕ) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, samples, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_degreeLTEquiv (Q i).2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

theorem samples_mul {k : ℕ} {u : ℕ → ℤ} (e : RawExpansion k u) :
    (samples k e.b).mulVec (fun j => (e.Q j.1).coeff j.2.val) =
      fun r => (u (finProdFinEquiv r) : e.K) := by
  let Q : Fin e.s → degreeLT e.K (k + 1) := fun i => ⟨e.Q i, by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
    exact natDegree_le_iff_degree_le.mp (e.degrees i)⟩
  exact (samples_mul_poly k e.b Q).trans (funext fun r => (e.eqn _).symm)

private theorem zero_of_initial_samples {K : Type} [Field K] [CharZero K] {s k : ℕ}
    (b : Fin s → K) (hn : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (Q : Fin s → degreeLT K (k + 1))
    (hz : ∀ n : ℕ, n < s * (k + 1) → ∑ i, (Q i : K[X]).eval (n : K) * b i ^ n = 0) :
    ∀ i, (Q i : K[X]) = 0 := by
  classical
  let f : Fin s → K[X] := fun i => (X - C (b i)) ^ (k + 1)
  have hm : ∀ i ∈ Finset.univ, (f i).Monic := fun i _ => (monic_X_sub_C (b i)).pow _
  have hprod := monic_prod_of_monic _ _ hm
  let E := LinearRecurrence.ofMonic (∏ i, f i)
  have hord : E.order = s * (k + 1) := by
    rw [LinearRecurrence.ofMonic_order, natDegree_prod_of_monic _ _ hm]
    simp [f, natDegree_pow]
  let v := ∑ i, fun n : ℕ => (Q i : K[X]).eval (n : K) * b i ^ n
  have hv : v ∈ E.solSpace := by
    refine Submodule.sum_mem _ fun i _ => E.isSolution_eval_mul_pow ?_
    refine (mem_degreeLT.mp (Q i).2).trans_le (WithBot.coe_le_coe.mpr ?_)
    change k + 1 ≤ E.charPoly.rootMultiplicity (b i)
    rw [LinearRecurrence.charPoly_ofMonic hprod, le_rootMultiplicity_iff hprod.ne_zero]
    exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  have hv0 : v = 0 := by
    refine (E.eq_iff_eqOn_range_order _ _ hv E.solSpace.zero_mem).mpr ?_
    intro n hmem
    have hlt := Finset.mem_range.mp hmem
    rw [hord] at hlt
    simpa only [v, Finset.sum_apply, Pi.zero_apply] using hz n hlt
  let P := Function.extend b (fun i => (Q i : K[X])) 0
  have hsum (n : ℕ) : ∑ x ∈ Finset.univ.image b, (P x).eval (n : K) * x ^ n = 0 := by
    rw [Finset.sum_image hi.injOn]
    simpa only [P, hi.extend_apply, v, Finset.sum_apply, Pi.zero_apply] using congrFun hv0 n
  have hne : ∀ x ∈ Finset.univ.image b, x ≠ 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn i
  intro i
  simpa only [P, hi.extend_apply] using TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hne hsum
    (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))

theorem samples_invertible {K : Type} [Field K] [CharZero K] {s : ℕ} (k : ℕ) (b : Fin s → K)
    (hn : ∀ i, b i ≠ 0) (hi : Function.Injective b) : (samples k b).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let Q : Fin s → degreeLT K (k + 1) := fun i => (degreeLTEquiv K _).symm (fun j => v (i, j))
  have hc : (fun j : Fin s × Fin (k + 1) => degreeLTEquiv K _ (Q j.1) j.2) = v := by
    funext j
    exact congrFun ((degreeLTEquiv K _).apply_symm_apply (fun l => v (j.1, l))) j.2
  have hval := samples_mul_poly k b Q
  rw [hc, hzero] at hval
  have hQ : ∀ i, (Q i : K[X]) = 0 := by
    apply zero_of_initial_samples b hn hi Q
    intro n hlt
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun hval.symm (finProdFinEquiv.symm ⟨n, hlt⟩)
  apply hv
  rw [← hc]
  funext j
  change (Q j.1 : K[X]).coeff j.2.val = 0
  rw [hQ, coeff_zero]

end Effective
