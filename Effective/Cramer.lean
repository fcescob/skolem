module

public import Effective.Spectrum
import Effective.Interpolation
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

public section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith NonCancellation Polynomial

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

private lemma height_sign_smul (s : ℤˣ) (a : K) : height (s • a) = height a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.smul_def]

private lemma height_det_le {n : ℕ} {H : ℝ} (hn : Fintype.card ι ≤ n) (hH : 0 ≤ H)
    (M : Matrix ι ι K) (hM : ∀ i j, height (M i j) ≤ H) :
    height M.det ≤ (n.factorial : ℝ) + n.factorial * (n * H) := by
  rw [Matrix.det_apply]
  refine (height_sum_le _ _).trans ?_
  refine (add_le_add le_rfl (Finset.sum_le_card_nsmul _ _ ((n : ℝ) * H) ?_)).trans ?_
  · intro σ _
    rw [height_sign_smul]
    refine (height_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H (fun i _ => hM (σ i) i)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hH
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_perm]
    have hf : ((Fintype.card ι).factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hn)
    exact add_le_add ((Real.log_le_self (by positivity)).trans hf)
      (mul_le_mul_of_nonneg_right hf (by positivity))

private lemma height_solution_le {n : ℕ} {H : ℝ} (hn : Fintype.card ι ≤ n) (hH : 0 ≤ H)
    {M : Matrix ι ι K} {x y : ι → K} (hd : M.det ≠ 0) (hx : M.mulVec x = y)
    (hM : ∀ i j, height (M i j) ≤ H) (hy : ∀ i, height (y i) ≤ H) (j : ι) :
    height (x j) ≤ 2 * ((n.factorial : ℝ) + n.factorial * (n * H)) := by
  have hc : M.cramer y = M.det • x := by
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hj : x j = (M.updateCol j y).det / M.det := by
    apply (eq_div_iff hd).mpr
    rw [← Matrix.cramer_apply, hc, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hj, two_mul]
  refine (height_div_le _ _).trans (add_le_add (height_det_le hn hH _ ?_)
    (height_det_le hn hH M hM))
  intro i l
  rw [Matrix.updateCol_apply]
  split
  · exact hy i
  · exact hM i l

private lemma sample_height {k : ℕ} {u : ℕ → ℤ} (e : RawExpansion k u)
    (r j : Fin e.s × Fin (k + 1)) :
    height (samples k e.b r j) ≤ (k + 1 : ℝ) ^ 4 := by
  let m := (finProdFinEquiv r : ℕ)
  have hm : (m : ℝ) ≤ (k : ℝ) * (k + 1) := by
    exact_mod_cast (finProdFinEquiv r).isLt.le.trans (Nat.mul_le_mul_right _ e.length)
  have hcast : height (m : e.K) ≤ (k : ℝ) * (k + 1) + 1 := by
    rw [← Int.cast_natCast m, height_intCast, Int.norm_natCast]
    exact (Real.log_le_self (by positivity)).trans (max_le
      (le_add_of_nonneg_left (by positivity)) (hm.trans (le_add_of_nonneg_right zero_le_one)))
  change height ((m : e.K) ^ j.2.val * e.b j.1 ^ m) ≤ _
  refine (height_mul_le _ _).trans ?_
  rw [height_pow, height_pow]
  have hj : (j.2.val : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ j.2.isLt)
  refine (add_le_add (mul_le_mul hj hcast (height_nonneg _) (by positivity))
    (mul_le_mul hm (e.rootHeight j.1) (height_nonneg _) (by positivity))).trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

private def coefficientLimit (k : ℕ) : ℕ :=
  let n := k * (k + 1)
  2 * (n.factorial + n.factorial * (n * (k + 1) ^ 4))

open Primrec in
private lemma coefficientLimit_primrec : Primrec coefficientLimit := by
  have hs : Primrec (fun k : ℕ => k + 1) := nat_add.comp .id (const 1)
  have hn : Primrec (fun k : ℕ => k * (k + 1)) := nat_mul.comp .id hs
  have hf := primrec_factorial.comp hn
  exact nat_mul.comp (const 2) (nat_add.comp hf (nat_mul.comp hf
    (nat_mul.comp hn (primrec_pow.comp hs (const 4)))))

theorem coefficient_bound : ∃ A : ℕ → ℕ, Computable A ∧ ∀ {k : ℕ} {u : ℕ → ℤ}
    (e : RawExpansion k u) i j, height ((e.Q i).coeff j) ≤ (A k : ℝ) := by
  refine ⟨coefficientLimit, coefficientLimit_primrec.to_comp, ?_⟩
  intro k u e i j
  by_cases hj : j ≤ k
  · have hinj : Function.Injective e.b := by
      intro a b hab
      by_contra hne
      apply e.free a b hne 1 Nat.one_pos
      rw [hab, div_self (e.roots b), one_pow]
    have hn : Fintype.card (Fin e.s × Fin (k + 1)) ≤ k * (k + 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ e.length
    have h := height_solution_le hn (H := (k + 1 : ℝ) ^ 4) (by positivity)
      (samples_invertible k e.b e.roots hinj) (samples_mul e) (sample_height e)
      (fun r => e.initial _ (finProdFinEquiv r).isLt) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
    simpa [coefficientLimit] using h
  · rw [coeff_eq_zero_of_natDegree_lt ((e.degrees i).trans_lt (not_le.mp hj)), height_zero]
    positivity

end Effective
