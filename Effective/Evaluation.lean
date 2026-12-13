module

public import Effective.Spec
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

public section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith Polynomial

variable {K : Type} [Field K] [NumberField K] {k : ℕ}

private lemma height_natCast (m : ℕ) : height (m : K) = Real.log (max 1 (m : ℝ)) := by
  rw [← Int.cast_natCast m, height_intCast, Int.norm_natCast]

theorem eval_bound (p : Polynomial K) (hd : p.natDegree ≤ k)
    (hc : ∀ j, height (p.coeff j) ≤ k) (m : ℕ) :
    height (p.eval (m : K)) ≤ (k + 2 : ℝ) ^ 3 * (1 + Real.log (m + 1 : ℝ)) := by
  have hm : height (m : K) ≤ Real.log (m + 1 : ℝ) := by
    rw [height_natCast]
    exact Real.log_le_log (by positivity) (max_le (by simp) (by linarith))
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  refine (height_sum_le _ _).trans ?_
  refine (add_le_add le_rfl (Finset.sum_le_card_nsmul _ _
    ((k : ℝ) * (1 + Real.log (m + 1 : ℝ))) ?_)).trans ?_
  · intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine (height_mul_le _ _).trans ?_
    rw [height_pow, mul_add, mul_one]
    exact add_le_add (hc j) (mul_le_mul (Nat.cast_le.mpr hjk) hm
      (height_nonneg _) (Nat.cast_nonneg _))
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    refine (add_le_add (Real.log_le_self (by positivity)) le_rfl).trans ?_
    have hlog := (height_nonneg _).trans hm
    rw [← sub_nonneg]
    ring_nf at hlog ⊢
    positivity

private lemma coeff_height_bound (p : Polynomial K) (hd : p.natDegree ≤ k)
    (hc : ∀ j, height (p.coeff j) ≤ k) :
    projectiveHeight p.coeff ≤ (k + 2 : ℝ) * k := by
  -- Include the first guaranteed zero coefficient to cover the entire infinite tail.
  refine (projectiveHeight_le_affineHeight _).trans ?_
  refine (affineHeight_le_sum_of_cover (s := Finset.range (k + 2))
    (y := fun j (_ : Unit) ↦ p.coeff j) (fun _ _ ↦ Set.finite_range_const) ?_).trans ?_
  · intro i
    by_cases hi : i ≤ k
    · exact ⟨i, Finset.mem_range.mpr (by omega), (), rfl⟩
    · refine ⟨k + 1, Finset.mem_range.mpr (by omega), (), ?_⟩
      exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd)).trans
        (coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)).symm
  · refine (Finset.sum_le_card_nsmul _ _ (k : ℝ) (fun j _ ↦ hc j)).trans ?_
    simp [nsmul_eq_mul]

theorem eval_ne (p : Polynomial K) (hd : p.natDegree ≤ k)
    (hc : ∀ j, height (p.coeff j) ≤ k) (m : ℕ) (hp : p ≠ 0)
    (hm : 2 ^ ((k + 2) ^ 4) < m) : p.eval (m : K) ≠ 0 := by
  intro h
  have hroot := height_root_le hp (x := (m : K)) h
  rw [height_natCast] at hroot
  have hm' : (2 : ℝ) ^ ((k + 2) ^ 4) < m := by exact_mod_cast hm
  have hlog := Real.log_lt_log (by positivity) (hm'.trans_le (le_max_right 1 _))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hlo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  apply (not_le_of_gt hlog)
  refine hroot.trans ((add_le_add hhi (coeff_height_bound p hd hc)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
  rw [← sub_nonneg]
  ring_nf
  positivity

end Effective
