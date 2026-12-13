module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.ManySortedModel
open Polynomial

variable {C : Type 1} {M : ManySortedModel C} {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

private theorem height_power (x : M.ty F) (n : ℕ) :
    M.height (x ^ n) = n * M.height x := by
  have he : |M.logAbs (x ^ n)| = n • |M.logAbs x| := by
    ext v
    rw [Cost.abs_apply, Cost.nsmul_apply, Cost.abs_apply, M.logAbs_apply, M.logAbs_apply,
      map_pow, M.log_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have h := congrArg M.mean he
  rw [M.mean_abs_logAbs, M.mean_nsmul, M.mean_abs_logAbs] at h
  linarith only [h]

private theorem polynomial_height (x : M.ty F) (p : ℚ[X]) :
    ∃ c : M.R, Limited c ∧ M.height (aeval x p) ≤ p.natDegree * M.height x + c := by
  have hc (q : ℚ) : Limited (M.height (algebraMap ℚ (M.ty F) q)) := by
    exact SubfieldClass.ratCast_mem (M.limitedField F) q
  generalize he : p.natDegree = d
  induction d generalizing p with
  | zero =>
    refine ⟨_,hc (p.coeff 0),?_⟩
    conv_lhs => rw [eq_C_of_natDegree_eq_zero he, aeval_C]
    simp
  | succ d ih =>
    obtain ⟨c, hlim, h⟩ := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one, he]; rfl)
    refine ⟨_,(Limited.one.add hlim).add (hc (p.coeff 0)),?_⟩
    conv_lhs => rw [← p.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C]
    refine (M.height_add_le _ _).trans ?_
    rw [Nat.cast_succ]
    linarith only [h, M.height_mul_le (aeval x p.divX) x, M.log_le_sub_one_of_pos zero_lt_two]

/-- The height of an algebraic constant in an internal number field is limited.
Reduce the degree-d power modulo the minimal polynomial; its Horner evaluation
costs at most d-1 copies of the height, plus a limited constant. -/
theorem algebraic_limited {x : M.ty F} (hx : IsAlgebraic ℚ x) : Limited (M.height x) := by
  let p := minpoly ℚ x
  let q := (X ^ p.natDegree : ℚ[X]) %ₘ p
  have hd : q.natDegree < p.natDegree := natDegree_modByMonic_lt _
    (minpoly.monic hx.isIntegral) (minpoly.ne_one ℚ x)
  have he : aeval x q = x ^ p.natDegree := by
    unfold q p
    rw [minpoly.aeval_modByMonic_minpoly, map_pow, aeval_X]
  obtain ⟨c,hc,h⟩ := polynomial_height x q
  rw [he, height_power] at h
  have hd' : (q.natDegree : M.R) + 1 ≤ p.natDegree := by
    exact_mod_cast (show q.natDegree + 1 ≤ p.natDegree from hd)
  exact hc.of_le (M.height_nonneg _) (by
    linarith only [h, mul_le_mul_of_nonneg_right hd' (M.height_nonneg x)])

end Effective
