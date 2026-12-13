module

public import Effective.Spec
import NonCancellation.Skolem
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith Module

private def gridCoord (R : ℕ) (u : ℝ) (hu : |u| ≤ R) : Fin (2 * R + 1) :=
  ⟨⌊u + R⌋₊, by
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    apply (Nat.floor_lt (by linarith : 0 ≤ u + R)).mpr
    push_cast
    linarith⟩

private lemma close_of_gridCoord_eq {R : ℕ} {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R)
    (h : gridCoord R u hu = gridCoord R v hv) : |u - v| < 1 := by
  have he : ⌊u + R⌋₊ = ⌊v + R⌋₊ := congrArg Fin.val h
  have lu := Nat.floor_le (by linarith [(abs_le.mp hu).1] : 0 ≤ u + R)
  have lv := Nat.floor_le (by linarith [(abs_le.mp hv).1] : 0 ≤ v + R)
  have ru := Nat.lt_floor_add_one (u + R)
  have rv := Nat.lt_floor_add_one (v + R)
  rw [he] at lu ru
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma complex_packing {R n : ℕ} (z : Fin n → ℂ) (hb : ∀ i, ‖z i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → 2 ≤ ‖z i - z j‖) : n ≤ (2 * R + 1) ^ 2 := by
  have hre (i) := (Complex.abs_re_le_norm _).trans (hb i)
  have him (i) := (Complex.abs_im_le_norm _).trans (hb i)
  let cell (i : Fin n) :=
    (gridCoord R (z i).re (hre i), gridCoord R (z i).im (him i))
  have hinj : Function.Injective cell := by
    intro i j h
    by_contra hne
    have hr := close_of_gridCoord_eq (hre i) (hre j) (congrArg Prod.fst h)
    have hi := close_of_gridCoord_eq (him i) (him j) (congrArg Prod.snd h)
    have hnorm := Complex.norm_le_abs_re_add_abs_im (z i - z j)
    rw [Complex.sub_re, Complex.sub_im] at hnorm
    linarith [hs i j hne]
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using Fintype.card_le_of_injective cell hinj

private def heightScale (k : ℕ) : ℕ := 3 ^ (k * 3)

private lemma norm_le_heightScale {k : ℕ} {K : Type} [Field K] [NumberField K]
    (hk : finrank ℚ K ≤ k) (σ : K →+* ℂ) (a : K) (ha : height a ≤ 3) :
    ‖σ a‖ ≤ (heightScale k : ℝ) := by
  have hd : (minpoly ℚ a).natDegree ≤ k := by
    rw [← jointDegree_const (ι := Unit)]
    exact (jointDegree_le _).trans hk
  calc
    ‖σ a‖ ≤ _ := norm_map_le σ a
    _ ≤ Real.exp (↑(k * 3 : ℕ) * 1) := by
      apply Real.exp_le_exp.mpr
      push_cast
      rw [mul_one]
      exact mul_le_mul (Nat.cast_le.mpr hd) ha (height_nonneg a) (by positivity)
    _ ≤ (heightScale k : ℝ) := by
      rw [Real.exp_nat_mul, heightScale, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Powers of height at most one fit in a bounded complex disk. The height of the
inverse of a difference separates distinct powers in a single complex embedding. -/
theorem height_separation : ∃ L : ℕ → ℕ, Computable L ∧
    ∀ (k : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
      ∀ x : K, x ≠ 0 → (∀ m : ℕ, 0 < m → x ^ m ≠ 1) → 1 ≤ (L k : ℝ) * height x := by
  let R (k : ℕ) := 2 * heightScale k * heightScale k
  let L (k : ℕ) := (2 * R k + 1) ^ 2
  refine ⟨L, ?_, ?_⟩
  · have hs : Primrec heightScale := NonCancellation.primrec_pow.comp (.const 3)
      (Primrec.nat_mul.comp .id (.const 3))
    have hr : Primrec R := Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hs) hs
    exact (NonCancellation.primrec_pow.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hr) (.const 1)) (.const 2)).to_comp
  intro k K _ _ hk x hx hfree
  by_contra! hsmall
  have hpow (i j : ℕ) (hij : i < j) : x ^ i ≠ x ^ j := by
    intro h
    apply hfree (j - i) (Nat.sub_pos_of_lt hij)
    rw [pow_sub₀ x hx hij.le, h, mul_inv_cancel₀ (pow_ne_zero _ hx)]
  let σ : K →+* ℂ := Classical.ofNonempty
  let z (i : Fin (L k + 1)) := (2 * (heightScale k : ℝ)) • σ (x ^ i.val)
  have hh (i : Fin (L k + 1)) : height (x ^ i.val) ≤ 1 := by
    rw [height_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
      (height_nonneg x)).trans hsmall.le
  have hb (i) : ‖z i‖ ≤ (R k : ℝ) := by
    dsimp only [z, R]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_le_heightScale hk σ _ ((hh i).trans (by norm_num)))
      (by positivity)
  have hs (i j) (hij : i ≠ j) : 2 ≤ ‖z i - z j‖ := by
    have hne : x ^ i.val ≠ x ^ j.val := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hpow _ _ h
      · exact (hpow _ _ h).symm
    have hd : height (x ^ i.val - x ^ j.val)⁻¹ ≤ 3 := by
      rw [height_inv]
      refine (height_sub_le _ _).trans ?_
      linarith [hh i, hh j, Real.log_two_lt_d9]
    have hi := norm_le_heightScale hk σ _ hd
    rw [map_inv₀, map_sub, norm_inv] at hi
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.injective.ne hne))
    dsimp only [z]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) ((inv_le_iff_one_le_mul₀ hp).mp hi)
  exact Nat.not_succ_le_self (L k) (complex_packing z hb hs)

end Effective
