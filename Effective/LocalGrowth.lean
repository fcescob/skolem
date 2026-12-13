module

public import Effective.Spec
import Effective.Evaluation
import Effective.Subblock
import Effective.ZeroThreshold
import NonCancellation.Skolem

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.Vojta.Geometry Module

variable {K : Type} [Field K] [NumberField K]

/-- The arithmetic budget rules out a large loss against every term on *each*
nonempty subblock. Removing one small term at a time then controls every term. -/
private lemma local_compare {B : ℕ → ℕ} (hB : LocalBound B) {s d p : ℕ}
    (hs : s ≤ d) (hd : d ≤ p) (hdeg : finrank ℚ K ≤ p) (v : Place K)
    (hdisc : Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K + ArithmeticJacobian.step v ≤ d)
    (x : Fin s → K) (hx : ∀ i, x i ≠ 0) {H w t : ℝ} (hH : 1 ≤ H) (hw : 0 ≤ w) (ht : 1 ≤ t)
    (hupper : ∀ i, height (x i) ≤ (p : ℝ) * H)
    (hlower : ∀ i j, i ≠ j → H ≤ height (x i / x j))
    (hhit : ∀ i, RealWorld.mean (RealWorld.hit (x i)) ≤ w * t)
    (hlarge : (B p : ℝ) * (1 + d + d * w) * t < H) :
    ∀ i, v.abv (x i) ≤ Real.exp (2 * s * H) * v.abv (∑ j, x j) := by
  have block (S : Finset (Fin s)) (hS : S ⊆ Finset.univ) (hne : S.Nonempty) :
      ∃ j ∈ S, v.abv (x j) ≤ Real.exp H * v.abv (∑ i ∈ S, x i) := by
    let e := S.equivFin.symm
    let y (i : Fin S.card) := x (e i)
    have he : (∑ i, y i) = ∑ i ∈ S, x i := by
      rw [← Finset.sum_coe_sort S x]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have hc : S.card ≤ d := (Finset.card_le_card hS).trans (by simpa using hs)
    by_contra! h
    have loss : (∑ i, y i) = 0 ∨
        ∀ i, H ≤ Real.log (v.abv (y i)) - Real.log (v.abv (∑ j, y j)) := by
      by_cases hz : (∑ i, y i) = 0
      · exact .inl hz
      refine .inr fun i => ?_
      have hlt : Real.exp H * v.abv (∑ j, y j) < v.abv (y i) := by
        rw [he]
        exact h (e i) (e i).property
      have hlog := Real.log_lt_log (mul_pos (Real.exp_pos _) (v.abv.pos hz)) hlt
      rw [Real.log_mul (Real.exp_pos _).ne' (v.abv.pos hz).ne', Real.log_exp] at hlog
      exact le_sub_iff_add_le.mpr hlog.le
    have bound := hB p K S.card y H v (zero_le_one.trans hH) (hc.trans hd) hdeg
      (Finset.card_pos.mpr hne) (fun i => hx (e i)) loss (fun i => hupper (e i))
      (fun i j hij => hlower (e i) (e j) (fun h => hij (e.injective (Subtype.ext h))))
    apply hlarge.not_ge
    refine bound.trans ?_
    rw [mul_assoc (B p : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have mass : (∑ i, RealWorld.mean (RealWorld.hit (y i))) ≤ (d : ℝ) * (w * t) := by
      refine (Finset.sum_le_card_nsmul _ _ (w * t) (fun i _ => hhit (e i))).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (mul_nonneg hw (zero_le_one.trans ht))
    linarith only [mass, hdisc, le_mul_of_one_le_right (by positivity : 0 ≤ 1 + (d : ℝ)) ht]
  intro i
  simpa only [Finset.card_univ, Fintype.card_fin] using
    smallest_to_largest v.abv Finset.univ x H hH block i (Finset.mem_univ _)

/-- The cost of removing a nonzero polynomial value is at most the field
degree times its height, also at a finite place. -/
private lemma remove_value {k s m : ℕ} (hs : s ≤ k) (hdeg : finrank ℚ K ≤ k)
    (v : Place K) {q b z : K} {H : ℝ} (hH : 0 ≤ H)
    (hscale : (m : ℝ) / k = 10 * (k + 1 : ℝ) * H) (hq : q ≠ 0) (hh : height q ≤ H)
    (hx : v.abv (q * b ^ m) ≤ Real.exp (2 * s * H) * v.abv z) :
    v.abv b ^ m * Real.exp (-(m : ℝ) / k) ≤ v.abv z := by
  have hqv : Real.exp (-((k : ℝ) * H)) ≤ v.abv q := by
    rw [← Real.le_log_iff_exp_le (v.abv.pos hq)]
    exact (abs_le.mp ((RealWorld.abs_logAbs_le v q).trans
      (mul_le_mul (Nat.cast_le.mpr hdeg) hh (height_nonneg _) (Nat.cast_nonneg _)))).1
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (2 * (s : ℝ) * H))).mp
  refine le_trans ?_ hx
  rw [map_mul, map_pow, mul_left_comm, ← Real.exp_add, mul_comm (v.abv b ^ m)]
  refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans hqv)
    (pow_nonneg (v.abv.nonneg _) _)
  rw [neg_div, hscale]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs : (s : ℝ) ≤ k) hH,
    mul_nonneg (Nat.cast_nonneg k) hH, hH]

private def growthCutoff (B : ℕ → ℕ) (k : ℕ) : ℕ :=
  let d := 5 * k * (k + 1)
  2 ^ ((k + 2) ^ 4) + (4 * d * budget d (4 * (k + 2) ^ 3) (B (2 * d * (k + 1)))) ^ 2

private lemma growthCutoff_computable {B : ℕ → ℕ} (hB : Computable B) :
    Computable (growthCutoff B) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have pow := NonCancellation.primrec_pow.to_comp
  have h1 : Computable (fun k : ℕ => k + 1) := add.comp .id (.const 1)
  have h2 : Computable (fun k : ℕ => k + 2) := add.comp .id (.const 2)
  have hd := mul.comp (mul.comp (.const 5) .id) h1
  have twice := mul.comp (.const 2) hd
  have ha := mul.comp (.const 4) (pow.comp h2 (.const 3))
  have hb := hB.comp (mul.comp twice h1)
  have cost := add.comp ha (mul.comp hb (add.comp (add.comp (.const 1) hd)
    (mul.comp hd (add.comp ha twice))))
  exact add.comp (pow.comp (.const 2) (pow.comp h2 (.const 4)))
    (pow.comp (mul.comp (mul.comp (.const 4) hd) cost) (.const 2))

/-- Effective local non-cancellation, uniformly over bounded number fields,
places, polynomial coefficients and pairwise height-separated bases. -/
theorem effective_growth (B : ℕ → ℕ) (hB : Computable B) (hb : LocalBound B) :
    ∃ T : ℕ → ℕ, Computable T ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
        Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ k →
      ∀ (v : Place K), ArithmeticJacobian.step v ≤ k →
      ∀ (s : ℕ), 1 ≤ s → s ≤ k → ∀ (Q : Fin s → Polynomial K) (b : Fin s → K),
        (∀ i, b i ≠ 0) → (∀ i, Q i ≠ 0) → (∀ i, (Q i).natDegree ≤ k) →
        (∀ i j, height ((Q i).coeff j) ≤ k) → (∀ i, height (b i) ≤ k) →
        (∀ i j, i ≠ j → 1 ≤ (k : ℝ) * height (b i / b j)) →
      ∀ (m : ℕ), T k < m → ∀ i, v.abv (b i) ^ m * Real.exp (-(m : ℝ) / k) ≤
        v.abv (∑ j, (Q j).eval (m : K) * b j ^ m) := by
  refine ⟨growthCutoff B, growthCutoff_computable hB, ?_⟩
  intro k hk K _ _ hdeg hdisc v hv s _ hs Q b hroot hpoly hdegree hcoeff hheight hsep m hm
  -- H = m / (2d) covers the sum of the subblock losses and the local cost
  -- of removing a polynomial value. The local bound is applied at p = 2d(k+1).
  let d := 5 * k * (k + 1)
  let p := 2 * d * (k + 1)
  let a := 4 * (k + 2) ^ 3
  let t := Real.sqrt (m + 1 : ℝ)
  let H := (m : ℝ) / (2 * d)
  let q (i : Fin s) := (Q i).eval (m : K)
  let x (i : Fin s) := q i * b i ^ m
  have h2kd : 2 * k ≤ d := (by omega : 2 * k ≤ 5 * k).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hkd : k ≤ d := by omega
  have hd : 0 < d := hk.trans hkd
  have hdp : d ≤ p := (by omega : d ≤ 2 * d).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hzero : 2 ^ ((k + 2) ^ 4) < m := lt_of_le_of_lt (Nat.le_add_right _ _) hm
  have hscale : (4 * d * budget d a (B p)) ^ 2 < m := lt_of_le_of_lt (Nat.le_add_left _ _) hm
  obtain ⟨hsmall, hlarge⟩ := scale_bound hd hscale
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by simp)
  have hH : 1 ≤ H := by
    have ha : 1 ≤ (a : ℝ) := by exact_mod_cast (show 0 < a by unfold a; positivity)
    exact ha.trans ((le_mul_of_one_le_right (by positivity) ht).trans hsmall.le)
  have hH0 := zero_le_one.trans hH
  have hHmul : 2 * (d : ℝ) * H = m := mul_div_cancel₀ _ (by positivity)
  have hq (i) : q i ≠ 0 := eval_ne _ (hdegree i) (hcoeff i) m (hpoly i) hzero
  have hx (i) : x i ≠ 0 := mul_ne_zero (hq i) (pow_ne_zero _ (hroot i))
  have hqsize (i) : 2 * height (q i) ≤ (a : ℝ) * t := by
    have h := mul_le_mul_of_nonneg_left (log_estimate m)
      (by positivity : 0 ≤ (k + 2 : ℝ) ^ 3)
    dsimp only [q, a, t]
    push_cast
    linarith only [h, eval_bound _ (hdegree i) (hcoeff i) m]
  have hqsmall (i) : 2 * height (q i) ≤ H := (hqsize i).trans hsmall.le
  have hqle (i) : height (q i) ≤ H := by linarith only [hqsmall i, hH0]
  have hupper (i) : height (x i) ≤ (p : ℝ) * H := by
    have hle : H ≤ m := div_le_self (by positivity) (by
      have : 1 ≤ (d : ℝ) := by exact_mod_cast hd
      linarith)
    calc
      height (x i) ≤ height (q i) + height (b i ^ m) := height_mul_le ..
      _ ≤ (m : ℝ) + m * k := by
        rw [height_pow]
        exact add_le_add ((hqle i).trans hle)
          (mul_le_mul_of_nonneg_left (hheight i) (by positivity))
      _ = (p : ℝ) * H := by
        simp only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        rw [mul_right_comm _ _ H, hHmul, mul_add, mul_one, add_comm]
  have hlower (i j) (hij : i ≠ j) : H ≤ height (x i / x j) := by
    have hgap : 2 * H ≤ (m : ℝ) * height (b i / b j) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (d : ℝ) by positivity)).mp
      rw [← mul_assoc, mul_comm (d : ℝ) 2, hHmul, mul_left_comm (d : ℝ)]
      exact le_mul_of_one_le_right (by positivity) ((hsep i j hij).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkd) (height_nonneg _)))
    have he : x i / x j / (q i / q j) = (b i / b j) ^ m := by
      dsimp only [x]
      rw [mul_div_mul_comm, mul_div_cancel_left₀ _ (div_ne_zero (hq i) (hq j)), div_pow]
    have hdiv := height_div_le (x i / x j) (q i / q j)
    rw [he, height_pow] at hdiv
    linarith only [hgap, hdiv, height_div_le (q i) (q j), hqsmall i, hqsmall j]
  have hhit (i) : RealWorld.mean (RealWorld.hit (x i)) ≤ ((a : ℝ) + 2 * d) * t := by
    refine (hit_mul_pow (hq i) (hroot i) m).trans ?_
    rw [add_mul]
    exact add_le_add (hqsize i) ((mul_le_mul_of_nonneg_left
      ((hheight i).trans (Nat.cast_le.mpr hkd)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) ht))
  have hcost : Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K + ArithmeticJacobian.step v ≤ d := by
    refine (add_le_add hdisc hv).trans ?_
    rw [← two_mul]
    exact_mod_cast h2kd
  have hcomp := local_compare hb (hs.trans hkd) hdp (hdeg.trans (hkd.trans hdp)) v hcost
    x hx hH (by positivity) ht hupper hlower hhit hlarge
  have hr : (m : ℝ) / k = 10 * (k + 1 : ℝ) * H := by
    rw [div_eq_iff (by positivity : (k : ℝ) ≠ 0), ← hHmul]
    simp only [d, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  exact fun i => remove_value hs hdeg v hH0 hr (hq i) (hqle i) (hcomp i)

end Effective
