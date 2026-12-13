module

public import Effective.Spec
import Effective.Evaluation
import NonCancellation.Skolem

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta.Transfer

/-- The support of the logarithm of a power costs no more than that of its base. -/
lemma hit_mul_pow {K : Type} [Field K] [NumberField K] {q b : K}
    (hq : q ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    RealWorld.mean (RealWorld.hit (q * b ^ m)) ≤ 2 * height q + 2 * height b := by
  rw [← RealWorld.mean_abs_logAbs, ← RealWorld.mean_abs_logAbs, ← RealWorld.mean_add]
  apply RealWorld.mean_mono
  intro v
  change (if Real.log (v.abv (q * b ^ m)) = 0 then 0 else
      OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v) ≤
    |Real.log (v.abv q)| + |Real.log (v.abv b)|
  split
  · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  next h =>
    by_cases hqv : Real.log (v.abv q) = 0
    · have hbv : Real.log (v.abv b) ≠ 0 := by
        intro hzero
        apply h
        rw [map_mul, Real.log_mul (v.abv.pos hq).ne' (v.abv.pos (pow_ne_zero m hb)).ne',
          map_pow, Real.log_pow, hqv, hzero, mul_zero, add_zero]
      exact (RealWorld.step_le v b hbv).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (RealWorld.step_le v q hqv).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma log_estimate (m : ℕ) :
    1 + Real.log (m + 1 : ℝ) ≤ 2 * Real.sqrt (m + 1 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < (m + 1 : ℝ) by positivity))
  rw [Real.log_sqrt (by positivity)] at h
  linarith

-- The first summand pays for the loss in pairwise height separation; the second
-- pays for the discriminant and the total hit mass in the unit equation bound.
@[expose] def budget (k a b : ℕ) : ℕ := a + b * (1 + k + k * (a + 2 * k))

lemma scale_bound {k m a b : ℕ} (hk : 0 < k)
    (hm : (4 * k * budget k a b) ^ 2 < m) :
    (a : ℝ) * Real.sqrt (m + 1 : ℝ) < (m : ℝ) / (2 * k) ∧
    (b : ℝ) * (1 + k + k * (a + 2 * k)) * Real.sqrt (m + 1 : ℝ) < (m : ℝ) / (2 * k) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm
  have hs : 4 * (k : ℝ) * budget k a b < Real.sqrt (m + 1 : ℝ) := by
    apply Real.lt_sqrt_of_sq_lt
    exact lt_trans (by exact_mod_cast hm : (4 * (k : ℝ) * budget k a b) ^ 2 < m)
      (lt_add_one _)
  have h : (budget k a b : ℝ) * Real.sqrt (m + 1 : ℝ) < (m : ℝ) / (2 * k) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    have ht := mul_lt_mul_of_pos_right hs (Real.sqrt_pos.mpr (by positivity : 0 < (m + 1 : ℝ)))
    rw [← sq, Real.sq_sqrt (by positivity)] at ht
    linarith only [hm1, ht]
  simp only [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
  rw [add_mul] at h
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h,
    lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h⟩

private lemma sum_ne_zero {B : ℕ → ℕ} (hb : UnitBound B) {k : ℕ} {u : ℕ → ℤ}
    (e : Expansion k u) (hs : 0 < e.s) {m a : ℕ}
    (hm : (4 * k * budget k a (B (2 * k * (k + 1)))) ^ 2 < m)
    (q : Fin e.s → e.K) (hq : ∀ i, q i ≠ 0)
    (hheight : ∀ i, 2 * height (q i) ≤ (a : ℝ) * Real.sqrt (m + 1 : ℝ)) :
    ∑ i, q i * e.b i ^ m ≠ 0 := by
  intro hzero
  let p := 2 * k * (k + 1)
  let t := Real.sqrt (m + 1 : ℝ)
  let H := (m : ℝ) / (2 * k)
  let x (i : Fin e.s) := q i * e.b i ^ m
  have hk := hs.trans_le e.length
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by simp)
  have hp : k ≤ p := by
    exact le_trans (by omega : k ≤ 2 * k) (Nat.le_mul_of_pos_right _ (by omega))
  have hH : 2 * (k : ℝ) * H = m := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hsmall, hlarge⟩ := scale_bound hk hm
  have hx (i) : x i ≠ 0 := mul_ne_zero (hq i) (pow_ne_zero m (e.roots i))
  have hupper (i) : height (x i) ≤ (p : ℝ) * H := by
    have hle : H ≤ m := div_le_self (by positivity) (by linarith only [hk'])
    calc
      height (x i) ≤ height (q i) + height (e.b i ^ m) := height_mul_le ..
      _ ≤ (m : ℝ) + m * k := by
        rw [height_pow]
        exact add_le_add (by linarith only [hheight i, hsmall, hle, height_nonneg (q i)])
          (mul_le_mul_of_nonneg_left (e.rootHeight i) (by positivity))
      _ = (p : ℝ) * H := by
        simp only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        rw [mul_right_comm _ _ H, hH, mul_add, mul_one, add_comm]
  have hlower (i j) (hij : i ≠ j) : H ≤ height (x i / x j) := by
    have hsep : 2 * H ≤ (m : ℝ) * height (e.b i / e.b j) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (k : ℝ) by positivity)).mp
      rw [← mul_assoc, mul_comm (k : ℝ) 2, hH, mul_left_comm (k : ℝ)]
      exact le_mul_of_one_le_right (by positivity) (e.sep i j hij)
    have heq : x i / x j / (q i / q j) = (e.b i / e.b j) ^ m := by
      dsimp [x]
      rw [mul_div_mul_comm, mul_div_cancel_left₀ _ (div_ne_zero (hq i) (hq j)), div_pow]
    have hdiv := height_div_le (x i / x j) (q i / q j)
    rw [heq, height_pow] at hdiv
    linarith only [hsep, hdiv, height_div_le (q i) (q j), hheight i, hheight j, hsmall]
  have hunit := hb p e.K e.s x H (by positivity) (e.length.trans hp) (e.degree.trans hp)
    hs hx hzero hupper hlower
  have hhit (i) : RealWorld.mean (RealWorld.hit (x i)) ≤ ((a : ℝ) + 2 * k) * t := by
    refine (hit_mul_pow (hq i) (e.roots i) m).trans ?_
    rw [add_mul]
    exact add_le_add (hheight i) ((mul_le_mul_of_nonneg_left (e.rootHeight i)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_mul_of_one_le_right (by positivity) ht))
  apply hlarge.not_ge
  refine hunit.trans ?_
  rw [mul_assoc (B p : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ 1 + (k : ℝ) + ∑ _ : Fin e.s, ((a : ℝ) + 2 * k) * t :=
      add_le_add (add_le_add le_rfl e.disc) (Finset.sum_le_sum fun i _ => hhit i)
    _ = 1 + (k : ℝ) + e.s * (((a : ℝ) + 2 * k) * t) := by simp
    _ ≤ (1 + (k : ℝ)) * t + k * (((a : ℝ) + 2 * k) * t) :=
      add_le_add (le_mul_of_one_le_right (by positivity) ht)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast e.length) (by positivity))
    _ = (1 + (k : ℝ) + k * (a + 2 * k)) * t := by ring

private def cutoff (B : ℕ → ℕ) (k : ℕ) : ℕ :=
  2 ^ ((k + 2) ^ 4) + (4 * k * budget k (4 * (k + 2) ^ 3) (B (2 * k * (k + 1)))) ^ 2

private lemma cutoff_computable {B : ℕ → ℕ} (hB : Computable B) : Computable (cutoff B) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have pow := NonCancellation.primrec_pow.to_comp
  have h2 : Computable (fun k : ℕ => k + 2) := add.comp .id (.const 2)
  have htwice : Computable (fun k : ℕ => 2 * k) := mul.comp (.const 2) .id
  have ha := mul.comp (.const 4) (pow.comp h2 (.const 3))
  have hb := hB.comp (mul.comp htwice (add.comp .id (.const 1)))
  have hd := add.comp ha (mul.comp hb (add.comp (add.comp (.const 1) .id)
    (mul.comp .id (add.comp ha htwice))))
  exact add.comp (pow.comp (.const 2) (pow.comp h2 (.const 4)))
    (pow.comp (mul.comp (mul.comp (.const 4) .id) hd) (.const 2))

/-- On every nonempty progression, all zeros occur below a computable threshold
depending only on the arithmetic bounds for the expansion. -/
theorem uniform_threshold (B : ℕ → ℕ) (hB : Computable B) (hb : UnitBound B) :
    ∃ T : ℕ → ℕ, Computable T ∧ ∀ {k : ℕ} {u : ℕ → ℤ} (e : Expansion k u),
      0 < e.s → ∀ m : ℕ, T k < m → u m ≠ 0 := by
  refine ⟨cutoff B, cutoff_computable hB, ?_⟩
  intro k u e hs m hm hu
  unfold cutoff at hm
  have hpoly := lt_of_le_of_lt (Nat.le_add_right _ _) hm
  have hscale := lt_of_le_of_lt (Nat.le_add_left _ _) hm
  refine sum_ne_zero hb e hs hscale (fun i => (e.Q i).eval (m : e.K))
    (fun i => eval_ne _ (e.degrees i) (e.coeffs i) m (e.polys i) hpoly) ?_ ?_
  · intro i
    calc
      _ ≤ 2 * ((k + 2 : ℝ) ^ 3 * (1 + Real.log (m + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (eval_bound _ (e.degrees i) (e.coeffs i) m) (by norm_num)
      _ ≤ 2 * ((k + 2 : ℝ) ^ 3 * (2 * Real.sqrt (m + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_estimate m) (by positivity))
          (by norm_num)
      _ = _ := by push_cast; ring
  · rw [← e.eqn, hu, Int.cast_zero]

end Effective
