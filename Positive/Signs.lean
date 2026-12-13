module

public import Positive.Defs
import Positive.ModGap
import Positive.PolyCode
import Positive.Return
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Algebra.BigOperators.Field

public section
noncomputable section
namespace Positive
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Module Polynomial
open scoped ComplexConjugate

/-- Apply local non-cancellation to constant polynomials at the chosen embedding,
spending only half the exponential decay available from the modulus gap. -/
private lemma leading_bound :
    ∃ T : ℕ → ℕ, Computable T ∧ ∀ (k L : ℕ), 1 ≤ L →
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ k →
      Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ k →
      ∀ (σ : K →+* ℂ) (s : ℕ), 1 ≤ s → s ≤ k → ∀ (a b : Fin s → K),
      (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → (∀ i, height (a i) ≤ k) →
      (∀ i, height (b i) ≤ k) →
      (∀ i j, i ≠ j → ∀ r : ℕ, 0 < r → (b i / b j) ^ r ≠ 1) →
      ∀ m : ℕ, T (k + 2 * L) < m → ∀ i,
      ‖σ (b i)‖ ^ m * Real.exp (-(1 / (2 * (L : ℝ))) * m) ≤
        ‖∑ j, σ (a j) * σ (b j) ^ m‖ := by
  obtain ⟨T, hT, lower⟩ := Effective.nonCancellation
  refine ⟨T, hT, ?_⟩
  intro k L hL K _ _ hd hD σ s hs hsk a b ha hb hha hhb hfree m hm i
  let p := k + 2 * L
  have hkp : k ≤ p := Nat.le_add_right ..
  have hkr : (k : ℝ) ≤ p := Nat.cast_le.mpr hkp
  let v : Place K := .inf (NumberField.InfinitePlace.mk σ)
  have hv : ArithmeticJacobian.step v ≤ p := by
    change (0 : ℝ) ≤ p
    positivity
  have habv (x : K) : v.abv x = ‖σ x‖ := rfl
  have hc (j : Fin s) (r : ℕ) : height ((C (a j)).coeff r) ≤ p := by
    rw [coeff_C]
    split
    · exact (hha j).trans hkr
    · rw [height_zero]; positivity
  have hε : 1 / (p : ℝ) ≤ 1 / (2 * (L : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (Nat.le_add_left (2 * L) k)
  have h := lower p (hs.trans (hsk.trans hkp)) K (hd.trans hkp) (hD.trans hkr) v hv
    s hs (hsk.trans hkp) (fun j => C (a j)) b hb (fun j => C_ne_zero.mpr (ha j))
    (fun j => by rw [natDegree_C]; exact Nat.zero_le _) hc (fun j => (hhb j).trans hkr)
    hfree _ hε m hm i
  simpa only [habv, eval_C, map_sum, map_mul, map_pow] using h

private lemma decay {k L m : ℕ} (hL : 1 ≤ L) (hm : 2 * L * (k + k * k) < m)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (k : ℝ) * (Real.exp ((k : ℝ) * k) * (ρ * Real.exp (-(1 / (L : ℝ)))) ^ m) <
      ρ ^ m * Real.exp (-(1 / (2 * (L : ℝ))) * m) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have ht : (k : ℝ) + k * k < (m : ℝ) / (2 * L) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast hm
  have he : (k : ℝ) + k * k + m * (-(1 / (L : ℝ))) < -(1 / (2 * (L : ℝ))) * m := by
    refine (add_lt_add_left ht _).trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ Real.exp k * (Real.exp ((k : ℝ) * k) * (ρ * Real.exp (-(1 / (L : ℝ)))) ^ m) :=
      mul_le_mul_of_nonneg_right ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (by positivity)
    _ = ρ ^ m * Real.exp ((k : ℝ) + k * k + m * (-(1 / (L : ℝ)))) := by
      rw [mul_pow, Real.exp_add, Real.exp_add, Real.exp_nat_mul _ m]
      ring
    _ < _ := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) (pow_pos hρ _)

private lemma tail_bound {k L s m : ℕ} (hL : 1 ≤ L) (hs : s ≤ k)
    (hm : 2 * L * (k + k * k) < m) {K : Type} [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ k) (σ : K →+* ℂ) (a b : Fin s → K) (hha : ∀ i, height (a i) ≤ k)
    {ρ : ℝ} (hρ : 0 < ρ) (R : Finset (Fin s))
    (hR : ∀ i ∈ R, ‖σ (b i)‖ ≤ ρ * Real.exp (-(1 / (L : ℝ)))) :
    ‖∑ i ∈ R, σ (a i) * σ (b i) ^ m‖ < ρ ^ m * Real.exp (-(1 / (2 * (L : ℝ))) * m) := by
  have hc : R.card ≤ k := (Finset.card_le_univ _).trans (by simpa using hs)
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ (decay hL hm hρ))
  refine (Finset.sum_le_card_nsmul R _
    (Real.exp ((k : ℝ) * k) * (ρ * Real.exp (-(1 / (L : ℝ)))) ^ m) ?_).trans ?_
  · intro i hi
    have hd' : (minpoly ℚ (a i)).natDegree ≤ k := by
      rw [← jointDegree_const (ι := Unit)]
      exact (jointDegree_le _).trans hd
    have ha := (norm_map_le σ (a i)).trans (Real.exp_le_exp.mpr
      (mul_le_mul (Nat.cast_le.mpr hd') (hha i) (height_nonneg _) (Nat.cast_nonneg _)))
    rw [norm_mul, norm_pow]
    exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) (hR i hi) m)
      (by positivity) (Real.exp_pos _).le
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

/-- Since the full sum is real, the imaginary parts of the leading block and
remainder cancel. A strict norm comparison therefore determines the sign. -/
private lemma neg_iff_of_remainder {u : ℤ} {z : ℂ} (h : ‖(u : ℂ) - z‖ < ‖z‖) :
    u < 0 ↔ z.re < 0 := by
  have hs := mul_self_lt_mul_self (norm_nonneg _) h
  have hr := Complex.sq_norm_sub_sq_im ((u : ℂ) - z)
  rw [Complex.sub_im, Complex.sub_re, Complex.intCast_im, Complex.intCast_re] at hr
  have hp : 0 < (u : ℝ) * z.re := by
    nlinarith only [hs, hr, Complex.sq_norm_sub_sq_im z, sq_nonneg (u : ℝ)]
  rw [show u < 0 ↔ (u : ℝ) < 0 by norm_cast]
  rcases mul_pos_iff.mp hp with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact iff_of_false hl.not_gt hr.not_gt
  · exact iff_of_true hl hr

private lemma transfer {B : ℕ → ℕ} (orb : OrbitBound B) {p s t N : ℕ}
    (hs : s ≤ p) (ht : t ≤ p) (htN : t ≤ N) (hBN : B p ≤ N)
    (a b w : Fin s → ℂ) (ha : ∀ i, Small p (a i)) (hb : ∀ i, Small p (b i))
    (hne : ∀ i, b i ≠ 0) (hw : ∀ i, ‖w i‖ = 1) (hw' : ∀ i, w i ^ 2 * conj (b i) = b i)
    (u : ℕ → ℤ) (hsign : ∀ m ≥ t, u m < 0 ↔ (∑ i, a i * w i ^ m).re < 0) :
    ((∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N ≤ m → 0 ≤ u m) ∧
    ((∀ m ≤ N, 0 ≤ u m) → ∀ m, 0 ≤ u m) := by
  constructor
  · intro hu m hm
    by_contra! h
    obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp hu
    obtain ⟨n, hn, hneg⟩ := returns a w hw m ((hsign m (htN.trans hm)).mp h) (t + r)
    exact (hr n (by omega)).not_gt ((hsign n (by omega)).mpr hneg)
  · intro hu m
    by_cases hm : m ≤ N
    · exact hu m hm
    by_contra! h
    have htm : t ≤ m := by omega
    obtain ⟨n, hn, hle, hneg⟩ := orb p s t hs ht a b w ha hb hne hw hw'
      ⟨m, htm, (hsign m htm).mp h⟩
    exact (hu n (hle.trans hBN)).not_gt ((hsign n hn).mpr hneg)

/-- A computable negative-orbit witness bound suffices for both positivity
questions. Above a uniform cutoff the dominant block alone controls the sign. -/
theorem signs_of_orbit {B : ℕ → ℕ} (hB : Computable B) (orb : OrbitBound B) :
    ∃ T : ℕ → ℕ, Computable T ∧ SignBound T := by
  classical
  obtain ⟨L, hL, gap⟩ := modulus_gap
  obtain ⟨P, hP, small⟩ := small_uniform
  obtain ⟨T, hT, lower⟩ := leading_bound
  let t (k : ℕ) := T (k + 2 * L k) + 2 * L k * (k + k * k) + 1
  let p (k : ℕ) := k + P k + t k
  refine ⟨fun k => t k + B (p k), ?_, ?_⟩
  · have add := Primrec.nat_add.to_comp
    have mul := Primrec.nat_mul.to_comp
    have h2 := mul.comp (.const 2) hL
    have ht : Computable t := Computable.succ.comp (add.comp (hT.comp (add.comp .id h2))
      (mul.comp h2 (add.comp .id (mul.comp .id .id))))
    exact add.comp ht (hB.comp (add.comp (add.comp .id hP) ht))
  intro k K _ _ hd hD s hs a b ha hb hha hhb hfree u hu
  by_cases hs0 : s = 0
  · subst s
    have hz (m : ℕ) : u m = 0 := by simpa using hu m
    simp [hz]
  let σ : K →+* ℂ := Classical.ofNonempty
  have hn (i) : σ (b i) ≠ 0 := by simpa only [map_zero] using σ.injective.ne (hb i)
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖σ (b i)‖)
    ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_univ _⟩
  let ρ := ‖σ (b j)‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (hn j)
  let S := Finset.univ.filter fun i => ‖σ (b i)‖ = ρ
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hS : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hSk : S.card ≤ k := (Finset.card_le_univ _).trans (by simpa using hs)
  let e := S.equivFin.symm
  let A (i : Fin S.card) := σ (a (e i))
  let D (i : Fin S.card) := σ (b (e i))
  let w (i : Fin S.card) := D i / (ρ : ℂ)
  have hDρ (i) : ‖D i‖ = ρ := (Finset.mem_filter.mp (e i).property).2
  have hw (i) : ‖w i‖ = 1 := by
    unfold w
    rw [norm_div, hDρ, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
  have hw' (i) : w i ^ 2 * conj (D i) = D i := by
    unfold w
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne')),
      sq (D i), mul_assoc, Complex.mul_conj', hDρ]
  have hPk : P k ≤ p k := by unfold p; omega
  refine transfer orb (p := p k) (t := t k) (by unfold p; omega) (Nat.le_add_left ..)
    (Nat.le_add_right ..) (Nat.le_add_left ..) A D w
    (fun i => (small k K hd σ _ (hha (e i))).mono hPk)
    (fun i => (small k K hd σ _ (hhb (e i))).mono hPk) (fun i => hn (e i)) hw hw' u ?_
  intro m hm
  have hl : T (k + 2 * L k) < m := by unfold t at hm; omega
  have ht : 2 * L k * (k + k * k) < m := by unfold t at hm; omega
  have hlead : ρ ^ m * Real.exp (-(1 / (2 * (L k : ℝ))) * m) ≤ ‖∑ i, A i * D i ^ m‖ := by
    have h := lower k (L k) (gap k).1 K hd hD σ S.card hS hSk (fun i => a (e i))
      (fun i => b (e i)) (fun i => ha (e i)) (fun i => hb (e i))
      (fun i => hha (e i)) (fun i => hhb (e i))
      (fun i l hil => hfree (e i) (e l) (fun he => hil (e.injective (Subtype.ext he))))
      m hl (S.equivFin ⟨j, hj⟩)
    simpa only [A, D, ρ, e, Equiv.symm_apply_apply] using h
  have htail := tail_bound (gap k).1 hs ht hd σ a b hha hρ Sᶜ (by
    intro i hi
    have hlt : ‖σ (b i)‖ < ρ := lt_of_le_of_ne (hmax i (Finset.mem_univ _))
      (fun he => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    exact (gap k).2 K hd σ _ _ (hhb i) (hhb j) hlt)
  have hsum : (u m : ℂ) = (∑ i, A i * D i ^ m) + ∑ i ∈ Sᶜ, σ (a i) * σ (b i) ^ m := by
    have he : (∑ i, A i * D i ^ m) = ∑ i ∈ S, σ (a i) * σ (b i) ^ m := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [he, Finset.sum_add_sum_compl]
    simpa only [map_intCast, map_sum, map_mul, map_pow] using congrArg σ (hu m)
  have hneg : u m < 0 ↔ (∑ i, A i * D i ^ m).re < 0 := by
    apply neg_iff_of_remainder
    rw [hsum, add_sub_cancel_left]
    exact htail.trans_le hlead
  unfold w
  simp_rw [div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    div_lt_iff₀ (pow_pos hρ _), zero_mul]
  exact hneg

end Positive
