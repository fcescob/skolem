module

public import Effective.Spectrum
import Effective.Splitting
import Effective.Decimation
import Effective.Torsion
import Effective.Discriminant
import Effective.LowerHeight
import Effective.Cramer
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

public section
namespace Effective
open NonCancellation OAI.NumberTheory.Transcendence.Arith

variable {N M : ℕ}

/-- Bound all coefficients of the running state, including the shifted entries. -/
private theorem state_bound {c u : Fin N → ℤ} (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u i| ≤ M)
    (n : ℕ) (j : Fin N) : |((recStep N c)^[n] u) j| ≤ ((N : ℤ) * M + M + 1) ^ (n + 1) := by
  let R := (N : ℤ) * M + M + 1
  have hR : 1 ≤ R := by unfold R; have := Int.natCast_nonneg (N * M); push_cast at this; omega
  induction n generalizing j with
  | zero =>
    rw [Function.iterate_zero_apply, zero_add, pow_one]
    exact (hu j).trans (by have := Int.natCast_nonneg (N * M); push_cast at this; omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply', recStep]
    split
    · exact (ih _).trans (pow_le_pow_right₀ hR (Nat.le_succ _))
    · calc
        _ ≤ ∑ _i : Fin N, (M : ℤ) * R ^ (n + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hc i) (ih i) (abs_nonneg _) (by positivity)
        _ = (N : ℤ) * M * R ^ (n + 1) := by simp [mul_assoc]
        _ ≤ R ^ (n + 1 + 1) := by
          rw [pow_succ' R (n+1)]
          exact mul_le_mul_of_nonneg_right (by unfold R; omega) (pow_nonneg (by omega) _)

private theorem rec_height (K : Type) [Field K] [NumberField K] {c u : Fin N → ℤ}
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u i| ≤ M) (n : ℕ) :
    height (recSeq N c u n : K) ≤ ((n : ℝ) + 1) * (N * (M : ℝ) + M + 1) := by
  let R := (N : ℝ) * M + M + 1
  have hR : 1 ≤ R := by unfold R; exact le_add_of_nonneg_left (by positivity)
  have hval : ‖recSeq N c u n‖ ≤ R ^ (n+1) := by
    rw [recSeq_eq_iterate]
    split
    · rename_i h
      rw [Int.norm_eq_abs]
      unfold R
      exact_mod_cast state_bound hc hu n ⟨0,h⟩
    · rw [norm_zero]; exact pow_nonneg (zero_le_one.trans hR) _
  rw [height_intCast]
  refine (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le (one_le_pow₀ hR) hval)).trans ?_
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (zero_le_one.trans hR)) (by positivity)

/-- This is a bound on data size, not the zero cutoff. -/
def rawSize (N M : ℕ) :=
  N + N.factorial + (N * M + M + 1) + skolemPeriod N + (N+M+2)^3 + skolemPeriod N * (N+M+2)^3

theorem rawSize_computable : Computable₂ rawSize := by
  have add := Primrec.nat_add
  have mul := Primrec.nat_mul
  have p := primrec_skolemPeriod.comp₂ (Primrec₂.left (α := ℕ) (β := ℕ))
  have q : Primrec₂ (fun n m : ℕ => (n+m+2)^3) :=
    primrec_pow.comp₂ (add.comp₂ add (.const 2)) (.const 3)
  exact (add.comp₂ (add.comp₂ (add.comp₂ (add.comp₂ (add.comp₂ .left
    (primrec_factorial.comp₂ .left)) (add.comp₂ (add.comp₂ mul .right) (.const 1))) p) q)
      (mul.comp₂ p q)).to_comp

private theorem samples_small {k s p m r : ℕ} (hN : N ≤ k) (hc : N * M + M + 1 ≤ k)
    (hs : s ≤ k) (hp : p ≤ k) (hr : r < p) (hm : m < s * (k+1)) :
    (((N + p * m + r : ℕ) : ℝ) + 1) * (N * (M : ℝ) + M + 1) ≤ (k + 1 : ℝ) ^ 4 := by
  have hm' := hm.le.trans (Nat.mul_le_mul_right _ hs)
  have h : N + p * m + r + 1 ≤ (k+1)^3 := by
    calc
      _ ≤ k + k * (k * (k+1)) + k + 1 := by gcongr; omega
      _ ≤ (k+1)^3 := by nlinarith [Nat.zero_le (k^2)]
  rw [show (k+1 : ℝ)^4 = (k+1 : ℝ)^3 * (k+1) from pow_succ _ 3]
  exact mul_le_mul (by exact_mod_cast h) (by exact_mod_cast hc.trans (Nat.le_succ k))
    (by positivity) (by positivity)

theorem raw_expansion_of_multiplicity {d : ℕ} (c u : Fin N → ℤ) (hc : ∀ i, |c i| ≤ M)
    (hu : ∀ i, |u i| ≤ M) {r : ℕ} (hr : r < skolemPeriod N) (hd : d ≤ N)
    (hm : ∀ (E : Spectrum c M) (z : E.K), (system c E.K).charPoly.rootMultiplicity z ≤ d + 1) :
    ∃ e : RawExpansion (rawSize N M) (fun m => recSeq N c u (N + skolemPeriod N * m + r)),
      ∀ i, (e.Q i).natDegree ≤ d := by
  classical
  obtain ⟨E⟩ := spectrum_exists c hc
  obtain ⟨s,b,Q,hs,hb,hinj,hl,hQ,hdeg,heq⟩ := class_expansion_of_multiplicity c u E r (hm E)
  have hn : N ≤ rawSize N M := by unfold rawSize; omega
  have hdegK : N.factorial ≤ rawSize N M := by unfold rawSize; omega
  have hp : skolemPeriod N ≤ rawSize N M := by unfold rawSize; omega
  have hc' : N * M + M + 1 ≤ rawSize N M := by unfold rawSize; omega
  have hh : (N+M+2)^3 ≤ rawSize N M := by unfold rawSize; omega
  have hb' : (skolemPeriod N) * (N+M+2)^3 ≤ rawSize N M := by unfold rawSize; omega
  refine ⟨{ K := E.K
            degree := E.degree.trans hdegK
            gens := (system c E.K).charPoly.roots.toFinset
            integral := fun z h => E.integral z (Multiset.mem_toFinset.mp h)
            genHeight := fun z h => (E.height_le z (Multiset.mem_toFinset.mp h)).trans
              (by exact_mod_cast hh)
            generates := ?_
            s := s
            length := hs.trans hn
            b := b
            Q := Q
            roots := hb
            rootHeight := ?_
            free := ?_
            polys := hQ
            degrees := fun i => (hdeg i).trans (hd.trans hn)
            initial := fun m hm => (rec_height E.K hc hu _).trans
              (samples_small hn hc' (hs.trans hn) hp hr hm)
            eqn := heq }, hdeg⟩
  · convert E.generates using 2
    ext z
    simp
  · intro i
    obtain ⟨z,hz,he⟩ := hl i
    rw [he, height_pow]
    exact (mul_le_mul_of_nonneg_left (E.height_le z hz) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hb')
  · intro i j hij
    obtain ⟨x,_,hx⟩ := hl i
    obtain ⟨y,_,hy⟩ := hl j
    have hne := hinj.ne hij
    have hy' := hb j
    rw [hx,hy] at hne ⊢
    rw [hy] at hy'
    exact period_free E.degree hy' hne

theorem raw_expansion (c u : Fin N → ℤ) (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u i| ≤ M)
    {r : ℕ} (hr : r < skolemPeriod N) : Nonempty (RawExpansion (rawSize N M)
      (fun m => recSeq N c u (N + skolemPeriod N * m + r))) := by
  obtain ⟨e, _⟩ := raw_expansion_of_multiplicity c u hc hu hr (le_refl N)
    fun E z => (E.multiplicity_le z).trans (Nat.le_succ N)
  exact ⟨e⟩

/-- A single total recursive size function works for every input and residue.
Neither root enumeration nor equality testing on arbitrary reals is needed
by the resulting decision algorithm. -/
theorem uniform_expansion : ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
    ∀ (N M : ℕ) (c u : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u i| ≤ M) →
      ∀ r < skolemPeriod N, Nonempty (Expansion (f N M)
        (fun m => recSeq N c u (N + skolemPeriod N * m + r))) := by
  obtain ⟨D,hD,disc⟩ := disc_bound
  obtain ⟨A,hA,coeff⟩ := coefficient_bound
  obtain ⟨L,hL,sep⟩ := height_separation
  let f (k : ℕ) := k + D k + A k + L k
  have hf : Computable f := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp .id hD) hA) hL
  refine ⟨fun n m => f (rawSize n m), hf.comp₂ rawSize_computable, ?_⟩
  intro n m c u hc hu r hr
  obtain ⟨e⟩ := raw_expansion c u hc hu hr
  let k := rawSize n m
  have hk : k ≤ f k := by unfold f; omega
  have hkr : (k : ℝ) ≤ f k := by exact_mod_cast hk
  refine ⟨{ K := e.K
            degree := e.degree.trans hk
            disc := (disc e).trans (Nat.cast_le.mpr (show D k ≤ f k by unfold f; omega))
            s := e.s
            length := e.length.trans hk
            b := e.b
            Q := e.Q
            roots := e.roots
            rootHeight := fun i => (e.rootHeight i).trans hkr
            sep := ?_
            polys := e.polys
            degrees := fun i => (e.degrees i).trans hk
            coeffs := fun i j => (coeff e i j).trans (Nat.cast_le.mpr
              (show A k ≤ f k by unfold f; omega))
            eqn := e.eqn }⟩
  intro i j hij
  have h := sep k e.K e.degree _ (div_ne_zero (e.roots i) (e.roots j)) (e.free i j hij)
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show L k ≤ f k by unfold f; omega))
    (height_nonneg _))

end Effective
