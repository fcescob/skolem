module

public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields

public section
noncomputable section

namespace Effective

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.ManySortedModel
  OAI.NumberTheory.EffectiveVojta.Transfer OAI.NumberTheory.Vojta.Geometry Module

variable {C : Type 1} {M : ManySortedModel C} {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F] {H : M.R}

private lemma penalty_minor {I : Type} [Fintype I] (hH : Unlimited H) (x : I → M.ty F)
    (hx : ∀ i, Little H (M.mean (M.hit (x i)))) : Minor H (M.mean (penalty x)) := by
  have h : penalty x ≤ ∑ i, M.hit (x i) := by
    refine Cost.le_iff.mpr fun v => ?_
    rw [penalty, Cost.fold_sup_apply, Cost.zero_apply, Cost.sum_apply]
    have hn (i : I) (_ : i ∈ Finset.univ) := Cost.nonneg_iff.mp (M.hit_nonneg (x i)) v
    exact (Finset.fold_max_le _).mpr ⟨Finset.sum_nonneg hn, fun _ hi => Finset.single_le_sum hn hi⟩
  refine Minor.of_le ?_ (M.mean_mono h)
  rw [M.mean_sum]
  exact Minor.sum hH.nonneg fun i _ => (hx i).minor

-- The chart with determinant one controls the zero branch of the positive part.
private lemma height_le_gain {I : Type} [Fintype I] (J : Bool → M.ty F)
    (x : Bool → I → M.ty F) (hJ : J false = 1) :
    M.height (J true) ≤ M.mean (gain J x) + M.mean (penalty (x true)) +
      M.mean (penalty (x false)) := by
  have h (a : Bool) : M.logAbs (J a) ≤ gain J x + penalty (x a) :=
    sub_le_iff_le_add.mp (Finset.le_sup' (fun a => M.logAbs (J a) - penalty (x a))
      (Finset.mem_univ a))
  have h0 := h false
  rw [hJ, M.logAbs_one] at h0
  rw [M.height_eq_mean, ← M.mean_add, ← M.mean_add]
  apply M.mean_mono
  exact sup_le (le_add_of_le_of_nonneg (h true) (penalty_nonneg _))
    (h0.trans (add_le_add_left (le_add_of_nonneg_right (penalty_nonneg _)) _))

/-- On a basis term the coefficient has small global height. On an arbitrary
sum only the one-sided local bound survives: use the identity chart to make
the gain nonnegative, and charge just one value-group step at `v`. -/
theorem coeff_control (hdeg : ∃ n : ℕ, M.degree F ≤ n) (jac : NumberFieldJacobianBound M F)
    (hH : Unlimited H) (hdisc : Little H (M.disc F)) (v : M.Place F)
    (hstep : Little H v.step)
    (atom : ∀ g : M.Cost F, 0 ≤ g → Minor H (M.mean g) → Minor H (g v))
    {K I : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
    (ev : K →+* M.ty F) (hht : ∀ x, Modest H (M.height (ev x)))
    (b : Basis I K Ω[K⁄ℚ]) (y : I → K) (hy : ∀ i, y i ≠ 0) (hb : ∀ i, b i = dlog ℚ (y i))
    (hp : ∀ i, Little H (M.mean (M.hit (ev (y i))))) (z : K) (i : I) :
    let c := ev (b.repr (dlog ℚ z) i)
    (Little H (M.mean (M.hit (ev z))) → Little H (M.height c)) ∧ Minor H (M.logAbs c v) := by
  let c := b.repr (dlog ℚ z) i
  change (Little H (M.mean (M.hit (ev z))) → Little H (M.height (ev c))) ∧
    Minor H (M.logAbs (ev c) v)
  by_cases hc : c = 0
  · rw [hc, map_zero, M.height_zero, M.logAbs_zero, Cost.zero_apply]
    exact ⟨fun _ => Little.zero hH.nonneg, Minor.zero hH.nonneg⟩
  have hz : z ≠ 0 := by intro h; apply hc; simp [c,h]
  -- Replacing the i-th basis vector gives determinant c by Cramer's rule.
  let f : Bool → I → K := fun a => bif a then Function.update y i z else y
  let J : Bool → K := fun a => bif a then c else 1
  have hf (a : Bool) (j : I) : f a j ≠ 0 := by
    cases a
    · exact hy j
    · by_cases he : j = i
      · simpa [f, he] using hz
      · simpa [f, he] using hy j
  have hJ (a : Bool) : J a = b.det (fun j => dlog ℚ (f a j)) := by
    have hb' : dlog ℚ ∘ y = ⇑b := funext fun j => (hb j).symm
    cases a
    · change 1 = b.det (dlog ℚ ∘ y)
      rw [hb', b.det_self]
    · change c = b.det (dlog ℚ ∘ Function.update y i z)
      rw [Function.comp_update, hb', b.det_apply, b.toMatrix_update, b.toMatrix_self,
        ← Matrix.cramer_apply, Matrix.cramer_one]
      rfl
  let x (a : Bool) (j : I) := ev (f a j)
  have hg : Minor H (M.mean (gain (ev ∘ J) x)) := by
    have h := jac hdeg H hH ev hht b f hf J hJ
      (by rintro (_ | _); exact one_ne_zero; exact hc)
    simpa only [sub_add_cancel] using h.add hdisc.minor
  have hb₀ : Minor H (M.mean (penalty (x false))) := penalty_minor hH _ hp
  constructor
  · intro hpz
    have hp' : Minor H (M.mean (penalty (x true))) := by
      apply penalty_minor hH
      intro j
      by_cases he : j = i
      · simpa [x,f,he] using hpz
      · simpa [x,f,he] using hp j
    exact (((hg.add hp').add hb₀).of_le
      (height_le_gain (ev ∘ J) x (map_one ev))).little (M.height_nonneg _)
  · have hn : 0 ≤ gain (ev ∘ J) x + penalty (x false) := by
      refine Cost.nonneg_iff.mpr fun w => ?_
      have h := le_gain (ev ∘ J) x w false
      rw [Cost.add_apply]
      simpa only [Function.comp_apply, show J false = 1 from rfl, map_one, M.logAbs_one,
        Cost.zero_apply] using sub_le_iff_le_add.mp h
    have h := atom _ hn (by rw [M.mean_add]; exact hg.add hb₀)
    rw [Cost.add_apply] at h
    have h' := h.of_le (le_add_of_nonneg_right (Cost.nonneg_iff.mp (penalty_nonneg (x false)) v))
    have he := sub_le_iff_le_add.mp (le_gain (ev ∘ J) x v true)
    exact (h'.add hstep.minor).of_le (he.trans (add_le_add le_rfl (penalty_le_step _ _)))

end Effective
