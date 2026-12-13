module

public import Effective.Search
import Effective.Coefficient
import Effective.LogBasis
import Effective.Constants
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
Apply the arithmetic Jacobian estimate to two logarithmic frames at a time.
A zero sum with pairwise separated ratios would differentiate to a shorter
zero sum with the same properties. The case of equal logarithmic derivatives
is ruled out by the height of algebraic constants.
-/

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.ManySortedModel
  OAI.NumberTheory.EffectiveVojta.Transfer OAI.NumberTheory.Vojta.Geometry Module
open Finset

variable {C : Type 1} {M : ManySortedModel C} {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F] {H : M.R}

private theorem small_twist {x a : M.ty F} (hx : x ≠ 0) (ha : a ≠ 0)
    (hit : Little H (M.mean (M.hit x))) (h : Little H (M.height a)) :
    Little H (M.mean (M.hit (a * x))) := by
  have hle : M.hit (a*x) ≤ |M.logAbs a| + M.hit x := by
    apply Cost.le_iff.mpr
    intro v
    rw [Cost.add_apply, Cost.abs_apply]
    by_cases hz : M.logAbs a v = 0
    · rw [hit_apply, hit_apply, logAbs_mul ha hx, Cost.add_apply, hz, zero_add, abs_zero, zero_add]
    exact (v.hit_le_step _).trans (le_add_of_le_of_nonneg (v.step_le_abs_logAbs a hz)
      (Cost.nonneg_iff.mp (M.hit_nonneg x) v))
  have hm := M.mean_mono hle
  rw [M.mean_add, M.mean_abs_logAbs, two_mul] at hm
  exact ((h.add h).add hit).of_le (M.mean_nonneg (M.hit_nonneg _)) hm

private lemma local_small (hdeg : ∃ n : ℕ, M.degree F ≤ n) (v : M.Place F)
    {a : M.ty F} (h : Little H (M.height a)) : Little H (M.logAbs a v) := by
  obtain ⟨n,hn⟩ := hdeg
  obtain ⟨d,hd⟩ := M.exists_natCast_of_le hn
  have he := v.abs_logAbs_le a
  rw [hd,M.ofNat_natCast,mul_comm] at he
  exact (h.mul_limited (Limited.natCast d)).of_abs_le (he.trans (le_abs_self _))

private lemma local_sub (hdeg : ∃ n : ℕ, M.degree F ≤ n) (v : M.Place F) {a b : M.ty F} (hH : Unlimited H)
    (ha : Minor H (M.logAbs a v)) (hb : Minor H (M.logAbs b v)) :
    Minor H (M.logAbs (a-b) v) := by
  by_cases he : a-b = 0
  · rw [he,M.logAbs_zero,Cost.zero_apply]
    exact Minor.zero hH.nonneg
  rw [sub_eq_add_neg] at he ⊢
  have h := Cost.le_iff.mp (M.logAbs_add_le he) v
  rw [M.logAbs_neg,Cost.add_apply,Cost.sup_apply,Cost.sup_apply,Cost.zero_apply] at h
  have ht := (M.limited_height_natCast F 2).little hH
  norm_num at ht
  exact ((ha.max hb).add ((Minor.zero hH.nonneg).max
    (local_small hdeg v ht).minor)).of_le h

private theorem differential_step (hdeg : ∃ n : ℕ, M.degree F ≤ n) (jac : NumberFieldJacobianBound M F)
    (hH : Unlimited H) (hdisc : Little H (M.disc F)) (v : M.Place F)
    (hstep : Little H v.step)
    (atom : ∀ g : M.Cost F, 0 ≤ g → Minor H (M.mean g) → Minor H (g v))
    {ι : Type} [Fintype ι]
    (x : ι → M.ty F) (hne : ∀ i, x i ≠ 0) (hmod : ∀ i, Modest H (M.height (x i)))
    (hhit : ∀ i, Little H (M.mean (M.hit (x i))))
    {i j : ι} (hsep : ¬ Little H (M.height (x i / x j))) :
    ∃ a : ι → M.ty F, a i ≠ 0 ∧ a j = 0 ∧ (∀ r, Little H (M.height (a r))) ∧
      ∃ c : M.ty F, Minor H (M.logAbs c v) ∧ (∑ r, a r * x r) = c * ∑ r, x r := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let z (r : ι) : K := ⟨x r, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self r)⟩
  let ev : K →+* M.ty F := K.val.toRingHom
  have hx (r : ι) : ev (z r) = x r := rfl
  have hzn (r : ι) : z r ≠ 0 := fun h => hne r ((hx r).symm.trans (h ▸ map_zero ev))
  have htop : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hK : K.toSubfield ≤ M.modestField F hH := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    · rintro _ ⟨r,rfl⟩
      exact hmod r
  have hht (y : K) : Modest H (M.height (ev y)) := hK y.property
  let _ : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    ⟨(Set.finite_range x).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  obtain ⟨I,fi,b,r,hr⟩ := log_basis z htop
  have hdiff : dlog ℚ (z i) ≠ dlog ℚ (z j) := by
    intro he
    have halg := (algebraic_quotient (hzn i) (hzn j) he).algHom K.val
    change IsAlgebraic ℚ (ev (z i / z j)) at halg
    rw [map_div₀, hx, hx] at halg
    exact hsep ((algebraic_limited halg).little hH)
  obtain ⟨k,hk⟩ : ∃ k, b.repr (dlog ℚ (z i)) k ≠ b.repr (dlog ℚ (z j)) k := by
    by_contra! h
    exact hdiff (b.repr.injective (Finsupp.ext h))
  let d (l : ι) := ev (b.repr (dlog ℚ (z l)) k)
  have control := coeff_control hdeg jac hH hdisc v hstep atom ev hht b (z ∘ r)
    (fun u => hzn _) hr (fun u => hhit (r u))
  have small (l : ι) : d l ∈ M.smallField F hH := (control (z l) k).1 (hhit l)
  let e := ev (b.repr (dlog ℚ (∑ l, z l)) k)
  have hd : ∑ l, d l * x l = e * ∑ l, x l := by
    have he := congrArg ev (derivative_relation z b k)
    rw [map_sum, map_mul, map_sum] at he
    simpa only [map_mul, hx, d, e] using he
  refine ⟨fun l => d l - d j, sub_ne_zero.mpr (ev.injective.ne hk), sub_self _,
    fun l => sub_mem (small l) (small j), e - d j,
    local_sub hdeg v hH (control (∑ l, z l) k).2 (control (z j) k).2, ?_⟩
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hd]

theorem rigidity : Rigid := by
  classical
  intro C M F _ _ _ _ H hdeg jac hH hdisc v hstep atom s x hs hne hmod hhit hsum
  by_contra! hsep
  have descend (t : Finset (Fin s)) (ht : t.Nonempty) (y : Fin s → M.ty F)
      (hn : ∀ i ∈ t, y i ≠ 0) (hm : ∀ i ∈ t, Modest H (M.height (y i)))
      (hh : ∀ i ∈ t, Little H (M.mean (M.hit (y i))))
      (hp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬Little H (M.height (y i / y j)))
      (hz : (∑ i ∈ t, y i) ≠ 0 → ∀ i ∈ t,
        ¬ Minor H (M.logAbs (y i) v - M.logAbs (∑ j ∈ t, y j) v)) : False := by
    induction t using Finset.strongInductionOn generalizing y with
    | _ t ih =>
      obtain ⟨i,hi⟩ := ht
      obtain ⟨j,hj,hij⟩ : ∃ j ∈ t, i ≠ j := by
        by_contra! he
        have hsng := eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => (he j hj).symm⟩
        subst t
        rw [sum_singleton] at hz
        exact hz (hn i (mem_singleton_self _)) i (mem_singleton_self _) (by
          rw [sub_self]; exact Minor.zero hH.nonneg)
      let z (l : t) := y l.val
      obtain ⟨a,hai,haj,ha,c,hc,hsum'⟩ := differential_step hdeg jac hH hdisc v hstep atom z
        (fun l => hn _ l.property) (fun l => hm _ l.property) (fun l => hh _ l.property)
        (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) (hp i hi j hj hij)
      let d (r : Fin s) := if h : r ∈ t then a ⟨r,h⟩ else 0
      have hsmall (r : Fin s) (hr : r ∈ t) : d r ∈ M.smallField F hH := by
        rw [show d r = a ⟨r,hr⟩ from dite_eq_left hr]; exact ha _
      let u := t.filter (fun r => d r ≠ 0)
      have hu : u ⊂ t := ⟨filter_subset _ _, fun h => (mem_filter.mp (h hj)).2
        ((dite_eq_left hj).trans haj)⟩
      have hui : i ∈ u := mem_filter.mpr ⟨hi, by simp only [d, dite_eq_left hi]; exact hai⟩
      refine ih u hu ⟨i,hui⟩ (fun l => d l * y l) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        exact mul_ne_zero (mem_filter.mp hl).2 (hn l (hu.1 hl))
      · intro l hl
        have hs' : Little H (M.height (d l)) := hsmall l (hu.1 hl)
        exact (hs'.modest.add (hm l (hu.1 hl))).of_le (M.height_nonneg _) (M.height_mul_le _ _)
      · intro l hl
        exact small_twist (hn l (hu.1 hl)) (mem_filter.mp hl).2 (hh l (hu.1 hl)) (hsmall l (hu.1 hl))
      · intro l hl r hr hne hsmall'
        apply hp l (hu.1 hl) r (hu.1 hr) hne
        have hr' : d l * y l / (d r * y r) ∈ M.smallField F hH := hsmall'
        have e : y l / y r = d l * y l / (d r * y r) / (d l / d r) := by
          rw [mul_div_mul_comm, mul_comm, mul_div_cancel_right₀ _
            (div_ne_zero (mem_filter.mp hl).2 (mem_filter.mp hr).2)]
        rw [e]
        exact div_mem hr' (div_mem (hsmall l (hu.1 hl)) (hsmall r (hu.1 hr)))
      · have he : (∑ l ∈ u, d l * y l) = c * ∑ l ∈ t, y l := by
          rw [show u = _ from rfl, sum_filter_of_ne (by intro l _ h hzero; exact h (by rw [hzero,zero_mul])),
            ← sum_coe_sort t (fun l => d l * y l), ← sum_coe_sort t y]
          simpa only [d,z,dite_eq_left (Subtype.property _)] using hsum'
        rw [he]
        intro hprod l hl hmin
        obtain ⟨hd,ht⟩ := mem_filter.mp hl
        apply hz (right_ne_zero_of_mul hprod) l hd
        rw [M.logAbs_mul ht (hn l hd), M.logAbs_mul (left_ne_zero_of_mul hprod)
          (right_ne_zero_of_mul hprod), Cost.add_apply, Cost.add_apply] at hmin
        have hlocal := local_small hdeg v (show Little H (M.height (d l)) from hsmall l hd)
        exact ((hmin.add hc).add hlocal.neg.minor).of_le (by linarith)
  refine descend univ ⟨⟨0,hs⟩,mem_univ _⟩ x (fun i _ => hne i) (fun i _ => hmod i)
    (fun i _ => hhit i) (fun i _ j _ => hsep i j) ?_
  intro h i _ hminor
  exact ((hsum.resolve_left h) i).not_gt (by simpa using hminor.lt hH.pos 1)

end Effective
