module

public import Positive.Lift
import Positive.Critical
import Positive.Density
import Positive.Shadow
import OAI.NumberTheory.EffectiveVojta.Extraction.Dictionary

/-!
Negative critical values cannot disappear under standard part. This gives a
computable hitting time without computing a basis for multiplicative relations
or assuming an effective real quantifier-elimination theorem.
-/

public section
noncomputable section
namespace Positive.Orbit
open OAI.NumberTheory.EffectiveVojta ManySortedModel

section
variable {F R : Type} [Field F] [CharZero F] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem descent (p : Plane F R) {s : ℕ} (a w : Fin s → F)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hu : ∀ i, w i * p.bar (w i) = 1) (t : ℕ)
    (hpos : ∀ n ≥ t, 0 ≤ p.re (∑ i, a i * w i ^ n))
    (hcrit : ∀ (d : ℕ) (A B : Fin d → Fin s → ℕ),
      (∀ j, ∏ i, w i ^ A j i = ∏ i, w i ^ B j i) →
      ∃ (z : Fin s → F) (μ : Fin d → F), (∀ i, z i * p.bar (z i) = 1) ∧
        (∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i) ∧
        p.re (∑ i, a i * z i) < 0 ∧
        ∀ i, a i * z i - p.bar (a i * z i) = ∑ j, μ j * ((A j i : F) - B j i)) : False := by
  obtain ⟨d,A,B,hrel,nonneg⟩ := orbit_relations (p.shadow ∘ a) (p.shadow ∘ w)
    (fun i => p.norm_shadow (hu i)) t (fun n hn => p.shadow_sum a w ha hu n (hpos n hn))
  have alg (u : Fin s → ℕ) : IsAlgebraic ℚ (∏ i, w i ^ u i) :=
    (IsIntegral.prod _ (fun i _ => (hw i).isIntegral.pow (u i))).isAlgebraic
  have rel (j : Fin d) : ∏ i, w i ^ A j i = ∏ i, w i ^ B j i := by
    apply p.shadow_inj (alg _) (alg _)
    rw [p.shadow_prod w (fun i => p.finite_unit (hu i)),
        p.shadow_prod w (fun i => p.finite_unit (hu i))]
    exact hrel j
  obtain ⟨z,μ,hz,hzrel,neg,hgrad⟩ := hcrit d A B rel
  have hb (i : Fin s) : p.bar (a i * z i) = p.bar (a i) / z i := by
    rw [p.bar_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_right (hz i)]
  have hc : IsAlgebraic ℚ (∑ i, (a i * z i + p.bar (a i * z i))) := by
    simp_rw [hb] at hgrad ⊢
    exact critical_algebraic a (p.bar ∘ a) z A B μ ha (fun i => p.alg_bar (ha i))
      (fun i => left_ne_zero_of_mul (one_ne_zero ∘ (hz i).symm.trans)) hzrel hgrad
  apply (p.shadow_neg a z ha hz hc neg).not_ge
  apply nonneg (p.shadow ∘ z) (fun i => p.norm_shadow (hz i))
  intro j
  have e := congrArg p.shadow (hzrel j)
  rw [p.shadow_prod z (fun i => p.finite_unit (hz i)),
      p.shadow_prod z (fun i => p.finite_unit (hz i))] at e
  exact e
end

variable {M : ManySortedModel Context} [M.Basic] [M.FieldLaws Cx]

private theorem exclude (l : Laws M) (pl : Coords M) (pack : Packs M) (crit : CriticalLaw M)
    (k : ℕ) (hk : (k : M.N) = size M)
    (fails : ∀ o : ℕ, ∀ n : M.N, start M ≤ n → n ≤ o → 0 ≤ re M (value M (w M) n (len M))) : False := by
  obtain ⟨s,hs⟩ := M.exists_natCast_of_le (l.card.trans hk.ge)
  obtain ⟨t,ht⟩ := M.exists_natCast_of_le (l.first.trans hk.ge)
  have hi (i : Fin s) : (i.val : M.N) < len M := by rw [hs]; exact Nat.cast_lt.mpr i.isLt
  have alg (i : Fin s) : IsAlgebraic ℚ (w M i.val) := by
    have hb := l.alg hk (l.root _ (hi i))
    have he := l.rot _ (hi i)
    have hne := right_ne_zero_of_mul (he.trans_ne (l.ne _ (hi i)))
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [pow_two, (eq_div_iff hne).mpr he, div_eq_mul_inv]
    exact hb.mul (IsAlgebraic.inv_iff.mpr (pl.plane.alg_bar hb))
  refine descent pl.plane (fun i : Fin s => a M i.val) (fun i => w M i.val)
    (fun i => l.alg hk (l.coeff _ (hi i))) alg (fun i => l.unit _ (hi i)) t ?_
    (fun _ A B => external_critical l pack crit hs A B)
  intro n hn
  have h := fails n n (ht.trans_le (Nat.cast_le.mpr hn)) le_rfl
  rw [hs,l.val_fin] at h
  exact h

private def Ready (M : ManySortedModel Context) : Prop := ∀ k : ℕ,
  (¬∀ o, M.test Bad k o) ∧ ∀ a b : ℕ, a ≤ b → M.test Bad k b → M.test Bad k a

private def ready : Event Ready := by
  at_generic M =>
    have := here% (basic Context)
    have := here% (fieldLaws Cx)
    have l := here% laws
    have q := here% quote_nat
    have pl := here% coords
    have pack : Packs M := here% packs
    have crit := here% critical
    intro k
    have spec (o : ℕ) : M.test Bad k o ↔ (k : M.N) = size M ∧
        ∀ n : M.N, start M ≤ n → n ≤ o → 0 ≤ re M (value M (w M) n (len M)) := by
      rw [test,q,q,l.bad]
    constructor
    · intro bad
      exact exclude l pl pack crit k ((spec 0).mp (bad 0)).1 fun o => ((spec o).mp (bad o)).2
    · intro a b hab hb
      obtain ⟨hk,ht⟩ := (spec b).mp hb
      exact (spec a).mpr ⟨hk, fun n hn h => ht n hn (h.trans (Nat.cast_le.mpr hab))⟩

private def request : Request (fun _ : ℕ => True) Bad where
  U := Ready
  evt := ready
  ready := by
    intro k _
    refine ⟨Set.univ, fun M u bad => (u k).1 (fun o => bad o trivial), ?_⟩
    intro a _ b _
    exact ⟨max a b, trivial, fun M u hb =>
      ⟨(u k).2 a _ (le_max_left _ _) hb, (u k).2 b _ (le_max_right _ _) hb⟩⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem dictionary : Traceable request.trail := by agree_dict

theorem bound : ∃ B : ℕ → ℕ, Computable B ∧ OrbitBound B := by
  have total (k : ℕ) : ∃ o : ℕ, o ∈ request.cfg.solve k :=
    Part.dom_iff_mem.mp (request.halts k trivial)
  choose B hB using total
  refine ⟨B,request.cfg.solve_partrec.of_eq_tot hB,?_⟩
  intro k s t hs ht a b w ha hb hne hw hrot hn
  let c : Context := ⟨k,s,t,a,b,w,hs,ht,ha,hb,hne,hw,hrot,hn⟩
  by_contra! h
  exact request.sound dictionary k (B k) (hB k) c ⟨rfl,h⟩

end Positive.Orbit
