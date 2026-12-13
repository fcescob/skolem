module

public import Positive.Model
public import Positive.Minimum

@[expose] public section
noncomputable section
namespace Positive.Orbit
open OAI.NumberTheory.EffectiveVojta ManySortedModel
open scoped ComplexConjugate

set_option maxHeartbeats 1000000 in
def critical : Event CriticalLaw := by
  at_generic M =>
    unfold CriticalLaw
    transfer
    intro c d A B h
    obtain ⟨n,_,hn⟩ := c.neg
    let f (R : ℕ → ℕ → ℕ) (j : Fin d) (i : Fin c.s) := R j i
    let y (i : Fin c.s) := c.w i ^ n
    have rel (j : Fin d) : ∏ i, y i ^ f A j i = ∏ i, y i ^ f B j i := by
      have hw : ∏ i : Fin c.s, c.w i ^ f A j i = ∏ i : Fin c.s, c.w i ^ f B j i := by
        simpa only [← Fin.prod_univ_eq_prod_range, extend_fin, f] using h j.val j.isLt
      have hpow := congrArg (· ^ n) hw
      rw [← Finset.prod_pow, ← Finset.prod_pow] at hpow
      simpa only [y, ← pow_mul, mul_comm n] using hpow
    obtain ⟨z,u,hz,hr,hneg,hgrad⟩ := negative_critical c.a (f A) (f B) y
      (fun i => by simp [y, c.unit]) rel hn
    refine ⟨extend z, extend u, ?_, ?_, ?_, ?_⟩
    · intro i hi; simpa [extend, hi] using hz ⟨i,hi⟩
    · intro j hj
      simpa only [← Fin.prod_univ_eq_prod_range, extend_fin, f] using hr ⟨j,hj⟩
    · simpa only [← Fin.sum_univ_eq_sum_range, extend_fin, pow_one] using hneg
    · intro i hi
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [extend_fin]
      simpa [extend,hi,f] using hgrad ⟨i,hi⟩

variable {M : ManySortedModel Context} [M.Basic] [M.FieldLaws Cx]

lemma Laws.eval_range (l : Laws M) (p q : M.ty Row) (x : F M) (d : ℕ) :
    eval M p q x d = ∑ i ∈ Finset.range d,
      (M.ofNat (p (i : M.N)) - M.ofNat (q (i : M.N))) * x ^ i := by
  induction d with
  | zero => rw [Nat.cast_zero, l.eval0, Finset.sum_range_zero]
  | succ d ih => rw [Nat.cast_succ, l.evalS, ih, Finset.sum_range_succ]; rfl

open Polynomial in
lemma Laws.alg (l : Laws M) {k : ℕ} (hk : (k : M.N) = size M) {x : F M}
    (h : Bounded M x) : IsAlgebraic ℚ x := by
  obtain ⟨d,p,q,hle,hne,hb,he⟩ := h
  obtain ⟨D,rfl⟩ := M.exists_natCast_of_le (hle.trans hk.ge)
  have get (i : ℕ) (hi : i ≤ D) : ∃ c : ℚ,
      algebraMap ℚ (F M) c = M.ofNat (p (i : M.N)) - M.ofNat (q (i : M.N)) := by
    obtain ⟨hp,hq⟩ := hb i (Nat.cast_le.mpr hi)
    obtain ⟨a,ha⟩ := M.exists_natCast_of_le (hp.trans hk.ge)
    obtain ⟨b,hb'⟩ := M.exists_natCast_of_le (hq.trans hk.ge)
    exact ⟨a - (b : ℚ), by rw [map_sub,map_natCast,map_natCast,ha,hb',M.ofNat_natCast,M.ofNat_natCast]⟩
  choose! c hc using get
  refine ⟨∑ i ∈ Finset.range (D+1), C (c i) * X^i, ?_, ?_⟩
  · intro h0
    have hcd := congrArg (fun f : ℚ[X] => f.coeff D) h0
    simp at hcd
    apply hne
    apply M.ofNat_injective (A := Cx)
    exact sub_eq_zero.mp ((hc D le_rfl).symm.trans (by rw [hcd,map_zero]))
  · rw [← Nat.cast_succ,l.eval_range] at he
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i hi
    rw [map_mul, aeval_C, map_pow, aeval_X, hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

lemma Laws.val_fin (l : Laws M) (z : M.ty Vec) (m s : ℕ) :
    value M z m s = ∑ i : Fin s, a M i.val * z i.val ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => a M (i : M.N) * z (i : M.N) ^ m)]
  induction s with
  | zero => rw [Nat.cast_zero,l.val0,Finset.sum_range_zero]
  | succ s ih => rw [Nat.cast_succ,l.valS,ih,Finset.sum_range_succ]; rfl

lemma Laws.char_fin (l : Laws M) (z : M.ty Vec) (p : M.ty Row) (s : ℕ) :
    character M z p s = ∏ i : Fin s, M.pow (z i.val) (p i.val) := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => M.pow (z (i : M.N)) (p (i : M.N)))]
  induction s with
  | zero => rw [Nat.cast_zero,l.char0,Finset.prod_range_zero]
  | succ s ih => rw [Nat.cast_succ,l.charS,ih,Finset.prod_range_succ]

lemma Laws.grad_fin (l : Laws M) (u : M.ty Vec) (A B : M.ty Rows) (i : M.N) (d : ℕ) :
    grad M u A B i d = ∑ j : Fin d, u j.val * (M.ofNat (A j.val i) - M.ofNat (B j.val i)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => u (j : M.N) *
    (M.ofNat (A (j : M.N) i) - M.ofNat (B (j : M.N) i)))]
  induction d with
  | zero => rw [Nat.cast_zero,l.grad0,Finset.sum_range_zero]
  | succ d ih => rw [Nat.cast_succ,l.gradS,ih,Finset.sum_range_succ]

def Packs (M : ManySortedModel Context) : Prop :=
  ∀ {d s : ℕ} (A : Fin d → Fin s → ℕ), ∃ p : M.ty Rows,
    ∀ (j : Fin d) (i : Fin s), p (j.val : M.N) (i.val : M.N) = (A j i : M.N)

def packs : Event Packs := by
  at_generic M =>
    intro d s A
    refine ⟨M.pack (M.pack (0 : M.N) (fun _ : Fin 0 => 0))
      (fun j => M.pack 0 (fun i => (A j i : M.N))), ?_⟩
    intro j i
    rw [here% (pack_apply Row), here% (pack_apply .nat)]

lemma external_critical (l : Laws M) (pack : Packs M) (crit : CriticalLaw M)
    {s : ℕ} (hs : len M = s) {d : ℕ} (A B : Fin d → Fin s → ℕ)
    (hr : ∀ j, ∏ i, w M i.val ^ A j i = ∏ i, w M i.val ^ B j i) :
    ∃ (z : Fin s → F M) (μ : Fin d → F M), (∀ i, z i * bar M (z i) = 1) ∧
      (∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i) ∧
      re M (∑ i, a M i.val * z i) < 0 ∧
      ∀ i, a M i.val * z i - bar M (a M i.val * z i) = ∑ j, μ j * ((A j i : F M) - B j i) := by
  obtain ⟨p,hp⟩ := pack A
  obtain ⟨q,hq⟩ := pack B
  have equations (z : M.ty Vec) (j : Fin d) :
      character M z (p j.val) (len M) = character M z (q j.val) (len M) ↔
        ∏ i, z i.val ^ A j i = ∏ i, z i.val ^ B j i := by
    rw [hs, l.char_fin, l.char_fin]
    simp only [hp, hq]; rfl
  have rel (j : M.N) (hj : j < (d : M.N)) :
      character M (w M) (p j) (len M) = character M (w M) (q j) (len M) := by
    obtain ⟨j,rfl⟩ := M.exists_natCast_of_le hj.le
    exact (equations _ ⟨j,Nat.cast_lt.mp hj⟩).mpr (hr _)
  obtain ⟨z,u,hz,hrel,hneg,hgrad⟩ := crit _ p q rel
  refine ⟨fun i => z i.val, fun j => u j.val, fun i => hz _ (hs ▸ Nat.cast_lt.mpr i.isLt),
    fun j => (equations z j).mp (hrel _ (Nat.cast_lt.mpr j.isLt)), ?_, ?_⟩
  · rw [hs, ← Nat.cast_one (R := M.N), l.val_fin] at hneg
    simpa only [pow_one] using hneg
  · intro i
    rw [hgrad _ (hs ▸ Nat.cast_lt.mpr i.isLt),l.grad_fin]
    simp only [hp, hq, M.ofNat_natCast]

end Positive.Orbit
