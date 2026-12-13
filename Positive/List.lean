module

public import Positive.Defs

@[expose] public section
noncomputable section
namespace Positive

open NonCancellation Primrec

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  (LinearRecurrence.mk k a).IsSolution u ∧
    (LinearRecurrence.mk k (fun i => (a i : ℚ))).charPoly.Separable ∧
    (LinearRecurrence.mk k (fun i => (a i : ℚ))).charPoly.coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def positivityDecision : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧
    ∀ a init : List ℤ, init.length = a.length →
      (LinearRecurrence.mk a.length (fun i => (a.get i : ℚ))).charPoly.Separable →
      (LinearRecurrence.mk a.length (fun i => (a.get i : ℚ))).charPoly.coeff 0 ≠ 0 →
      ∀ u : ℕ → ℤ, Effective.StandardSolution a init u →
        (f (a, init) = true ↔ ∀ m, 0 ≤ u m)

private theorem primrec_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have he : Primrec Equiv.intEquivNatSumNat := by
    apply Primrec.encode_iff.mp
    refine Primrec.encode.of_eq ?_
    rintro (n | n) <;> rfl
  refine ⟨inferInstance, (sumCasesOn he (.const true) (.const false)).of_eq ?_⟩
  rintro (n | n)
  · exact (decide_eq_true (Int.natCast_nonneg n)).symm
  · exact (decide_eq_false (not_le.mpr (Int.negSucc_lt_zero n))).symm

private abbrev RecInput := List ℤ × List ℤ

private theorem computable_prefix {B : RecInput → ℕ} (hB : Computable B) :
    ComputablePred (fun p : RecInput => ∀ m ≤ B p, 0 ≤ recSeqList p.1 p.2 m) := by
  have hr : PrimrecRel (fun m (p : RecInput) => 0 ≤ recSeqList p.1 p.2 m) :=
    primrec_nonneg.comp (primrec_recSeqList.comp snd fst)
  have hs : PrimrecPred (fun q : RecInput × ℕ => ∀ m ≤ q.2, 0 ≤ recSeqList q.1.1 q.1.2 m) := by
    refine (hr.forall_mem_list.comp (list_range.comp (succ.comp snd)) fst).of_eq ?_
    intro q
    simp only [List.mem_range, Nat.lt_succ_iff]
  obtain ⟨d, hd⟩ := hs.computablePred
  exact ⟨fun p => d (p, B p), hd.comp (Computable.id.pair hB)⟩

theorem decide_of_finite {T : ℕ → ℕ → ℕ} (ht : Computable₂ T) (h : PositivityFiniteWith T) :
    positivityDecision := by
  let B (p : RecInput) := T p.1.length (inputHeight p)
  have hB : Computable B := ht.comp (list_length.comp fst).to_comp primrec_height.to_comp
  obtain ⟨d, hd⟩ := computable_prefix hB
  refine ⟨_, hd, ?_⟩
  intro a init hlen hsep hcoeff u hu
  have hs : IsSimpleRecurrence a.length (inputHeight (a, init)) a.get u := by
    refine ⟨hu.1, hsep, hcoeff, fun i => le_height (List.mem_append_left _ (List.get_mem a i)), ?_⟩
    intro i hi
    have hi' : i < init.length := hlen.symm ▸ hi
    rw [show u i = init.getD i 0 from hu.2 ⟨i, hi⟩,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact le_height (List.mem_append_right _ (List.getElem_mem hi'))
  simp only [decide_eq_true_iff, ← (Effective.standardSolution_iff_eq_recSeqList a init _).mp hu]
  exact ⟨h _ _ _ _ hs, fun hall m _ => hall m⟩

end Positive
