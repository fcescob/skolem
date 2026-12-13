module

public import Effective.Spec
public import Effective.Standard

public section
namespace Effective
open NonCancellation Primrec

theorem threshold_spec {u : ℕ → ℤ} {N P T : ℕ} (hp : 0 < P)
    (ctrl : ∀ r < P, (∀ m : ℕ, u (N + P * m + r) = 0) ∨
      ∀ m : ℕ, T < m → u (N + P * m + r) ≠ 0) :
    ZerosPeriodicFrom u P (N + P * (T + 1)) ∧
      ((∃ k ≤ N + P * (T + 1), u k = 0) ↔ ∃ k, u k = 0) := by
  have tail (k : ℕ) (hk : N + P * (T + 1) < k) :
      u k = 0 ↔ ∀ m : ℕ, u (N + P * m + (k - N) % P) = 0 := by
    have hn : N ≤ k := by omega
    have hm : T < (k - N) / P := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [Nat.succ_eq_add_one, Nat.mul_comm, Nat.le_sub_iff_add_le hn]
      omega
    have he : N + P * ((k - N) / P) + (k - N) % P = k := by
      rw [Nat.add_assoc, Nat.add_comm (_ * _), Nat.mod_add_div, Nat.add_sub_of_le hn]
    constructor
    · intro hz
      rcases ctrl _ (Nat.mod_lt (k - N) hp) with hall | hne
      · exact hall
      · exact False.elim (hne _ hm (he.symm ▸ hz))
    · intro hall
      exact he ▸ hall ((k - N) / P)
  constructor
  · intro k k' hk hk' hmod
    have he : (k - N) % P = (k' - N) % P := by
      apply Nat.ModEq.add_left_cancel' N
      rw [Nat.add_sub_of_le (by omega : N ≤ k), Nat.add_sub_of_le (by omega : N ≤ k')]
      exact hmod
    rw [tail k hk, tail k' hk', he]
  · refine ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, ?_⟩
    rintro ⟨k, hk⟩
    by_cases hb : k ≤ N + P * (T + 1)
    · exact ⟨k, hb, hk⟩
    have hr := Nat.mod_lt (k - N) hp
    refine ⟨N + (k - N) % P, by rw [Nat.mul_succ]; omega, ?_⟩
    simpa only [Nat.mul_zero, Nat.add_zero] using (tail k (Nat.lt_of_not_ge hb)).mp hk 0

private abbrev RecInput := List ℤ × List ℤ

-- The scans are primitive recursive in the pair (input, cutoff); the cutoff itself
-- need only be computable.
private theorem computable_scan {B : RecInput → ℕ} (hB : Computable B) :
    ComputablePred (fun p : RecInput => ∃ k ≤ B p, recSeqList p.1 p.2 k = 0) := by
  have h : PrimrecPred (fun q : RecInput × ℕ => ∃ k ≤ q.2, recSeqList q.1.1 q.1.2 k = 0) := by
    refine (primrec_isZero.exists_mem_list.comp (list_range.comp (succ.comp snd)) fst).of_eq ?_
    intro q
    simp only [List.mem_range, Nat.lt_succ_iff]
  obtain ⟨d, hd⟩ := h.computablePred
  exact ⟨fun p => d (p, B p), hd.comp (Computable.id.pair hB)⟩

private theorem primrec_zeroSet :
    Primrec₂ (fun (p : RecInput) b =>
      zeroSet (recSeqList p.1 p.2) (skolemPeriod p.1.length) b) := by
  have hP : Primrec (fun q : RecInput × ℕ => skolemPeriod q.1.1.length) :=
    primrec_skolemPeriod.comp (list_length.comp (fst.comp fst))
  have hlen : Primrec (fun q : RecInput × ℕ => q.2 + 1) := succ.comp snd
  have hblock := list_map (list_range.comp hP) (nat_add.comp₂ (hlen.comp₂ .left) .right)
  exact (primrec_isZero.listFilter.comp (list_range.comp hlen) fst).pair
    (list_map (primrec_isZero.listFilter.comp hblock fst)
      (Primrec₂.pair.comp₂ .right (hP.comp₂ .left)))

theorem decide_of_bound {b : ℕ → ℕ → ℕ} (hb : Computable₂ b) (bound : SkolemBound b) :
    ComputablePred standardSkolem ∧ StandardSkolemZeroSet := by
  let B (p : RecInput) := b p.1.length (inputHeight p)
  have hB : Computable B := hb.comp (list_length.comp fst).to_comp primrec_height.to_comp
  have spec (p : RecInput) :
      ((∃ k, recSeqList p.1 p.2 k = 0) → ∃ k ≤ B p, recSeqList p.1 p.2 k = 0) ∧
      ZerosPeriodicFrom (recSeqList p.1 p.2) (skolemPeriod p.1.length) (B p) := by
    have sol := (standardSolution_iff_eq_recSeqList p.1 p.2 _).mpr rfl
    refine (bound _ _ p.1.get _ sol.1 (fun i => le_height
      (List.mem_append_left _ (List.get_mem p.1 i))) ?_).2
    intro i
    rw [sol.2 i, List.getD_eq_getElem?_getD]
    by_cases hi : i.val < p.2.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact le_height (List.mem_append_right _ (List.getElem_mem hi))
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, abs_zero]
      exact Int.natCast_nonneg _
  refine ⟨(computable_scan hB).of_eq ?_, _, primrec_zeroSet.to_comp.comp .id hB, ?_⟩
  · intro p
    simp only [standardSkolem, standardSolution_iff_eq_recSeqList, exists_eq_left]
    exact ⟨fun ⟨k, _, hz⟩ => ⟨k, hz⟩, (spec p).1⟩
  · intro p u hu n
    rw [(standardSolution_iff_eq_recSeqList _ _ _).mp hu]
    exact zeroSet_spec (skolemPeriod_pos _) (spec p).2 n

end Effective
