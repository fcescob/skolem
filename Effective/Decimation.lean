module

public import Effective.Spectrum

public section
noncomputable section
namespace Effective
open NonCancellation Polynomial

private theorem recSeq_solution {N : ℕ} (c u : Fin N → ℤ) (K : Type) [Field K] :
    (system c K).IsSolution (fun n => (recSeq N c u n : K)) := by
  intro n
  change (recSeq N c u (n + N) : K) =
    ∑ i : Fin N, (c i : K) * (recSeq N c u (n + i.val) : K)
  have h : recSeq N c u (n + N) = ∑ i, c i * recSeq N c u (n + i.val) :=
    (LinearRecurrence.mk N c).is_sol_mkSol u n
  rw [h, Int.cast_sum]
  simp only [Int.cast_mul]

/-- Group equal bases before removing coefficients that cancel identically. -/
private theorem collect_terms {K : Type} [Field K] {N d : ℕ} (S : Finset K) (g : K → K)
    (P : K → K[X]) (hS : S.card ≤ N) (hP : ∀ z ∈ S, (P z).natDegree ≤ d) :
    ∃ (s : ℕ) (b : Fin s → K) (Q : Fin s → K[X]), s ≤ N ∧ Function.Injective b ∧
      (∀ i, ∃ z ∈ S, b i = g z) ∧ (∀ i, Q i ≠ 0) ∧ (∀ i, (Q i).natDegree ≤ d) ∧
      ∀ m : ℕ, (∑ z ∈ S, (P z).eval (m : K) * g z ^ m) =
        ∑ i, (Q i).eval (m : K) * b i ^ m := by
  classical
  let R (a : K) := ∑ z ∈ S with g z = a, P z
  let T := (S.image g).filter fun a => R a ≠ 0
  let e := T.equivFin.symm
  refine ⟨T.card, fun i => (e i).val, fun i => R (e i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hS)
  · exact Subtype.val_injective.comp e.injective
  · intro i
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (e i).property).1
    exact ⟨z, hz, he.symm⟩
  · exact fun i => (Finset.mem_filter.mp (e i).property).2
  · intro i
    exact natDegree_sum_le_of_forall_le _ P fun z hz => hP z (Finset.mem_filter.mp hz).1
  · intro m
    let F (a : K) := (R a).eval (m : K) * a ^ m
    calc
      _ = ∑ a ∈ S.image g, F a := by
        symm
        refine Finset.sum_image' _ fun z _ => ?_
        dsimp only [F, R]
        rw [eval_finsetSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      _ = ∑ a ∈ T, F a := by
        symm
        refine Finset.sum_filter_of_ne fun a _ ha h => ha ?_
        simp [F, h]
      _ = ∑ a : T, F a := (Finset.sum_coe_sort T F).symm
      _ = _ := Fintype.sum_equiv e.symm _ _ fun a => by simp [F]

theorem Spectrum.multiplicity_le {N M : ℕ} {c : Fin N → ℤ} (E : Spectrum c M) (z : E.K) :
    (system c E.K).charPoly.rootMultiplicity z ≤ N := by
  classical
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans_eq
    (natDegree_eq_of_degree_eq_some (system c E.K).charPoly_degree_eq_order))

/-- Decimation and collecting equal bases preserve the multiplicity-derived degree bound. -/
theorem class_expansion_of_multiplicity {N M d : ℕ} (c u : Fin N → ℤ) (E : Spectrum c M)
    (r : ℕ) (hm : ∀ z : E.K, (system c E.K).charPoly.rootMultiplicity z ≤ d + 1) :
    ∃ (s : ℕ) (b : Fin s → E.K) (Q : Fin s → Polynomial E.K), s ≤ N ∧
      (∀ i, b i ≠ 0) ∧ Function.Injective b ∧
      (∀ i, ∃ z ∈ (system c E.K).charPoly.roots, b i = z ^ skolemPeriod N) ∧
      (∀ i, Q i ≠ 0) ∧ (∀ i, (Q i).natDegree ≤ d) ∧
      ∀ m : ℕ, (recSeq N c u (N + skolemPeriod N * m + r) : E.K) =
        ∑ i, (Q i).eval (m : E.K) * b i ^ m := by
  classical
  obtain ⟨P, hP, hform⟩ :=
    (LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      _ E.split).mp (recSeq_solution c u E.K)
  have hcard : (system c E.K).charPoly.roots.card ≤ N :=
    (card_roots' _).trans_eq (natDegree_eq_of_degree_eq_some (system c E.K).charPoly_degree_eq_order)
  let S := (system c E.K).charPoly.roots.toFinset.erase 0
  have hS : S.card ≤ N := Finset.card_erase_le.trans (Multiset.toFinset_card_le _ |>.trans hcard)
  let A : E.K[X] := C ((N + r : ℕ) : E.K) + C (skolemPeriod N : E.K) * X
  have hA : A.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  let D (z : E.K) := (P z).comp A * C (z ^ (N + r))
  have hD (z : E.K) (hz : z ∈ S) : (D z).natDegree ≤ d := by
    obtain ⟨hne, hroot⟩ := Finset.mem_erase.mp hz
    have hp := hP z (Multiset.mem_toFinset.mp hroot) hne
    have hdeg : (P z).natDegree ≤ d := by
      by_cases h : P z = 0
      · simp [h]
      exact Nat.le_of_lt_succ (((natDegree_lt_iff_degree_lt h).mpr hp).trans_le (hm z))
    exact (natDegree_mul_C_le _ _).trans (natDegree_comp_le.trans
      ((Nat.mul_le_mul hdeg hA).trans_eq (Nat.mul_one d)))
  obtain ⟨s, b, Q, hs, hinj, hb, hQ, hdeg, heq⟩ :=
    collect_terms S (fun z => z ^ skolemPeriod N) D hS hD
  refine ⟨s, b, Q, hs, ?_, hinj, ?_, hQ, hdeg, ?_⟩
  · intro i
    obtain ⟨z, hz, he⟩ := hb i
    rw [he]
    exact pow_ne_zero _ (Finset.mem_erase.mp hz).1
  · intro i
    obtain ⟨z, hz, he⟩ := hb i
    exact ⟨z, Multiset.mem_toFinset.mp (Finset.mem_erase.mp hz).2, he⟩
  · intro m
    rw [hform _ ((E.multiplicity_le 0).trans (by omega)), ← heq m]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Nat.add_right_comm N, pow_add, pow_mul]
    simp only [D, A, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add, Nat.cast_mul,
      mul_assoc]

end Effective
