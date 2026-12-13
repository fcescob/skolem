module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

/-!
The sequence is Mathlib's `LinearRecurrence.mkSol`. The moving window below
is used to prove primitive recursiveness and to bound the growth of the terms.
-/

@[expose] public section

namespace NonCancellation

set_option autoImplicit false

noncomputable def recSeq (N : ℕ) (c a : Fin N → ℤ) : ℕ → ℤ :=
  (LinearRecurrence.mk N c).mkSol a

noncomputable def recSeqList (c a : List ℤ) : ℕ → ℤ :=
  recSeq c.length c.get (fun i => a.getD i 0)

theorem recSeq_eq_of_solution {N : ℕ} {c : Fin N → ℤ} {u : ℕ → ℤ}
    (h : (LinearRecurrence.mk N c).IsSolution u) :
    recSeq N c (fun i => u i) = u :=
  ((LinearRecurrence.mk N c).eq_mk_of_is_sol_of_eq_init' h (fun _ => rfl)).symm

def recStep (N : ℕ) (c s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i, c i * s i

theorem recSeq_eq_iterate (N : ℕ) (c a : Fin N → ℤ) (k : ℕ) :
    recSeq N c a k = if h : 0 < N then (recStep N c)^[k] a ⟨0, h⟩ else 0 := by
  have sol (n : ℕ) : recSeq N c a (n + N) = ∑ i, c i * recSeq N c a (n + i.val) :=
    (LinearRecurrence.mk N c).is_sol_mkSol a n
  have window (n : ℕ) (i : Fin N) : (recStep N c)^[n] a i = recSeq N c a (n + i) := by
    induction n generalizing i with
    | zero =>
      rw [Function.iterate_zero_apply, Nat.zero_add]
      exact ((LinearRecurrence.mk N c).mkSol_eq_init a i).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', recStep]
      split_ifs with h
      · rw [ih]
        exact congrArg (recSeq N c a) (by dsimp; omega)
      · rw [show n.succ + i.val = n + N by omega, sol]
        simp only [ih]
  split_ifs with h
  · exact (window k ⟨0, h⟩).symm
  · have hn : N = 0 := by omega
    subst N
    simpa using sol k

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

/-- A first-zero bound and periodicity threshold for every Mathlib solution
with coefficients and initial terms bounded in absolute value by `M`. -/
def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c : Fin N → ℤ) (u : ℕ → ℤ), (LinearRecurrence.mk N c).IsSolution u →
    (∀ i, |c i| ≤ M) → (∀ i : Fin N, |u i| ≤ M) →
    0 < skolemPeriod N ∧ ((∃ n, u n = 0) → ∃ n ≤ B N M, u n = 0) ∧
    ZerosPeriodicFrom u (skolemPeriod N) (B N M)

theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N := Nat.factorial_pos _

variable {u : ℕ → ℤ} {N : ℕ}

section ComputablePeriod

open Primrec

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a)
    (const _) (nat_mul.comp₂ (snd.comp₂ .right) .left)).of_eq ?_
  intro a b
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ]; exact congrArg (· * a) ih

theorem primrec_factorial : Primrec Nat.factorial := by
  refine (nat_rec₁ 1 (nat_mul.comp₂ (succ.comp₂ .left) .right)).of_eq ?_
  intro a
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.factorial_succ]; exact congrArg (a.succ * ·) ih

theorem primrec_skolemPeriod : Primrec skolemPeriod := by
  have h : Primrec torsionBound :=
    primrec_pow.comp (nat_mul.comp (const 2) .id) (nat_add.comp .id (const 1))
  exact primrec_factorial.comp (h.comp primrec_factorial)

end ComputablePeriod

section ZeroSet

/-- Scan the prefix through `B`, then use the next complete period as progression starts. -/
def zeroSet (u : ℕ → ℤ) (P B : ℕ) : List ℕ × List (ℕ × ℕ) :=
  let zeros := fun (l : List ℕ) => l.filter (fun k => decide (u k = 0))
  (zeros (List.range (B + 1)),
    (zeros ((List.range P).map (fun i => B + 1 + i))).map (fun k => (k, P)))

theorem zeroSet_spec {P B : ℕ} (hp : 0 < P) (h : ZerosPeriodicFrom u P B) (k : ℕ) :
    u k = 0 ↔ k ∈ (zeroSet u P B).1 ∨ ∃ p ∈ (zeroSet u P B).2,
      ∃ t : ℕ, k = p.1 + p.2 * t := by
  simp only [zeroSet, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
  constructor
  · intro hk
    by_cases hB : k ≤ B
    · exact Or.inl ⟨by omega, hk⟩
    let r := (k - (B + 1)) % P
    have hr : r < P := Nat.mod_lt _ hp
    have hle : B + 1 + r ≤ k := by
      have : r ≤ k - (B + 1) := Nat.mod_le _ _
      omega
    have he : k % P = (B + 1 + r) % P := by
      change k ≡ B + 1 + r [MOD P]
      have hr' : k - (B + 1) ≡ r [MOD P] := (Nat.mod_mod _ _).symm
      simpa only [Nat.add_sub_of_le (by omega : B + 1 ≤ k)] using hr'.add_left (B + 1)
    exact Or.inr ⟨(B + 1 + r, P), ⟨_, ⟨⟨r, hr, rfl⟩, (h _ _ (by omega) (by omega) he).mp hk⟩,
      rfl⟩, (Nat.modEq_iff_exists_eq_add (n := P) hle).mp he.symm⟩
  · rintro (⟨_, hk⟩ | ⟨_, ⟨_, ⟨⟨i, _, rfl⟩, hz⟩, rfl⟩, t, rfl⟩)
    · exact hk
    · exact (h (B + 1 + i + P * t) (B + 1 + i) (by omega) (by omega) (by simp)).mpr hz

def inputHeight (p : List ℤ × List ℤ) : ℕ := ((p.1 ++ p.2).map Int.natAbs).sum

theorem le_height {z : ℤ} {l : List ℤ} (hz : z ∈ l) :
    |z| ≤ ((l.map Int.natAbs).sum : ℕ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_add_right _ _
    · exact (ih hz).trans (Nat.le_add_left _ _)

end ZeroSet

section ComputableRecurrence

open Primrec

-- Use the standard even/odd encoding of ℤ, via its positive and negative parts.
private theorem primrec_intSum : Primrec Equiv.intEquivNatSumNat := by
  apply encode_iff.1
  refine Primrec.encode.of_eq ?_
  rintro (n | n) <;> rfl

private theorem primrec_pos : Primrec Int.toNat := by
  refine (sumCasesOn primrec_intSum .right (.const 0)).of_eq ?_
  rintro (n | n) <;> rfl

private theorem primrec_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (sumCasesOn primrec_intSum (.const 0) (succ.comp₂ .right)).of_eq ?_
  rintro (n | n)
  · change 0 = (-(n : ℤ)).toNat
    omega
  · rfl

private theorem primrec_diff : Primrec₂ (fun m n : ℕ => (m : ℤ) - n) := by
  have hp : Primrec Int.ofNat := encode_iff.mp nat_double
  have hn : Primrec Int.negSucc := encode_iff.mp nat_double_succ
  refine (Primrec.ite (nat_le.comp snd fst) (hp.comp nat_sub)
    (hn.comp (pred.comp (nat_sub.comp snd fst)))).of_eq ?_
  rintro ⟨m, n⟩
  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.pred_eq_sub_one]
  split <;> omega

private theorem primrec_intAdd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_diff.comp₂ (nat_add.comp₂ (primrec_pos.comp₂ .left) (primrec_pos.comp₂ .right))
    (nat_add.comp₂ (primrec_neg.comp₂ .left) (primrec_neg.comp₂ .right))).of_eq ?_
  intro a b
  omega

private theorem primrec_intMul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_diff.comp₂
    (nat_add.comp₂ (nat_mul.comp₂ (primrec_pos.comp₂ .left) (primrec_pos.comp₂ .right))
      (nat_mul.comp₂ (primrec_neg.comp₂ .left) (primrec_neg.comp₂ .right)))
    (nat_add.comp₂ (nat_mul.comp₂ (primrec_pos.comp₂ .left) (primrec_neg.comp₂ .right))
      (nat_mul.comp₂ (primrec_neg.comp₂ .left) (primrec_pos.comp₂ .right)))).of_eq ?_
  intro a b
  simp only [Int.natCast_add, Int.natCast_mul]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg a, ← Int.toNat_sub_toNat_neg b]
  ring

private theorem primrec_intListSum : Primrec (fun l : List ℤ => l.sum) := by
  simp only [List.sum_eq_foldr]
  exact list_foldr .id (const 0) (primrec_intAdd.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

theorem primrec_height : Primrec inputHeight := by
  have hs : Primrec (fun l : List ℕ => l.sum) := by
    simp only [List.sum_eq_foldr]
    exact list_foldr .id (const 0) (nat_add.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))
  exact hs.comp (list_map list_append
    (((nat_add.comp primrec_pos primrec_neg).of_eq Int.toNat_add_toNat_neg_eq_natAbs).comp₂ .right))

-- The state type `Fin c.length → ℤ` varies with the input. Simulate it on
-- lists of exactly `c.length` entries, padding or truncating the initial list.
private def listDot (c s : List ℤ) : ℤ :=
  ((List.range c.length).map fun i => c.getD i 0 * s.getD i 0).sum

private def listStep (c s : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => if i + 1 < c.length then s.getD (i + 1) 0 else listDot c s

private def listInit (p : List ℤ × List ℤ) : List ℤ :=
  (List.range p.1.length).map fun i => p.2.getD i 0

private theorem map_range (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem getD_ofFn (s : Fin N → ℤ) (i : Fin N) : (List.ofFn s).getD i 0 = s i := by
  have hi : i.val < (List.ofFn s).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_ofFn]

private theorem listDot_ofFn (c : List ℤ) (s : Fin c.length → ℤ) :
    listDot c (List.ofFn s) = ∑ i, c.get i * s i := by
  rw [listDot, map_range, Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [getD_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
    Option.getD_some, List.get_eq_getElem]

private theorem listStep_ofFn (c : List ℤ) (s : Fin c.length → ℤ) :
    listStep c (List.ofFn s) = List.ofFn (recStep c.length c.get s) := by
  rw [listStep, map_range]
  congr 1
  funext i
  unfold recStep
  split_ifs with h
  · exact getD_ofFn s ⟨i.val + 1, h⟩
  · exact listDot_ofFn c s

private theorem list_simulation (p : List ℤ × List ℤ) (k : ℕ) :
    ((listStep p.1)^[k] (listInit p)).getD 0 0 = recSeqList p.1 p.2 k := by
  have hs : (listStep p.1)^[k] (listInit p) =
      List.ofFn ((recStep p.1.length p.1.get)^[k] (fun i => p.2.getD i 0)) := by
    induction k with
    | zero => exact map_range _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, listStep_ofFn]
  rw [hs, recSeqList, recSeq_eq_iterate]
  split_ifs with h
  · exact getD_ofFn _ ⟨0, h⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
      Option.getD_none]

private theorem primrec_listDot : Primrec₂ listDot :=
  primrec_intListSum.comp (list_map (list_range.comp (list_length.comp fst))
    (primrec_intMul.comp₂ ((list_getD 0).comp₂ (fst.comp₂ .left) .right)
      ((list_getD 0).comp₂ (snd.comp₂ .left) .right)))

private theorem primrec_listStep : Primrec₂ listStep :=
  list_map (list_range.comp (list_length.comp fst))
    (Primrec.ite (nat_lt.comp (succ.comp snd) (list_length.comp (fst.comp fst)))
      ((list_getD 0).comp (snd.comp fst) (succ.comp snd)) (primrec_listDot.comp (fst.comp fst)
        (snd.comp fst))).to₂

private theorem primrec_listInit : Primrec listInit :=
  list_map (list_range.comp (list_length.comp fst)) ((list_getD 0).comp₂ (snd.comp₂ .left) .right)

theorem primrec_recSeqList : Primrec₂ (fun (p : List ℤ × List ℤ) k => recSeqList p.1 p.2 k) := by
  have hs : Primrec₂ (fun (p : List ℤ × List ℤ) k => (listStep p.1)^[k] (listInit p)) :=
    nat_iterate snd (primrec_listInit.comp fst)
      (primrec_listStep.comp₂ (fst.comp₂ (fst.comp₂ .left)) .right)
  exact ((list_getD 0).comp₂ hs (.const 0)).of_eq list_simulation

theorem primrec_isZero :
    PrimrecRel (fun k (p : List ℤ × List ℤ) => recSeqList p.1 p.2 k = 0) :=
  Primrec.eq.comp₂ (primrec_recSeqList.comp₂ .right .left) (.const 0)

end ComputableRecurrence

end NonCancellation
