module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer
public import Effective.Spec
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness
public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian
import OAI.NumberTheory.Transcendence.Arith.Place.Product

@[expose] public section
noncomputable section

namespace Effective

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.ManySortedModel
  OAI.NumberTheory.EffectiveVojta.Transfer OAI.NumberTheory.Vojta.Geometry Module
  OAI.NumberTheory.Transcendence

/-- Rigidity at a specified place, for both exact and approximate cancellation. -/
def Rigid : Prop :=
  ∀ {C : Type 1} {M : ManySortedModel C} {F : Fam C}
    [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]
    {H : M.R} (_hdeg : ∃ n : ℕ, M.degree F ≤ n) (_jac : NumberFieldJacobianBound M F)
    (_hH : Unlimited H) (_hdisc : Little H (M.disc F))
    (v : M.Place F) (_hv : Little H v.step)
    (_atom : ∀ g : M.Cost F, 0 ≤ g → Minor H (M.mean g) → Minor H (g v))
    {s : ℕ} (x : Fin s → M.ty F) (_hs : 0 < s) (_hne : ∀ i, x i ≠ 0)
    (_hmod : ∀ i, Modest H (M.height (x i)))
    (_hhit : ∀ i, Little H (M.mean (M.hit (x i))))
    (_loss : (∑ i, x i) = 0 ∨ ∀ i, H ≤ M.logAbs (x i) v - M.logAbs (∑ j, x j) v),
    ∃ i j, i ≠ j ∧ Little H (M.height (x i / x j))

namespace Search

structure Context where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  k : ℕ
  s : ℕ
  x : Fin s → K
  H : ℝ
  v : Arith.Place K
  size_le : s ≤ k
  degree_le : finrank ℚ K ≤ k
  pos : 0 < s
  ne : ∀ i, x i ≠ 0
  loss : (∑ i, x i) = 0 ∨ ∀ i, H ≤ Real.log (v.abv (x i)) - Real.log (v.abv (∑ j, x j))
  height_le : ∀ i, Arith.height (x i) ≤ (k : ℝ) * H
  sep : ∀ i j, i ≠ j → H ≤ Arith.height (x i / x j)

attribute [instance] Context.field Context.nf

namespace Context

variable (c : Context)

def term (i : ℕ) : c.K := if h : i < c.s then c.x ⟨i, h⟩ else 0

def hits : ℝ := ∑ i, RealWorld.mean (RealWorld.hit (c.x i))

theorem hit_nonneg (i : Fin c.s) : 0 ≤ RealWorld.mean (RealWorld.hit (c.x i)) := by
  have hn : 0 ≤ RealWorld.hit (c.x i) := by
    intro v
    change 0 ≤ if RealWorld.logAbs (c.x i) v = 0 then 0 else ArithmeticJacobian.step v
    exact ite_nonneg le_rfl (ArithmeticJacobian.step_nonneg v)
  simpa [RealWorld.mean] using RealWorld.mean_mono hn

theorem cancellation :
    (∑ i ∈ Finset.range c.s, c.term i) = 0 ∨ ∀ i < c.s, c.H ≤
      Real.log (c.v.abv (c.term i)) - Real.log (c.v.abv (∑ j ∈ Finset.range c.s, c.term j)) := by
  have he : ∑ i ∈ Finset.range c.s, c.term i = ∑ j, c.x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [term]
  rw [he]
  exact c.loss.imp_right fun h i hi => by simpa [term,hi] using h ⟨i,hi⟩

theorem atom (g : RealWorld.Cost c.K) (hg : 0 ≤ g) :
    g c.v ≤ (finrank ℚ c.K : ℝ) * RealWorld.mean g := by
  have hD : 0 < (finrank ℚ c.K : ℝ) := by exact_mod_cast finrank_pos
  rw [← inv_mul_le_iff₀ hD]
  refine (mul_le_mul_of_nonneg_right c.v.inv_finrank_le_weight (hg c.v)).trans ?_
  unfold RealWorld.mean
  apply single_le_finsum c.v (f := fun w => w.weight * g w)
  · exact g.hasFiniteSupport.subset (fun w h hzero => h (mul_eq_zero_of_right _ hzero))
  · exact fun w => mul_nonneg w.weight_pos.le (hg w)

end Context

def Bad (c : Context) (i o : ℕ) : Prop :=
  i = c.k ∧ (o : ℝ) * (1 + Real.log |NumberField.discr c.K| / finrank ℚ c.K + c.hits +
    ArithmeticJacobian.step c.v) < c.H

abbrev fieldSort : Fam Context := ⟨tag% "Skolem.field", Context.K, fun _ => ⟨0⟩⟩

variable (M : ManySortedModel Context)

def bound := M.fn .nat (tag% "Skolem.bound") Context.k
def len := M.fn .nat (tag% "Skolem.len") Context.s
def scale := M.fn .real (tag% "Skolem.scale") Context.H
def hits := M.fn .real (tag% "Skolem.hits") Context.hits
def place : M.Place fieldSort := M.fn fieldSort.place (tag% "Skolem.place") Context.v

def term (i : M.N) : M.ty fieldSort :=
  M.fn (.nat ⟶ₛ fieldSort) (tag% "Skolem.term") Context.term i

def partialSum (n : M.N) : M.ty fieldSort :=
  M.fn (.nat ⟶ₛ fieldSort) (tag% "Skolem.sum")
    (fun c n => ∑ i ∈ Finset.range n, c.term i) n

def cost : M.R := 1 + M.disc fieldSort + hits M + (place M).step

/-- Only finite first-order laws are needed, independently of the size of the family. -/
structure Laws : Prop where
  size_le : len M ≤ bound M
  degree_le : M.degree fieldSort ≤ bound M
  pos : 0 < len M
  ne : ∀ i, i < len M → term M i ≠ 0
  height_le : ∀ i, i < len M → M.height (term M i) ≤ M.ofNat (bound M) * scale M
  sep : ∀ i j, i < len M → j < len M → i ≠ j → scale M ≤ M.height (term M i / term M j)
  hits_nonneg : 0 ≤ hits M
  hit_le : ∀ i, i < len M → M.mean (M.hit (term M i)) ≤ hits M
  start : partialSum M 0 = 0
  step : ∀ i, partialSum M (i + 1) = partialSum M i + term M i
  atom : ∀ g : M.Cost fieldSort, 0 ≤ g → g (place M) ≤ M.ofNat (M.degree fieldSort) * M.mean g
  loss : partialSum M (len M) = 0 ∨ ∀ i, i < len M → scale M ≤
    M.log ((place M).value (term M i)) - M.log ((place M).value (partialSum M (len M)))
  bad : ∀ i o : M.N,
    M.fn (.quote ℕ ⟶ₛ .quote ℕ ⟶ₛ .prop) (tag% "Shadow.Bad") Bad i o ↔
      i = bound M ∧ M.ofNat o * cost M < scale M

def laws : Event Laws := by
  at_generic M =>
    constructor <;> transfer <;> intro c
    · exact c.size_le
    · exact c.degree_le
    · exact c.pos
    · intro i hi
      simpa [Context.term, hi] using c.ne ⟨i, hi⟩
    · intro i hi
      simpa [Context.term, hi] using c.height_le ⟨i, hi⟩
    · intro i j hi hj hij
      simpa [Context.term, hi, hj] using
        c.sep ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))
    · exact Finset.sum_nonneg fun i _ => c.hit_nonneg i
    · intro i hi
      simpa [Context.term, hi, Context.hits] using
        Finset.single_le_sum (fun j _ => c.hit_nonneg j) (Finset.mem_univ (⟨i, hi⟩ : Fin c.s))
    · exact Finset.sum_range_zero c.term
    · exact Finset.sum_range_succ c.term
    · exact c.atom
    · exact c.cancellation
    · exact fun _ _ => Iff.rfl

variable {M} [M.Basic] [M.NumberFieldTheory fieldSort]

lemma Laws.sum_terms (l : Laws M) (s : ℕ) :
    ∑ i ∈ Finset.range s, term M i = partialSum M s := by
  induction s with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, l.start]
  | succ s ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, l.step]

lemma Laws.one_le_cost (l : Laws M) : 1 ≤ cost M :=
  le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right M.disc_nonneg) l.hits_nonneg)
    (place M).step_nonneg

lemma Laws.exclude (l : Laws M) (jac : NumberFieldJacobianBound M fieldSort)
    (rigid : Rigid) (k : ℕ) (hk : (k : M.N) = bound M)
    (fails : ∀ o : ℕ, (o : M.R) * cost M < scale M) : False := by
  have hu : Unlimited (scale M) := fun n =>
    (le_mul_of_one_le_right (Nat.cast_nonneg n) l.one_le_cost).trans_lt (fails n)
  have low : Minor (scale M) (cost M) := fun n => (fails n).le
  have hlo : Minor (scale M) (1 + M.disc fieldSort + hits M) :=
    low.of_le (le_add_of_nonneg_right (place M).step_nonneg)
  have hd : Little (scale M) (M.disc fieldSort) :=
    (hlo.of_le (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one)
      l.hits_nonneg)).little M.disc_nonneg
  have hh : Little (scale M) (hits M) :=
    (hlo.of_le (le_add_of_nonneg_left (add_nonneg zero_le_one M.disc_nonneg))).little l.hits_nonneg
  have hv : Little (scale M) (place M).step :=
    (low.of_le (le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one M.disc_nonneg)
      l.hits_nonneg))).little (place M).step_nonneg
  have hdeg := l.degree_le.trans hk.ge
  have atom (g : M.Cost fieldSort) (hg : 0 ≤ g) (ht : Minor (scale M) (M.mean g)) :
      Minor (scale M) (g (place M)) := by
    have hlim : Limited (M.ofNat (M.degree fieldSort) : M.R) := by
      obtain ⟨n,he⟩ := M.exists_natCast_of_le hdeg
      rw [he,M.ofNat_natCast]
      exact Limited.natCast _
    exact (hlim.mul_minor (M.ofNat_nonneg _) ht).of_le (l.atom g hg)
  obtain ⟨s, hs⟩ := M.exists_natCast_of_le (l.size_le.trans hk.ge)
  have spos : 0 < s := Nat.cast_pos.mp (hs ▸ l.pos : 0 < (s : M.N))
  let x (i : Fin s) := term M i.val
  have hi (i : Fin s) : (i.val : M.N) < len M := by rw [hs]; exact Nat.cast_lt.mpr i.isLt
  have hmod (i : Fin s) : Modest (scale M) (M.height (x i)) := by
    refine ⟨k, ?_⟩
    rw [abs_of_nonneg (M.height_nonneg _), ← M.ofNat_natCast, hk]
    exact l.height_le _ (hi i)
  have hsum : ∑ i, x i = partialSum M (len M) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => term M i), l.sum_terms, ← hs]
  have hloss : (∑ i, x i) = 0 ∨ ∀ i, scale M ≤
      M.logAbs (x i) (place M) - M.logAbs (∑ j, x j) (place M) := by
    rw [hsum]
    exact l.loss.imp_right fun h i => by
      rw [M.logAbs_apply (x i) (place M), M.logAbs_apply (partialSum M (len M)) (place M)]
      exact h _ (hi i)
  obtain ⟨i, j, hij, small⟩ := rigid ⟨k, hdeg⟩ jac hu hd (place M) hv atom x spos
    (fun i => l.ne _ (hi i)) hmod
    (fun i => hh.of_le (M.mean_nonneg (M.hit_nonneg (x i))) (l.hit_le _ (hi i))) hloss
  have large := l.sep _ _ (hi i) (hi j) (fun e => hij (Fin.ext (Nat.cast_injective e)))
  exact large.not_gt (by simpa using small.minor.lt hu.pos 1)

def Ready (M : ManySortedModel Context) : Prop := ∀ k : ℕ,
  (¬∀ o, M.test Bad k o) ∧
  ∀ a b : ℕ, a ≤ b → M.test Bad k b → M.test Bad k a

def ready (h : ArithmeticEvent.{1}) (rigid : Rigid) : Event Ready := by
  at_generic M =>
    have := here% (basic Context)
    have := here% (nf fieldSort)
    have jac := (here% (h Context fieldSort)).1
    have l := here% laws
    have q := here% quote_nat
    intro k
    have spec (o : ℕ) : M.test Bad k o ↔
        (k : M.N) = bound M ∧ (o : M.R) * cost M < scale M := by
      rw [test, q, q, l.bad, M.ofNat_natCast]
    constructor
    · intro bad
      exact l.exclude jac rigid k ((spec 0).mp (bad 0)).1 fun o => ((spec o).mp (bad o)).2
    · intro a b hab hb
      obtain ⟨hk, hlt⟩ := (spec b).mp hb
      exact (spec a).mpr ⟨hk, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab)
        (zero_le_one.trans l.one_le_cost)).trans_lt hlt⟩

end Search

def request (h : ArithmeticEvent.{1}) (rigid : Rigid) :
    Request (fun _ : ℕ => True) Search.Bad where
  U := Search.Ready
  evt := Search.ready h rigid
  ready := by
    intro k _
    refine ⟨Set.univ, fun M u bad => (u k).1 (fun o => bad o trivial), ?_⟩
    intro a _ b _
    exact ⟨max a b, trivial, fun M u hb =>
      ⟨(u k).2 a _ (le_max_left _ _) hb, (u k).2 b _ (le_max_right _ _) hb⟩⟩

theorem effective_bound (h : ArithmeticEvent.{1}) (rigid : Rigid)
    (dict : Traceable (request h rigid).trail) :
    ∃ B : ℕ → ℕ, Computable B ∧ LocalBound B := by
  let r := request h rigid
  have total (k : ℕ) : ∃ o : ℕ, o ∈ r.cfg.solve k :=
    Part.dom_iff_mem.mp (r.halts k trivial)
  choose B hB using total
  refine ⟨B, r.cfg.solve_partrec.of_eq_tot hB, ?_⟩
  intro k K _ _ s x H v _ hsk hdeg hs hne hloss hht hsep
  let c : Search.Context := ⟨K, k, s, x, H, v, hsk, hdeg, hs, hne, hloss, hht, hsep⟩
  exact le_of_not_gt fun hlt => r.sound dict k (B k) (hB k) c ⟨rfl, hlt⟩

end Effective
