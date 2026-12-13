module

public import Effective.Spec
import OAI.NumberTheory.ABC.DiscriminantBound
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

public section
noncomputable section
namespace Effective

open Module OAI.NumberTheory.Transcendence.Arith

/-- The spans of integral elements of height at most `i * k` grow strictly
until they contain the field: a stationary step gives stability under each
of the generators. This does not require a bound on their number. -/
private theorem span_small_integers {k : ℕ} {u : ℕ → ℤ} (e : RawExpansion k u) :
    Submodule.span ℚ {x : e.K | IsIntegral ℤ x ∧ height x ≤ (k : ℝ) * k} = ⊤ := by
  let S (i : ℕ) := {x : e.K | IsIntegral ℤ x ∧ height x ≤ (i : ℝ) * k}
  let V (i : ℕ) := Submodule.span ℚ (S i)
  have mono : Monotone V := by
    intro i j hij
    exact Submodule.span_mono fun x hx => ⟨hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity))⟩
  have stop : ∃ i ≤ k, V (i + 1) ≤ V i := by
    by_contra hn
    have growth (i : ℕ) (hi : i ≤ k + 1) : i ≤ finrank ℚ (V i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : V i < V (i + 1) :=
          lt_of_le_not_ge (mono (Nat.le_succ i)) (fun h => hn ⟨i, Nat.le_of_succ_le_succ hi, h⟩)
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) (Submodule.finrank_lt_finrank_of_lt hlt)
    exact Nat.not_succ_le_self k ((growth _ le_rfl).trans ((V _).finrank_le.trans e.degree))
  obtain ⟨i, hi, hstop⟩ := stop
  have stable (x : e.K) (hx : x ∈ Algebra.adjoin ℚ (e.gens : Set e.K)) :
      ∀ y ∈ V i, x * y ∈ V i := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have h : V i ≤ (V (i + 1)).comap (LinearMap.mul ℚ e.K x) := by
        apply Submodule.span_le.mpr
        intro y hy
        change x * y ∈ Submodule.span ℚ (S (i + 1))
        refine Submodule.subset_span ⟨(e.integral x hx).mul hy.1, ?_⟩
        exact (height_mul_le x y).trans ((add_le_add (e.genHeight x hx) hy.2).trans_eq
          (by push_cast; ring))
      exact fun _ hy => hstop (h hy)
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact (V i).smul_mem r hy
    | add x y _ _ hx hy =>
      intro z hz
      rw [add_mul]
      exact (V i).add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy _ hz)
  have h1 : (1 : e.K) ∈ V i :=
    Submodule.subset_span ⟨isIntegral_one, by rw [height_one]; positivity⟩
  rw [IntermediateField.adjoin_eq_top_iff.mp e.generates] at stable
  apply top_unique
  intro x _
  exact mono hi (by simpa only [mul_one] using stable x (by simp) 1 h1)

open Primrec in
theorem disc_bound : ∃ D : ℕ → ℕ, Computable D ∧
    ∀ {k : ℕ} {u : ℕ → ℤ} (e : RawExpansion k u),
      Real.log |(NumberField.discr e.K : ℝ)| / finrank ℚ e.K ≤ (D k : ℝ) := by
  refine ⟨fun k => 2 * k + 2 * (k * (k * k)), ?_, ?_⟩
  · exact (nat_add.comp (nat_mul.comp (.const 2) .id)
      (nat_mul.comp (.const 2) (nat_mul.comp .id (nat_mul.comp .id .id)))).to_comp
  intro k u e
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {x : e.K | IsIntegral ℤ x ∧ height x ≤ (k : ℝ) * k}
  rw [span_small_integers e, finrank_top] at hb
  obtain ⟨f, hf, hspan, hli⟩ := hb
  let b := Basis.mk hli hspan.ge
  have hint (i) : IsIntegral ℤ (b i) := by
    rw [show b = Basis.mk hli hspan.ge from rfl, Basis.mk_apply]
    exact (hf i).1
  have hhouse (i) (v : NumberField.InfinitePlace e.K) :
      v (b i) ≤ Real.exp ((k : ℝ) * (k * k)) := by
    rw [show b = Basis.mk hli hspan.ge from rfl, Basis.mk_apply, ← v.norm_embedding_eq]
    refine (norm_map_le v.embedding (f i)).trans (Real.exp_le_exp.mpr ?_)
    have hd : (minpoly ℚ (f i)).natDegree ≤ k := (minpoly.natDegree_le (f i)).trans e.degree
    exact mul_le_mul (by exact_mod_cast hd) (hf i).2 (height_nonneg _) (by positivity)
  refine (OAI.NumberTheory.ABC.logRootDiscriminant_le_of_basis b hint hhouse).trans ?_
  push_cast
  have hd : (finrank ℚ e.K : ℝ) ≤ k := by exact_mod_cast e.degree
  gcongr
  exact (Real.log_le_self (by positivity)).trans hd

end Effective
