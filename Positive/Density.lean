module

public import Positive.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UrysohnsLemma

public section
noncomputable section
namespace Positive
open Filter Metric Set Submodule
open scoped ComplexConjugate

namespace Orbit

variable {s : ℕ}

private def character (m : Fin s → ℤ) : C(Fin s → Circle, ℂ) where
  toFun x := ((∏ i, x i ^ m i : Circle) : ℂ)
  continuous_toFun := by
    have hc : Continuous fun x : Fin s → Circle ↦ ∏ i, x i ^ m i :=
      continuous_finsetProd _ fun i _ ↦ (continuous_zpow (m i)).comp (continuous_apply i)
    exact continuous_subtype_val.comp hc

private theorem character_mul (m : Fin s → ℤ) (x y : Fin s → Circle) :
    character m (x * y) = character m x * character m y := by
  simp only [character, ContinuousMap.coe_mk, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib,
    Circle.coe_mul]

private theorem character_add (m n : Fin s → ℤ) (x : Fin s → Circle) :
    character (m + n) x = character m x * character n x := by
  simp only [character, ContinuousMap.coe_mk, Pi.add_apply, zpow_add, Finset.prod_mul_distrib,
    Circle.coe_mul]

private theorem character_zero : character (0 : Fin s → ℤ) = 1 := by
  ext1 x
  simp [character]

private theorem character_single (i : Fin s) (x : Fin s → Circle) :
    character (Pi.single i 1) x = (x i : ℂ) := by
  change ((∏ j, x j ^ ((Pi.single i 1 : Fin s → ℤ) j) : Circle) : ℂ) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private def lattice (x : Fin s → Circle) : Submodule ℤ (Fin s → ℤ) where
  carrier := {m | character m x = 1}
  zero_mem' := by simp [character_zero]
  add_mem' {m n} hm hn := by
    change character m x = 1 at hm
    change character n x = 1 at hn
    change character (m + n) x = 1
    rw [character_add, hm, hn, mul_one]
  smul_mem' k m hm := by
    change character m x = 1 at hm
    change character (k • m) x = 1
    have e : character (k • m) x = character m x ^ k := by
      simp only [character, ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul, zpow_mul',
        Finset.prod_zpow, Circle.coe_zpow]
    rw [e, hm, one_zpow]

private theorem mem_lattice (x : Fin s → Circle) (m : Fin s → ℤ) :
    m ∈ lattice x ↔ ∏ i, (x i : ℂ) ^ (m i).toNat = ∏ i, (x i : ℂ) ^ (-m i).toNat := by
  have split : (∏ i, x i ^ m i) = (∏ i, x i ^ (m i).toNat) / ∏ i, x i ^ (-m i).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast_sub_natCast]
    congr 1
    omega
  change ((∏ i, x i ^ m i : Circle) : ℂ) = 1 ↔ _
  rw [Circle.coe_eq_one, split, div_eq_one, ← Circle.coe_inj]
  change Circle.coeHom (∏ i, x i ^ (m i).toNat) = Circle.coeHom (∏ i, x i ^ (-m i).toNat) ↔ _
  simp only [map_prod, map_pow]
  rfl

private def trig (s : ℕ) : StarSubalgebra ℂ C(Fin s → Circle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range character)
  star_mem' := by
    change Algebra.adjoin ℂ (range character) ≤ star (Algebra.adjoin ℂ (range character))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨m, rfl⟩
    refine Algebra.subset_adjoin ⟨-m, ?_⟩
    ext1 x
    simp only [character, ContinuousMap.coe_mk, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib,
      Circle.coe_inv_eq_conj, ContinuousMap.star_apply, starRingEnd_apply]

set_option backward.isDefEq.respectTransparency.types false in
private theorem character_dense :
    (span ℂ (range (character (s := s)))).topologicalClosure = ⊤ := by
  have hs : (trig s).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine ⟨_, ⟨character (Pi.single i 1), Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    rw [character_single, character_single]
    exact fun h ↦ hi (Circle.ext h)
  have he : (trig s).toSubalgebra.toSubmodule = span ℂ (range character) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun f ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, character_zero⟩ ?_)
      subset_span
    rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, ContinuousMap.ext (character_add m n)⟩
  rw [← he]
  exact congrArg (fun A : StarSubalgebra ℂ C(Fin s → Circle, ℂ) ↦ A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

/-- On trigonometric polynomials, translation by `z` minus the identity factors through
translation by `w` minus the identity: each nonconstant frequency can be divided separately. -/
private theorem coboundary {w z : Fin s → Circle} (hz : lattice w ≤ lattice z)
    {f : C(Fin s → Circle, ℂ)} (hf : f ∈ span ℂ (range character)) :
    ∃ g : C(Fin s → Circle, ℂ), ∀ x, f (z * x) - f x = g (w * x) - g x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, rfl⟩ := hf
    by_cases h : character m w = 1
    · have h' : character m z = 1 := hz (show m ∈ lattice w from h)
      exact ⟨0, fun x ↦ by simp [character_mul, h']⟩
    · refine ⟨((character m z - 1) / (character m w - 1)) • character m, fun x ↦ ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, character_mul, ← mul_sub]
      rw [← sub_one_mul (character m w), ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr h),
        sub_one_mul]
  | zero => exact ⟨0, fun _ ↦ rfl⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨g₁, h₁⟩ := ih₁
    obtain ⟨g₂, h₂⟩ := ih₂
    refine ⟨g₁ + g₂, fun x ↦ ?_⟩
    simp only [ContinuousMap.add_apply]
    rw [add_sub_add_comm, h₁, h₂, add_sub_add_comm]
  | smul a f _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨a • g, fun x ↦ by simp only [ContinuousMap.smul_apply, ← smul_sub, hg]⟩

/-- The characters trivial at `w` cut out exactly its closed orbit. A function separating
that orbit from a disjoint translate would contradict maximality of the coboundary potential. -/
private theorem cluster {w z : Fin s → Circle} (hz : lattice w ≤ lattice z) :
    MapClusterPt z atTop (w ^ · : ℕ → Fin s → Circle) := by
  rw [mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers]
  let H := (Subgroup.zpowers w).topologicalClosure
  have hw : w ∈ H := (Subgroup.zpowers w).le_topologicalClosure (Subgroup.mem_zpowers w)
  have hc : IsClosed (H : Set (Fin s → Circle)) := (Subgroup.zpowers w).isClosed_topologicalClosure
  let E := {p : C(Fin s → Circle, ℂ) × (Fin s → Circle) |
    p.2 ∈ H ∧ (p.1 (z * p.2)).re ≤ (p.1 p.2).re}
  have hE : IsClosed E := by
    refine (hc.preimage continuous_snd).inter ?_
    exact isClosed_le (Complex.continuous_re.comp
      (continuous_fst.eval (continuous_const.mul continuous_snd)))
      (Complex.continuous_re.comp continuous_eval)
  have every (f : C(Fin s → Circle, ℂ)) : f ∈ Prod.fst '' E := by
    have hf : f ∈ (span ℂ (range character)).topologicalClosure := by
      rw [character_dense]
      exact mem_top
    refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace E hE) hf
    intro p hp
    obtain ⟨g, hg⟩ := coboundary hz hp
    obtain ⟨x, hx, hmax⟩ := hc.isCompact.exists_isMaxOn ⟨w, hw⟩
      (Complex.continuous_re.comp g.continuous).continuousOn
    refine ⟨(p, x), ⟨hx, ?_⟩, rfl⟩
    change (p (z * x)).re ≤ (p x).re
    rw [← sub_nonpos, ← Complex.sub_re, hg, Complex.sub_re, sub_nonpos]
    exact hmax (H.mul_mem hw hx)
  by_contra hn
  have hd : Disjoint (H : Set _) ((z * ·) '' (H : Set _)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact hn (by simpa using H.div_mem hx hy)
  obtain ⟨u, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed hc
    (hc.isCompact.image (continuous_const.mul continuous_id)).isClosed hd
  let F : C(Fin s → Circle, ℂ) := ⟨fun x ↦ u x, by fun_prop⟩
  obtain ⟨⟨f, x⟩, ⟨hx, hfx⟩, hf⟩ := every F
  change f = F at hf
  subst f
  have hu0 : u x = 0 := h0 hx
  have hu1 : u (z * x) = 1 := h1 ⟨x, hx, rfl⟩
  change (u (z * x) : ℂ).re ≤ (u x : ℂ).re at hfx
  rw [Complex.ofReal_re, Complex.ofReal_re, hu0, hu1] at hfx
  exact one_pos.not_ge hfx

end Orbit

open Orbit in
/-- Tail nonnegativity extends to the compact torus cut out by finitely many relations. -/
theorem orbit_relations {s : ℕ} (a w : Fin s → ℂ) (hw : ∀ i, ‖w i‖ = 1) (t : ℕ)
    (h : ∀ n ≥ t, 0 ≤ (∑ i, a i * w i ^ n).re) :
    ∃ (d : ℕ) (A B : Fin d → Fin s → ℕ),
      (∀ j, ∏ i, w i ^ A j i = ∏ i, w i ^ B j i) ∧
      ∀ z : Fin s → ℂ, (∀ i, ‖z i‖ = 1) →
        (∀ j, ∏ i, z i ^ A j i = ∏ i, z i ^ B j i) → 0 ≤ (∑ i, a i * z i).re := by
  let W : Fin s → Circle := fun i ↦ ⟨w i, mem_sphere_zero_iff_norm.mpr (hw i)⟩
  obtain ⟨d, m, hm⟩ := fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (lattice W))
  refine ⟨d, fun j i ↦ (m j i).toNat, fun j i ↦ (-m j i).toNat, fun j ↦ ?_, ?_⟩
  · apply (mem_lattice W (m j)).mp
    rw [← hm]
    exact subset_span ⟨j, rfl⟩
  intro z hz hrel
  let Z : Fin s → Circle := fun i ↦ ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  have hle : lattice W ≤ lattice Z := by
    rw [← hm, span_le]
    rintro _ ⟨j, rfl⟩
    exact (mem_lattice Z (m j)).mpr (hrel j)
  have hc : IsClosed {x : Fin s → Circle | 0 ≤ (∑ i, a i * (x i : ℂ)).re} :=
    isClosed_le continuous_const (by fun_prop)
  exact hc.mem_of_mapClusterPt (cluster hle) ((eventually_ge_atTop t).mono h)

end Positive
