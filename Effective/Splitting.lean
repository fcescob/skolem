module

public import Effective.Spectrum
import Mathlib.Data.Finite.Perm
import Mathlib.FieldTheory.PolynomialGaloisGroup
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

public section
noncomputable section
namespace Effective
open OAI.NumberTheory.Transcendence.Arith Polynomial Module

-- The action on distinct roots is faithful even when the polynomial has repeated roots.
private theorem splitting_degree (p : ℚ[X]) :
    finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  let _ : IsGalois ℚ p.SplittingField := {}
  let _ := Fact.mk (SplittingField.splits p)
  calc
    _ = Nat.card p.Gal := (IsGalois.card_aut_eq_finrank ℚ p.SplittingField).symm
    _ ≤ Nat.card (Equiv.Perm (p.rootSet p.SplittingField)) :=
      Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)
    _ = (Nat.card (p.rootSet p.SplittingField)).factorial := Nat.card_perm
    _ ≤ _ := Nat.factorial_le (p.ncard_rootSet_le p.SplittingField)

private theorem charPoly_height {M : ℕ} (E : LinearRecurrence ℤ)
    (hc : ∀ i, |E.coeffs i| ≤ M) (K : Type) [Field K] [NumberField K] :
    projectiveHeight (E.charPoly.map (algebraMap ℤ K)).coeff ≤ M := by
  refine (projectiveHeight_le_affineHeight _).trans ?_
  rw [show (E.charPoly.map (algebraMap ℤ K)).coeff = fun i => (E.charPoly.coeff i : K)
    from funext fun i => coeff_map ..]
  refine affineHeight_intCast_le K (by positivity) fun i => ?_
  have hd := natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  rcases lt_trichotomy i E.order with hi | hi | hi
  · rw [LinearRecurrence.charPoly_coeff_of_lt hi, norm_neg, Int.norm_eq_abs]
    have h : |(E.coeffs ⟨i, hi⟩ : ℝ)| ≤ M := by exact_mod_cast hc ⟨i, hi⟩
    exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  · rw [hi, ← hd, E.charPoly_monic.coeff_natDegree, norm_one]
    exact Real.one_le_exp (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), norm_zero]
    exact (Real.exp_pos _).le

theorem spectrum_exists {N M : ℕ} (c : Fin N → ℤ) (hc : ∀ i, |c i| ≤ M) :
    Nonempty (Spectrum c M) := by
  let E := LinearRecurrence.mk N c
  let p := E.charPoly.map (algebraMap ℤ ℚ)
  let K := p.SplittingField
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hZ (L : Type) [Field L] : E.charPoly.map (algebraMap ℤ L) = (system c L).charPoly := by
    rw [← LinearRecurrence.charPoly_map]
    rfl
  have hQ : p.map (algebraMap ℚ K) = (system c K).charPoly := by
    unfold p
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact hZ K
  refine ⟨{ K := K
            degree := ?_
            split := hQ ▸ SplittingField.splits p
            integral := ?_
            height_le := ?_
            generates := ?_ }⟩
  · have hd : p.natDegree = N := by
      unfold p
      rw [E.charPoly_monic.natDegree_map]
      exact natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    exact (splitting_degree p).trans_eq (congrArg Nat.factorial hd)
  · intro z hz
    refine ⟨E.charPoly, E.charPoly_monic, ?_⟩
    rw [← eval_map, hZ K]
    exact (mem_roots (system c K).charPoly_monic.ne_zero).mp hz
  · intro z hz
    have hne := (system c K).charPoly_monic.ne_zero
    refine (height_root_le hne ((mem_roots hne).mp hz)).trans ?_
    have h := charPoly_height E (M := M) hc K
    rw [hZ K] at h
    have h1 : (1 : ℝ) ≤ N + M + 2 := by linarith [show (0 : ℝ) ≤ N + M by positivity]
    refine le_trans (b := (N + M + 2 : ℝ)) ?_ (le_self_pow₀ h1 (by decide))
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), Nat.cast_nonneg (α := ℝ) N]
  · have hs : {z : K | z ∈ (system c K).charPoly.roots} = p.rootSet K := by
      ext z
      simp only [Set.mem_ofPred, rootSet, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hQ]
    rw [hs]
    exact IntermediateField.adjoin_eq_top_of_algebra ℚ _ (SplittingField.adjoin_rootSet p)

end Effective
