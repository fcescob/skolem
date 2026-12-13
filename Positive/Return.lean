module

public import Positive.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

public section
namespace Positive
open Filter

/-- A negative value of a continuous real observable on a compact rotation
recurs arbitrarily late. This direction needs no bound on a return time. -/
theorem returns {s : ℕ} (a w : Fin s → ℂ) (hw : ∀ i, ‖w i‖ = 1) (m : ℕ)
    (hm : (∑ i, a i * w i ^ m).re < 0) (N : ℕ) :
    ∃ n ≥ N, (∑ i, a i * w i ^ n).re < 0 := by
  let x : Fin s → Circle := fun i => ⟨w i, mem_sphere_zero_iff_norm.mpr (hw i)⟩
  let f (z : Fin s → Circle) := (∑ i, a i * (z i : ℂ)).re
  have cont : Continuous f := by unfold f; fun_prop
  have h : MapClusterPt (x ^ m) atTop (x ^ · : ℕ → Fin s → Circle) := by
    simpa only [zpow_natCast] using mapClusterPt_self_zpow_atTop_pow x (m : ℤ)
  have neg : f (x ^ m) < 0 := hm
  have freq : ∃ᶠ n : ℕ in atTop, f (x ^ n) < 0 :=
    h.frequently (p := fun y => f y < 0) (cont.continuousAt.eventually (gt_mem_nhds neg))
  exact frequently_atTop.mp freq N

end Positive
