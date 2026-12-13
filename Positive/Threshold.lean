module

public import Positive.Defs
public import Positive.List
import Positive.Simple

public section
namespace Positive
open Effective NonCancellation Polynomial

private def SignControl (T : ℕ) (u : ℕ → ℤ) : Prop :=
  ((∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, T ≤ m → 0 ≤ u m) ∧
  ((∀ m ≤ T, 0 ≤ u m) → ∀ m, 0 ≤ u m)

/-- The extra period includes the local test at index `T` in every residue class. -/
private theorem signControl_of_progressions {N P T : ℕ} {u : ℕ → ℤ} (hp : 0 < P)
    (ctrl : ∀ r < P, SignControl T (fun m => u (N + P * m + r))) :
    SignControl (N + P * (T + 1)) u := by
  have tail (h : ∀ r < P, ∀ m, T ≤ m → 0 ≤ u (N + P * m + r))
      (n : ℕ) (hn : N + P * (T + 1) ≤ n) : 0 ≤ u n := by
    have hN : N ≤ n := by omega
    have hm : T ≤ (n - N) / P := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [Nat.mul_comm, Nat.le_sub_iff_add_le hN]
      rw [Nat.mul_succ] at hn
      omega
    have he : N + P * ((n - N) / P) + (n - N) % P = n := by
      rw [Nat.add_assoc, Nat.add_comm (_ * _), Nat.mod_add_div, Nat.add_sub_of_le hN]
    exact he ▸ h _ (Nat.mod_lt _ hp) _ hm
  constructor
  · intro hu
    apply tail
    intro r hr
    apply (ctrl r hr).1
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hu
    refine Filter.eventually_atTop.2 ⟨n, fun m hm => hn _ ?_⟩
    have := Nat.le_mul_of_pos_left m hp
    omega
  · intro hu n
    by_cases hn : n ≤ N + P * (T + 1)
    · exact hu n hn
    refine tail ?_ n (Nat.le_of_not_ge hn)
    intro r hr m _
    apply (ctrl r hr).2 _ m
    intro j hj
    apply hu
    have := Nat.mul_le_mul_left P hj
    rw [Nat.mul_succ]
    omega

/-- A computable sign bound for nondegenerate sums suffices for both positivity tests. -/
theorem threshold_of_signs {B : ℕ → ℕ} (hB : Computable B) (hs : SignBound B) :
    ∃ T : ℕ → ℕ → ℕ, Computable₂ T ∧ PositivityThresholdWith T ∧ PositivityFiniteWith T := by
  obtain ⟨f, hf, expand⟩ := simple_expansion
  let T (k H : ℕ) := k + skolemPeriod k * (B (f k H) + 1)
  have hT : Computable₂ T := Primrec.nat_add.to_comp.comp₂ Primrec₂.left.to_comp
    (Primrec.nat_mul.to_comp.comp₂ (primrec_skolemPeriod.to_comp.comp₂ Primrec₂.left.to_comp)
      (Computable.succ.comp₂ (hB.comp₂ hf)))
  have ctrl (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
      SignControl (T k H) u := by
    obtain ⟨hrec, hsep, _, ha, hinit⟩ := hu
    have heq := recSeq_eq_of_solution hrec
    apply signControl_of_progressions (skolemPeriod_pos k)
    intro r hr
    have hexp := expand k H a (fun i => u i) ha (fun i => hinit i i.isLt) hsep r hr
    rw [heq] at hexp
    obtain ⟨e⟩ := hexp
    exact hs _ e.K e.degree e.disc e.s e.length e.a e.b e.coeffs e.roots e.coeffHeight
      e.rootHeight e.free _ e.eqn
  exact ⟨T, hT, fun k H a u hu => (ctrl k H a u hu).1,
    fun k H a u hu => (ctrl k H a u hu).2⟩

end Positive
