module

public import Positive.Defs
public import OAI.NumberTheory.EffectiveVojta.GrowthComparison
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Valuation.IsTrivialOn

@[expose] public section
noncomputable section
namespace Positive.Plane

open OAI.NumberTheory.EffectiveVojta

variable {F R : Type} [Field F] [Field R] (p : Plane F R)

private lemma eq_of_coords {x y : F} (hr : p.re x = p.re y) (hi : p.im x = p.im y) :
    x = y := by
  calc
    x = p.incl (p.re x) + p.incl (p.im x) * p.I := p.coords x
    _ = y := by rw [hr, hi, ← p.coords y]

lemma bar_mul (x y : F) : p.bar (x * y) = p.bar x * p.bar y := by
  apply p.eq_of_coords
  · simp only [p.re_bar, p.re_mul, p.im_bar, neg_mul_neg]
  · simp only [p.im_bar, p.im_mul, p.re_bar, mul_neg, neg_mul, neg_add]

private lemma bar_incl (x : R) : p.bar (p.incl x) = p.incl x := by
  rw [p.star, p.re_incl, p.im_incl, map_zero, zero_mul, sub_zero]

private def barHom : F →+* F where
  toFun := p.bar
  map_zero' := by simpa using p.bar_incl 0
  map_one' := by simpa using p.bar_incl 1
  map_add' x y := by
    apply p.eq_of_coords
    · simp only [p.re_bar, p.re_add]
    · simp only [p.im_bar, p.im_add, neg_add]
  map_mul' := p.bar_mul

lemma alg_bar [CharZero F] {x : F} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (p.bar x) :=
  h.algHom p.barHom.toRatAlgHom

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The standard parts of the two coordinates. -/
def shadow (x : F) : ℂ := ⟨st (p.re x), st (p.im x)⟩

/-- Both coordinates are bounded by standard integers. -/
def FiniteC (x : F) : Prop := Limited (p.re x) ∧ Limited (p.im x)

-- The natural valuation is trivial on ℚ, hence on its relative algebraic closure.
private lemma mk_alg {x : R} (ha : IsAlgebraic ℚ x) (hx : x ≠ 0) :
    ArchimedeanClass.mk x = 0 := by
  let v := (ArchimedeanClass.addValuation R).toValuation
  let _ : v.IsTrivialOn ℚ := ⟨fun q hq =>
    show ArchimedeanClass.mk (q : R) = 0 from ArchimedeanClass.mk_ratCast hq⟩
  by_contra h
  exact Valuation.transcendental_of_ne_one (v := v) ℚ x hx h ha

private lemma limited_alg {x : R} (ha : IsAlgebraic ℚ x) : Limited x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact .zero
  · exact limited_iff_mk.mpr (mk_alg ha hx).ge

private lemma st_alg_ne_zero {x : R} (ha : IsAlgebraic ℚ x) (hx : x ≠ 0) : st x ≠ 0 :=
  fun h => ArchimedeanClass.stdPart_eq_zero.mp h (mk_alg ha hx)

private lemma st_alg_inj {x y : R} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (e : st x = st y) : x = y := by
  by_contra h
  apply st_alg_ne_zero (hx.sub hy) (sub_ne_zero.mpr h)
  rw [(limited_alg hx).st_sub (limited_alg hy), e, sub_self]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma unit_sq {x : F} (h : x * p.bar x = 1) : p.re x ^ 2 + p.im x ^ 2 = 1 := by
  have h₁ : p.re 1 = 1 := by simpa using p.re_incl 1
  have he := congrArg p.re h
  rwa [p.re_mul, p.re_bar, p.im_bar, mul_neg, sub_neg_eq_add, ← sq, ← sq, h₁] at he

lemma finite_unit {x : F} (h : x * p.bar x = 1) : p.FiniteC x := by
  refine ⟨Limited.one.of_abs_le (sq_le_sq.mp ?_), Limited.one.of_abs_le (sq_le_sq.mp ?_)⟩
  · rw [one_pow, ← p.unit_sq h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [one_pow, ← p.unit_sq h]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma norm_shadow {x : F} (h : x * p.bar x = 1) : ‖p.shadow x‖ = 1 := by
  have hx := p.finite_unit h
  have he := congrArg st (p.unit_sq h)
  rw [(hx.1.pow 2).st_add (hx.2.pow 2), hx.1.st_pow, hx.2.st_pow, st_one] at he
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simpa only [shadow, sq] using he

-- Carry boundedness along with the standard part when taking finite products and sums.
private def Tracks (x : F) (z : ℂ) : Prop := p.FiniteC x ∧ p.shadow x = z

private lemma tracks_incl (r : R) (h : Limited r) : p.Tracks (p.incl r) (st r) := by
  constructor
  · rw [FiniteC, p.re_incl, p.im_incl]
    exact ⟨h, .zero⟩
  · apply Complex.ext <;> simp [shadow, p.re_incl, p.im_incl]

private lemma tracks_one : p.Tracks 1 1 := by simpa using p.tracks_incl 1 .one

private lemma tracks_add {x y : F} {u v : ℂ} (hx : p.Tracks x u) (hy : p.Tracks y v) :
    p.Tracks (x + y) (u + v) := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  constructor
  · rw [FiniteC, p.re_add, p.im_add]
    exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  · apply Complex.ext
    · simp only [shadow, p.re_add, Complex.add_re, hx.1.st_add hy.1]
    · simp only [shadow, p.im_add, Complex.add_im, hx.2.st_add hy.2]

private lemma tracks_mul {x y : F} {u v : ℂ} (hx : p.Tracks x u) (hy : p.Tracks y v) :
    p.Tracks (x * y) (u * v) := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  constructor
  · rw [FiniteC, p.re_mul, p.im_mul]
    exact ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2), (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩
  · apply Complex.ext
    · simp only [shadow, p.re_mul, Complex.mul_re, (hx.1.mul hy.1).st_sub (hx.2.mul hy.2),
        hx.1.st_mul hy.1, hx.2.st_mul hy.2]
    · simp only [shadow, p.im_mul, Complex.mul_im, (hx.1.mul hy.2).st_add (hx.2.mul hy.1),
        hx.1.st_mul hy.2, hx.2.st_mul hy.1]

private lemma tracks_pow {x : F} (hx : p.FiniteC x) (n : ℕ) :
    p.Tracks (x ^ n) (p.shadow x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using p.tracks_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact p.tracks_mul ih ⟨hx, rfl⟩

variable {ι : Type} [Fintype ι]

lemma shadow_prod (x : ι → F) (h : ∀ i, p.FiniteC (x i)) (n : ι → ℕ) :
    p.shadow (∏ i, x i ^ n i) = ∏ i, p.shadow (x i) ^ n i := by
  have he : p.Tracks (∏ i, x i ^ n i) (∏ i, p.shadow (x i) ^ n i) :=
    Finset.prod_hom_rel p.tracks_one fun i _ _ => p.tracks_mul (p.tracks_pow (h i) (n i))
  exact he.2

private lemma tracks_sum {x : ι → F} {u : ι → ℂ} (h : ∀ i, p.Tracks (x i) (u i)) :
    st (p.re (∑ i, x i)) = (∑ i, u i).re := by
  have h₀ : p.Tracks 0 0 := by simpa using p.tracks_incl 0 .zero
  have he : p.Tracks (∑ i, x i) (∑ i, u i) :=
    Finset.sum_hom_rel h₀ fun i _ _ => p.tracks_add (h i)
  exact congrArg Complex.re he.2

variable [CharZero F]

private lemma alg_re_of_trace {x : F} (h : IsAlgebraic ℚ (x + p.bar x)) :
    IsAlgebraic ℚ (p.re x) := by
  have he : p.incl (p.re x) = (x + p.bar x) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : F) ≠ 0)).mpr
    calc
      _ = (p.incl (p.re x) + p.incl (p.im x) * p.I) +
          (p.incl (p.re x) - p.incl (p.im x) * p.I) := by ring
      _ = x + p.bar x := congrArg₂ (· + ·) (p.coords x).symm (p.star x).symm
  apply (isAlgebraic_algHom_iff p.incl.toRatAlgHom p.incl.injective).mp
  rw [RingHom.toRatAlgHom_apply, he, div_eq_mul_inv]
  have h₂ : IsAlgebraic ℚ (2 : F) := by simpa using isAlgebraic_natCast (R := ℚ) (A := F) 2
  exact h.mul h₂.inv

private lemma alg_re {x : F} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (p.re x) :=
  p.alg_re_of_trace (h.add (p.alg_bar h))

private lemma alg_im {x : F} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (p.im x) := by
  have hI : IsAlgebraic ℚ p.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [p.I_sq]
    exact isAlgebraic_one.neg
  simpa [p.re_mul, p.re_I, p.im_I] using (p.alg_re (h.mul hI)).neg

lemma finite_alg {x : F} (h : IsAlgebraic ℚ x) : p.FiniteC x :=
  ⟨limited_alg (p.alg_re h), limited_alg (p.alg_im h)⟩

lemma shadow_inj {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (e : p.shadow x = p.shadow y) : x = y :=
  p.eq_of_coords (st_alg_inj (p.alg_re hx) (p.alg_re hy) (congrArg Complex.re e))
    (st_alg_inj (p.alg_im hx) (p.alg_im hy) (congrArg Complex.im e))

lemma shadow_sum (a w : ι → F) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hw : ∀ i, w i * p.bar (w i) = 1) (n : ℕ) (hn : 0 ≤ p.re (∑ i, a i * w i ^ n)) :
    0 ≤ (∑ i, p.shadow (a i) * p.shadow (w i) ^ n).re := by
  refine (st_nonneg hn).trans_eq (p.tracks_sum fun i => ?_)
  exact p.tracks_mul ⟨p.finite_alg (ha i), rfl⟩ (p.tracks_pow (p.finite_unit (hw i)) n)

lemma shadow_neg (a z : ι → F) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hz : ∀ i, z i * p.bar (z i) = 1)
    (hc : IsAlgebraic ℚ (∑ i, (a i * z i + p.bar (a i * z i))))
    (hn : p.re (∑ i, a i * z i) < 0) : (∑ i, p.shadow (a i) * p.shadow (z i)).re < 0 := by
  have hb : (∑ i, p.bar (a i * z i)) = p.bar (∑ i, a i * z i) :=
    (map_sum p.barHom (fun i => a i * z i) Finset.univ).symm
  rw [Finset.sum_add_distrib, hb] at hc
  have hs := lt_of_le_of_ne (st_nonpos hn.le) (st_alg_ne_zero (p.alg_re_of_trace hc) hn.ne)
  refine lt_of_eq_of_lt (p.tracks_sum (x := fun i => a i * z i) (fun i => ?_)).symm hs
  exact p.tracks_mul ⟨p.finite_alg (ha i), rfl⟩ ⟨p.finite_unit (hz i), rfl⟩

end Positive.Plane
