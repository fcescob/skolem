module

public import Positive.Defs
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ArithmeticTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness

/-!
The search input bounds the algebraic data and the starting index. A standard
context has some negative value beyond that index. A bad output misses all
negative values. The finite theory records critical points for arbitrary
finite systems of character relations, not an oracle for the relation lattice.
-/

@[expose] public section
noncomputable section
namespace Positive.Orbit
open OAI.NumberTheory.EffectiveVojta ManySortedModel
open scoped ComplexConjugate

structure Context where
  k : ℕ
  s : ℕ
  t : ℕ
  a : Fin s → ℂ
  b : Fin s → ℂ
  w : Fin s → ℂ
  card : s ≤ k
  start : t ≤ k
  coeff : ∀ i, Small k (a i)
  root : ∀ i, Small k (b i)
  ne : ∀ i, b i ≠ 0
  unit : ∀ i, ‖w i‖ = 1
  rot : ∀ i, w i ^ 2 * conj (b i) = b i
  neg : ∃ n ≥ t, (∑ i, a i * w i ^ n).re < 0

def Bad (c : Context) (i o : ℕ) : Prop :=
  i = c.k ∧ ∀ n ≥ c.t, n ≤ o → 0 ≤ (∑ i, c.a i * c.w i ^ n).re

abbrev Cx : Fam Context := ⟨tag% "Orbit.complex", fun _ => ℂ, fun _ => ⟨0⟩⟩
abbrev Vec : Fam Context := .nat ⟶ₛ Cx
abbrev Row : Fam Context := .nat ⟶ₛ .nat
abbrev Rows : Fam Context := .nat ⟶ₛ Row
variable (M : ManySortedModel Context)
abbrev F := M.ty Cx

def re := M.fn (Cx ⟶ₛ .real) (tag% "Orbit.re") (fun _ => Complex.re)
def im := M.fn (Cx ⟶ₛ .real) (tag% "Orbit.im") (fun _ => Complex.im)
def bar := M.fn (Cx ⟶ₛ Cx) (tag% "Orbit.bar") (fun _ z => conj (z : ℂ))
def ofR := M.fn (.real ⟶ₛ Cx) (tag% "Orbit.ofR") (fun _ => Complex.ofReal)
def I := M.fn Cx (tag% "Orbit.I") (fun _ => Complex.I)

structure Coords : Prop where
  zero : ofR M 0 = 0
  one : ofR M 1 = 1
  add : ∀ x y, ofR M (x+y) = ofR M x + ofR M y
  mul : ∀ x y, ofR M (x*y) = ofR M x * ofR M y
  sq : I M * I M = -1
  coords : ∀ x, x = ofR M (re M x) + ofR M (im M x) * I M
  star : ∀ x, bar M x = ofR M (re M x) - ofR M (im M x) * I M
  re_incl : ∀ x, re M (ofR M x) = x
  im_incl : ∀ x, im M (ofR M x) = 0
  re_I : re M (I M) = 0
  im_I : im M (I M) = 1
  re_add : ∀ x y, re M (x+y) = re M x + re M y
  im_add : ∀ x y, im M (x+y) = im M x + im M y
  re_mul : ∀ x y, re M (x*y) = re M x * re M y - im M x * im M y
  im_mul : ∀ x y, im M (x*y) = re M x * im M y + im M x * re M y
  re_bar : ∀ x, re M (bar M x) = re M x
  im_bar : ∀ x, im M (bar M x) = -im M x

def coords : Event Coords := by
  at_generic M =>
    constructor <;> transfer <;> intro c
    · exact Complex.ofReal_zero
    · exact Complex.ofReal_one
    · exact Complex.ofReal_add
    · exact Complex.ofReal_mul
    · exact Complex.I_mul_I
    · exact fun z => (Complex.re_add_im z).symm
    · intro z; apply Complex.ext <;> simp
    · exact Complex.ofReal_re
    · exact Complex.ofReal_im
    · exact Complex.I_re
    · exact Complex.I_im
    · exact Complex.add_re
    · exact Complex.add_im
    · exact Complex.mul_re
    · exact Complex.mul_im
    · exact Complex.conj_re
    · exact Complex.conj_im

def Coords.plane {M : ManySortedModel Context} [M.Basic] [M.FieldLaws Cx]
    (l : Coords M) : Plane (F M) M.R where
  re := re M
  im := im M
  bar := bar M
  incl := { toFun := ofR M, map_zero' := l.zero, map_one' := l.one,
            map_add' := l.add, map_mul' := l.mul }
  I := I M
  I_sq := by rw [pow_two]; exact l.sq
  coords := l.coords
  star := l.star
  re_incl := l.re_incl
  im_incl := l.im_incl
  re_I := l.re_I
  im_I := l.im_I
  re_add := l.re_add
  im_add := l.im_add
  re_mul := l.re_mul
  im_mul := l.im_mul
  re_bar := l.re_bar
  im_bar := l.im_bar

def extend {s : ℕ} (a : Fin s → ℂ) (i : ℕ) := if hi : i < s then a ⟨i,hi⟩ else 0
@[simp] theorem extend_fin {s : ℕ} (a : Fin s → ℂ) (i : Fin s) : extend a i.val = a i :=
  dite_eq_left i.isLt

def size := M.fn .nat (tag% "Orbit.k") Context.k
def len := M.fn .nat (tag% "Orbit.s") Context.s
def start := M.fn .nat (tag% "Orbit.t") Context.t
def a := M.fn Vec (tag% "Orbit.a") fun c => extend c.a
def b := M.fn Vec (tag% "Orbit.b") fun c => extend c.b
def w := M.fn Vec (tag% "Orbit.w") fun c => extend c.w

def eval := M.fn (Row ⟶ₛ Row ⟶ₛ Cx ⟶ₛ .nat ⟶ₛ Cx) (tag% "Orbit.eval")
  fun _ p q x n => ∑ i ∈ Finset.range n, ((p i : ℂ) - q i) * x ^ i

def character := M.fn (Vec ⟶ₛ Row ⟶ₛ .nat ⟶ₛ Cx) (tag% "Orbit.character")
  fun _ z r n => ∏ i ∈ Finset.range n, z i ^ r i

def value := M.fn (Vec ⟶ₛ .nat ⟶ₛ .nat ⟶ₛ Cx) (tag% "Orbit.value")
  fun c z m n => ∑ i ∈ Finset.range n, extend c.a i * z i ^ m

def grad := M.fn (Vec ⟶ₛ Rows ⟶ₛ Rows ⟶ₛ .nat ⟶ₛ .nat ⟶ₛ Cx) (tag% "Orbit.grad")
  fun _ u A B i n => ∑ j ∈ Finset.range n, u j * ((A j i : ℂ) - B j i)

def Bounded (x : F M) : Prop :=
  ∃ (d : M.N) (p q : M.ty Row), d ≤ size M ∧ p d ≠ q d ∧
    (∀ i, i ≤ d → p i ≤ size M ∧ q i ≤ size M) ∧ eval M p q x (d+1) = 0

theorem small_bounded (k : ℕ) (x : ℂ) (h : Small k x) :
    ∃ (d : ℕ) (p q : ℕ → ℕ), d ≤ k ∧ p d ≠ q d ∧
      (∀ i, i ≤ d → p i ≤ k ∧ q i ≤ k) ∧
      (∑ j ∈ Finset.range (d+1), ((p j : ℂ) - q j) * x ^ j) = 0 := by
  obtain ⟨d,c,hd,hne,hb,he⟩ := h
  refine ⟨d,fun i => (c i).toNat, fun i => (-c i).toNat, hd, by dsimp; omega, ?_, ?_⟩
  · intro i hi
    have := abs_le.mp (hb i hi)
    dsimp; omega
  · simpa only [← Int.cast_natCast (R := ℂ), ← Int.cast_sub, Int.toNat_sub_toNat_neg] using he

structure Laws : Prop where
  card : len M ≤ size M
  first : start M ≤ size M
  coeff : ∀ i, i < len M → Bounded M (a M i)
  root : ∀ i, i < len M → Bounded M (b M i)
  ne : ∀ i, i < len M → b M i ≠ 0
  unit : ∀ i, i < len M → w M i * bar M (w M i) = 1
  rot : ∀ i, i < len M → w M i * w M i * bar M (b M i) = b M i
  eval0 : ∀ p q x, eval M p q x 0 = 0
  evalS : ∀ p q x n, eval M p q x (n+1) = eval M p q x n +
    (M.ofNat (p n) - M.ofNat (q n)) * M.pow x n
  char0 : ∀ z r, character M z r 0 = 1
  charS : ∀ z r n, character M z r (n+1) = character M z r n * M.pow (z n) (r n)
  val0 : ∀ z m, value M z m 0 = 0
  valS : ∀ z m n, value M z m (n+1) = value M z m n + a M n * M.pow (z n) m
  grad0 : ∀ u A B i, grad M u A B i 0 = 0
  gradS : ∀ u A B i n, grad M u A B i (n+1) = grad M u A B i n +
    u n * (M.ofNat (A n i) - M.ofNat (B n i))
  bad : ∀ i o : M.N,
    M.fn (.quote ℕ ⟶ₛ .quote ℕ ⟶ₛ .prop) (tag% "Shadow.Bad") Bad i o ↔
    i = size M ∧ ∀ n, start M ≤ n → n ≤ o → 0 ≤ re M (value M (w M) n (len M))

set_option maxHeartbeats 1500000 in
def laws : Event Laws := by
  at_generic M =>
    constructor <;> transfer <;> intro c
    · exact c.card
    · exact c.start
    · intro i hi; exact small_bounded _ _ (by simpa [extend, hi] using c.coeff ⟨i,hi⟩)
    · intro i hi; exact small_bounded _ _ (by simpa [extend, hi] using c.root ⟨i,hi⟩)
    · intro i hi; simpa [extend,hi] using c.ne ⟨i,hi⟩
    · intro i hi; simp [extend,hi,Complex.mul_conj,Complex.normSq_eq_norm_sq,c.unit]
    · intro i hi; simpa [extend,hi,sq] using c.rot ⟨i,hi⟩
    · intros; simp
    · intros; rw [Finset.sum_range_succ]
    · intros; simp
    · intros; rw [Finset.prod_range_succ]
    · intros; simp
    · intros; rw [Finset.sum_range_succ]
    · intros; simp
    · intros; rw [Finset.sum_range_succ]
    · intro i o
      simp only [Bad, ← Fin.sum_univ_eq_sum_range, extend_fin]

/-- The first-order critical-point principle. Both row counts and widths are
internal naturals, so one transfer covers every finite system of relations. -/
def CriticalLaw : Prop :=
  ∀ (d : M.N) (A B : M.ty Rows),
    (∀ j, j < d → character M (w M) (A j) (len M) = character M (w M) (B j) (len M)) →
    ∃ z u : M.ty Vec, (∀ i, i < len M → z i * bar M (z i) = 1) ∧
      (∀ j, j < d → character M z (A j) (len M) = character M z (B j) (len M)) ∧
      re M (value M z 1 (len M)) < 0 ∧
      ∀ i, i < len M → a M i * z i - bar M (a M i * z i) = grad M u A B i d

end Positive.Orbit
