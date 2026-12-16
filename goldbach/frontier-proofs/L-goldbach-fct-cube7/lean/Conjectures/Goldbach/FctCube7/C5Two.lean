import Conjectures.Goldbach.FctCube7.Pack0008
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.FiniteLength
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
A replacement for computing the sixteen-component fibre in
Poonen, Schaefer and Stoll, section 13.3. On C5 the quartic cut
below has no zeros over any dyadic extension of odd residue degree.
The certificate uses only divisibility in a valuation ring. It
does not assume a regular model or any statement about the rank.
-/

namespace FctCubeSeven.C5.Two

variable {R : Type*} [CommRing R]

def A (x y z : R) := x*(y+z)+y*z
def B (x y z : R) := -2*x^2+3*y^2+4*y*z-z^2
def D (x y z : R) := y*z*(2*x^2-4*x*y-y*z)
def U (x y z : R) := (x+y+z)^2
def H (x y z : R) := x*(y+z)^3+y^4
def F (x y z : R) := A x y z*B x y z+4*D x y z
def cut (x y z : R) := U x y z*B x y z+4*H x y z
def E (x y z : R) := U x y z*D x y z-H x y z*A x y z
def L (x y z : R) := U x y z*(x^2-y^2-y*z+z^2)-2*H x y z

theorem original (x y z : ℚ) : F x y z = Quartic 4 x y z := by
  unfold F A B D
  change _ = -2*x^3*y-2*x^3*z+6*x^2*y*z+3*x*y^3-9*x*y^2*z+
    3*x*y*z^2-x*z^3+3*y^3*z-y*z^3
  ring

theorem cross (x y z : R) :
    U x y z*F x y z - A x y z*cut x y z = 4*E x y z := by
  unfold F cut E
  ring

theorem cut_formula (x y z : R) :
    cut x y z = U x y z*(y+z)^2 - 2*L x y z := by
  unfold cut L B
  ring

variable {k : Type*} [Field k]

def NoThird (k : Type*) [Field k] : Prop :=
  ∀ a b : k, a^2-a*b+b^2 = 0 → a = 0 ∧ b = 0

theorem noThird_of_no_root (hr : ∀ a : k, a^2+a+1 ≠ 0) : NoThird k := by
  intro a b h
  by_cases hb : b = 0
  · subst b
    exact ⟨eq_zero_of_pow_eq_zero (show a^2 = 0 by simpa using h),rfl⟩
  exfalso
  apply hr (-a/b)
  field_simp
  linear_combination h

theorem directions [PreValuationRing R] (a b : R) :
    ∃ d m n : R, a = d*m ∧ b = d*n ∧ (m = 1 ∨ n = 1) := by
  obtain ⟨c,h|h⟩ := PreValuationRing.cond a b
  · exact ⟨a,1,c,(mul_one a).symm,h.symm,.inl rfl⟩
  · exact ⟨b,c,1,h.symm,(mul_one b).symm,.inr rfl⟩

variable [IsDomain R]

set_option maxHeartbeats 1300000 in
private theorem first_identity {x y z a b d m n u : R}
    (ht : y+z = d*m) (hy : y = d*n) (hd : d ≠ 0)
    (ha : u*(y+z)^2 = 2*a)
    (hb : u*D x y z = H x y z*A x y z) (hb' : b = n*(m-n)) :
    u*b*(u*m^2*(x^2-2*x*y)-a*b)-a*(x*m^3+d*n^4)*(x*m+d*b) = 0 := by
  have hz : z = d*(m-n) := by linear_combination ht - hy
  subst z y b
  apply (mul_left_cancel₀ (pow_ne_zero 4 hd))
  unfold A D H at hb
  linear_combination a*hb + u*d^2*n*(m-n)*(x^2-2*x*(d*n))*ha

set_option maxHeartbeats 900000 in
private theorem first_branch [PreValuationRing R] (ρ : R →+* k) (hn : NoThird k)
    (h2 : (2:R) ≠ 0) {x y z : R} (hx : ρ x ≠ 0)
    (hy : ρ y = 0) (hz : ρ z = 0)
    (hg : cut x y z = 0) (he : E x y z = 0) : False := by
  rw [cut_formula,sub_eq_zero] at hg
  have hl : ρ (L x y z) = (ρ x)^4 := by
    simp only [L,U,H,map_sub,map_mul,map_add,map_pow,map_ofNat,hy,hz]
    ring
  have ht : y+z ≠ 0 := by
    intro ht
    rw [ht,zero_pow (by decide : 2 ≠ 0),mul_zero] at hg
    have hl' := (mul_eq_zero.mp hg.symm).resolve_left h2
    rw [hl',map_zero] at hl
    exact pow_ne_zero 4 hx hl.symm
  obtain ⟨d,m,n,hm,hj,hor⟩ := directions (y+z) y
  have hd : d ≠ 0 := by
    intro hd
    rw [hd,zero_mul] at hm
    exact ht hm
  have hr : ρ d = 0 := by
    rcases hor with hm' | hn'
    · rw [hm',mul_one] at hm
      rw [← hm,map_add,hy,hz,add_zero]
    · rw [hn',mul_one] at hj
      rw [← hj,hy]
  have hu : ρ (U x y z) = (ρ x)^2 := by simp [U,hy,hz]
  have hi := congrArg ρ (first_identity hm hj hd hg (sub_eq_zero.mp he)
    (show n*(m-n) = n*(m-n) from rfl))
  simp only [map_sub,map_mul,map_pow,map_ofNat,map_zero,map_add,hl,hu,hy,hr] at hi
  have hv : (ρ n*(ρ m-ρ n))^2 - (ρ n*(ρ m-ρ n))*(ρ m)^2 + ((ρ m)^2)^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hx)
    linear_combination -hi
  obtain ⟨h0,h1⟩ := hn _ _ hv
  have h2m := eq_zero_of_pow_eq_zero h1
  have h2n : ρ n = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [h2m] at h0
    linear_combination -h0
  rcases hor with rfl | rfl
  · exact one_ne_zero ((map_one ρ).symm.trans h2m)
  · exact one_ne_zero ((map_one ρ).symm.trans h2n)

def α (x v : R) := v^4+6*v^3*x+14*v^2*x^2+20*v*x^3+19*x^4
def β (x v t : R) :=
  -t^3*v^2-3*t^3*v*x-3*t^3*x^2+2*t^2*v^3+t^2*v^2*x-2*t^2*v*x^2-t^2*x^3-
  t*v^4+4*t*v^3*x+7*t*v^2*x^2+2*t*v*x^3-v^5-8*v^4*x-12*v^3*x^2-6*v^2*x^3-v*x^4
def δ (x v : R) := x^6+5*v*x^5
def κ (x y z : R) := H x y z - U x y z*(x^2+x*(y-x))

set_option maxHeartbeats 900000 in
omit [IsDomain R] in
theorem second_expand (x y z : R) :
    E x y z = α x (y-x)*(y-x)^2 + (y+z)*β x (y-x) (y+z) + 2*δ x (y-x) := by
  unfold E A D U H α β δ
  ring

private theorem second_identity {v t a b c d e m n u y : R}
    (ht : t = d*m) (hk : 2 = d*n) (hd : d ≠ 0)
    (hg : u*t^2+2*u*v^2-6*u*y*t-4*e = 0) (he : a*v^2+t*b+2*c = 0) :
    a*u*m^2-n*u*(m*b+n*c)-3*n*a*u*y*m-n^2*a*e = 0 := by
  subst t
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination a*hg - 2*u*he +
    (-d*m*u*b-(d*n+2)*u*c-3*d*a*u*y*m-(d*n+2)*a*e)*hk.symm

set_option maxHeartbeats 1200000 in
private theorem second_branch [PreValuationRing R] (ρ : R →+* k) (hn : NoThird k)
    (h2 : (2:R) ≠ 0) (h2' : (2:k) = 0) {x y z : R} (hx : ρ x ≠ 0)
    (hy : ρ y = ρ x) (ht : ρ (y+z) = 0)
    (hg : cut x y z = 0) (he : E x y z = 0) : False := by
  obtain ⟨d,m,n,hm,hj,hor⟩ := directions (y+z) (2:R)
  have hd : d ≠ 0 := by
    intro hd
    rw [hd,zero_mul] at hj
    exact h2 hj
  have hc : U x y z*(y+z)^2+2*U x y z*(y-x)^2-
      6*U x y z*y*(y+z)-4*κ x y z = 0 := by
    unfold κ
    unfold cut B at hg
    linear_combination -hg
  rw [second_expand] at he
  have hi := congrArg ρ (second_identity hm hj hd hc he)
  have hv : ρ (y-x) = 0 := by rw [map_sub,hy,sub_self]
  have hu : ρ (U x y z) = (ρ x)^2 := by rw [U,add_assoc,map_pow,map_add,ht,add_zero]
  have ha : ρ (α x (y-x)) = (ρ x)^4 := by
    simp only [α,map_mul,map_add,map_pow,map_ofNat,hv]
    linear_combination 9*(ρ x)^4*h2'
  have hb : ρ (β x (y-x) (y+z)) = 0 := by
    have ht' := ht
    rw [map_add,hy] at ht'
    simp only [β,map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat,hy,ht',sub_self]
    ring
  have hd' : ρ (δ x (y-x)) = (ρ x)^6 := by
    simp only [δ,map_mul,map_add,map_pow,map_ofNat,hv]
    ring
  have he' : ρ (κ x y z) = 0 := by
    simp only [κ,H,map_sub,map_add,map_mul,map_pow,hu,hv,hy]
    rw [map_add,hy] at ht
    rw [ht]
    ring
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,ha,hb,hd',he',hu,hy] at hi
  have hh : (ρ m)^2-(ρ m)*(ρ x*ρ n)+(ρ x*ρ n)^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hx)
    linear_combination hi + ((ρ x)^7*ρ n*ρ m + (ρ x)^8*(ρ n)^2)*h2'
  obtain ⟨h0,h1⟩ := hn _ _ hh
  rcases hor with rfl | rfl
  · exact one_ne_zero ((map_one ρ).symm.trans h0)
  · rw [map_one,mul_one] at h1
    exact hx h1

set_option maxHeartbeats 1100000 in
theorem no_common [PreValuationRing R] (ρ : R →+* k) (hn : NoThird k) (h2 : (2:R) ≠ 0) (h2' : (2:k) = 0)
    {x y z : R} (hp : ρ x ≠ 0 ∨ ρ y ≠ 0 ∨ ρ z ≠ 0) (hf : F x y z = 0) :
    cut x y z ≠ 0 := by
  intro hg
  have h4 : (4:R) ≠ 0 := by rw [show (4:R) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have hc := cross x y z
  rw [hf,hg,mul_zero,mul_zero,sub_zero] at hc
  have he := (mul_eq_zero.mp hc.symm).resolve_left h4
  have ht : ρ (y+z) = 0 := by
    by_contra ht
    have hg' := congrArg ρ hg
    rw [cut_formula,map_sub,map_mul,map_pow,map_mul,map_ofNat,h2',zero_mul,sub_zero,
      map_zero] at hg'
    have hu := (mul_eq_zero.mp hg').resolve_right (pow_ne_zero 2 ht)
    rw [U,add_assoc,map_pow] at hu
    have hu' := eq_zero_of_pow_eq_zero hu
    rw [map_add] at hu'
    have hf' := congrArg ρ hf
    have hb : ρ (B x y z) = (ρ (y+z))^2 := by
      simp only [B,map_mul,map_neg,map_ofNat,map_pow,map_sub,map_add]
      linear_combination (-(ρ x)^2+(ρ y)^2+ρ y*ρ z-(ρ z)^2)*h2'
    rw [F,map_add,map_mul,hb,map_mul,map_ofNat,show (4:k) = 0 by linear_combination 2*h2',
        zero_mul,add_zero,map_zero] at hf'
    have ha := (mul_eq_zero.mp hf').resolve_right (pow_ne_zero 2 ht)
    rw [A,map_add,map_mul,map_mul] at ha
    have hr : (ρ y)^2-ρ y*(-ρ z)+(-ρ z)^2 = 0 := by
      rw [map_add] at hu' ha
      linear_combination (ρ y+ρ z)*hu' - ha
    obtain ⟨h1,h3⟩ := hn _ _ hr
    exact ht (by rw [map_add,h1,neg_eq_zero.mp h3,zero_add])
  have hp' : ρ x ≠ 0 ∨ ρ y ≠ 0 := by
    rw [map_add] at ht
    rcases hp with hp | hp | hp
    · exact Or.inl hp
    · exact Or.inr hp
    · exact Or.inr fun hh => hp (by rw [hh,zero_add] at ht; exact ht)
  have hr : ρ z = -ρ y := by rw [map_add] at ht; linear_combination ht
  have hj : (ρ y)^4 * (ρ y - ρ x)^2 = 0 := by
    have hi := congrArg ρ he
    simp only [E,U,H,A,D,map_mul,map_add,map_sub,map_pow,map_ofNat,map_zero,hr] at hi
    linear_combination hi + ((ρ y)^4*(ρ x)^2-(ρ y)^5*ρ x+
      (ρ y)^2*(ρ x)^4-2*(ρ y)^3*(ρ x)^3)*h2'
  rcases mul_eq_zero.mp hj with h | h
  · have hy := eq_zero_of_pow_eq_zero h
    exact first_branch ρ hn h2 (hp'.resolve_right (not_not.mpr hy)) hy
      (by rw [hr,hy,neg_zero]) hg he
  · have hy := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    have hx : ρ x ≠ 0 := by rcases hp' with hh | hh; exact hh; exact hy ▸ hh
    exact second_branch ρ hn h2 h2' hx hy ht hg he

end FctCubeSeven.C5.Two

/-!
An integer version of Poonen, Schaefer and Stoll, Lemma 7.8.
Only the two covariants already in Points are required. We divide
the Hessian by three, its diagonal by a further two and the gradient
by two, retaining one extra ternary factor in the middle coordinate.
The resulting j-equation is T³ c⁷ = −648 b³ S⁷. Coprimality then
excludes the unwanted valuations without the degree 21 covariant.
-/

namespace FctCubeSeven.C5.Local

variable {R : Type} [CommRing R]

structure Data (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  u : R
  v : R
  w : R

def raw (x y z : R) : Data R :=
  ⟨-2*x*y-2*x*z+2*y*z,
   3*x*y-3*x*z+3*y*z,
   x*y-x*z-y*z,
   -2*x^2+4*x*z+3*y^2-6*y*z+z^2,
   -2*x^2+4*x*y-3*y^2+2*y*z-z^2,
   2*x^2-6*x*y+2*x*z+3*y^2-z^2,
   -24*x^5+120*x^4*y-40*x^4*z-120*x^3*y^2+40*x^3*z^2+
     90*x*y^4-60*x*y^2*z^2+10*x*z^4-36*y^5-4*z^5,
   8*x^5-20*x^4*y+60*x^2*y^3-20*x^2*y*z^2-60*x*y^4+
     27*y^5-30*y^4*z+30*y^3*z^2-5*y*z^4+2*z^5,
   -8*x^5+20*x^4*z-60*x^2*y^2*z+20*x^2*z^3-20*x*z^4-
     18*y^5+45*y^4*z-30*y^2*z^3+30*y*z^4-3*z^5⟩

def S (m : Data R) :=
  m.a*m.f^2 + m.b*m.e^2 + m.c*m.d^2 - 4*m.a*m.b*m.c - m.d*m.e*m.f

def det (m : Data R) (u v w : R) :=
  u^2*(m.f^2-4*m.b*m.c) + v^2*(m.e^2-4*m.a*m.c) + w^2*(m.d^2-4*m.a*m.b) +
  2*(u*v*(2*m.c*m.d-m.e*m.f) + u*w*(2*m.b*m.e-m.d*m.f) +
    v*w*(2*m.a*m.f-m.d*m.e))

def T (m : Data R) := det m m.u (3*m.v) m.w

def big (m : Data ℚ) : Jet :=
  ⟨6*m.a,6*m.b,6*m.c,3*m.d,3*m.e,3*m.f,2*m.u,6*m.v,2*m.w⟩

theorem big_eq (x y z : ℚ) : twistJet 4 x y z = big (raw x y z) := by
  simp only [twistJet, show (4 : Fin 10).val = 4 from rfl, raw, big, qForm, vForm]
  congr 1 <;> ring

theorem big_six (m : Data ℚ) : (big m).psi6 = S m := by
  unfold big Jet.psi6 S
  ring

theorem big_fourteen (m : Data ℚ) : (big m).psi14 = 4*T m := by
  unfold big Jet.psi14 T det
  ring

def cast (m : Data ℤ) : Data R :=
  ⟨m.a,m.b,m.c,m.d,m.e,m.f,m.u,m.v,m.w⟩

theorem cast_raw (x y z : ℤ) :
    (cast (raw x y z) : Data R) = raw (x:R) (y:R) (z:R) := by
  simp only [cast, raw]
  push_cast
  rfl

theorem cast_s (m : Data ℤ) : ((S m : ℤ) : R) = S (cast m) := by
  simp only [S, cast]
  push_cast
  rfl

theorem cast_det (m : Data ℤ) (u v w : ℤ) :
    ((det m u v w : ℤ) : R) = det (cast m) (u:R) (v:R) (w:R) := by
  simp only [det, cast]
  push_cast
  rfl

theorem cast_t (m : Data ℤ) : ((T m : ℤ) : R) = T (cast m) := by
  unfold T
  rw [cast_det]
  push_cast
  rfl

theorem cross {a b c x y z : ℤ} (hs : Signed a b c)
    (hj : TwistJ 4 x y z = 1728*(b:ℚ)^3/(c:ℚ)^7) :
    S (raw x y z) ≠ 0 ∧ T (raw x y z) ≠ 0 ∧
    T (raw x y z)^3*c^7 = -648*b^3*S (raw x y z)^7 := by
  have hb := hs.2.1
  have hc := hs.2.2.1
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hn : 1728*(b:ℚ)^3/(c:ℚ)^7 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb')) (pow_ne_zero _ hc')
  dsimp only [TwistJ] at hj
  rw [big_eq, big_fourteen, big_six, show psi0 4 = -24 from rfl,
    ← cast_raw, ← cast_s, ← cast_t] at hj
  have hz : S (raw x y z) ≠ 0 := by
    intro he
    apply hn
    rw [← hj, he]
    norm_num
  have hw : T (raw x y z) ≠ 0 := by
    intro he
    apply hn
    rw [← hj, he]
    norm_num
  refine ⟨hz,hw,?_⟩
  have hz' : ((S (raw x y z) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hz
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hz'))
    (pow_ne_zero _ hc')] at hj
  suffices ((T (raw x y z) : ℤ) : ℚ)^3*(c:ℚ)^7 =
      -648*(b:ℚ)^3*((S (raw x y z) : ℤ) : ℚ)^7 by exact_mod_cast this
  linear_combination hj / 64

theorem ord_pow (p : ℕ) [Fact p.Prime] (b : ℤ) (n : ℕ) :
    padicValInt p (b^n) = n*padicValInt p b := by
  unfold padicValInt
  rw [Int.natAbs_pow, Nat.multiplicity_pow]

theorem ord_cross (p : ℕ) [hp : Fact p.Prime] {a b c s t : ℤ} (hs : Signed a b c)
    (hs' : s ≠ 0) (ht : t ≠ 0) (h : t^3*c^7 = -648*b^3*s^7) :
    3*padicValInt p t + 7*padicValInt p c =
      padicValInt p (-648) + 3*padicValInt p b + 7*padicValInt p s ∧
    (padicValInt p b = 0 ∨ padicValInt p c = 0) := by
  obtain ⟨_, hb, hc, _, _, hbc, _⟩ := hs
  have hb' : b^3 ≠ 0 := pow_ne_zero _ (by omega)
  have hc' : c^7 ≠ 0 := pow_ne_zero _ (by omega)
  constructor
  · have he := congrArg (padicValInt p) h
    rw [padicValInt.mul (pow_ne_zero _ ht) hc',
      padicValInt.mul (mul_ne_zero (by decide) hb') (pow_ne_zero _ hs'),
      padicValInt.mul (by decide) hb', ord_pow, ord_pow, ord_pow, ord_pow] at he
    exact he
  · by_cases hpb : (p:ℤ) ∣ b
    · have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
      exact Or.inr (padicValInt.eq_zero_of_not_dvd (fun hpc =>
        (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hbc'.isUnit_of_dvd' hpb hpc)))
    exact Or.inl (padicValInt.eq_zero_of_not_dvd hpb)

theorem two : padicValInt 2 (-648) = 3 := by
  change multiplicity 2 (2^3*81 : ℕ) = 3
  rw [Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬(2:ℕ) ∣ 81)]

theorem three : padicValInt 3 (-648) = 4 := by
  change multiplicity 3 (3^4*8 : ℕ) = 4
  rw [Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬(3:ℕ) ∣ 8)]

private theorem ordinary (p : ℕ) [hp : Fact p.Prime] {a b c s t : ℤ} (hs : Signed a b c)
    (hs' : s ≠ 0) (ht : t ≠ 0) (h : t^3*c^7 = -648*b^3*s^7)
    (hval : padicValInt p (-648) = 3 ∨ padicValInt p (-648) = 4) :
    (t : ZMod p) = 0 := by
  by_contra he
  have ht0 := padicValInt.eq_zero_of_not_dvd (mt (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr he)
  obtain ⟨hv, hbc⟩ := ord_cross p hs hs' ht h
  omega

private theorem dyadic : ∀ x y z : ZMod 2, T (raw x y z) = 0 → y = z := by
  decide +kernel

private theorem mod_four : ∀ x y z : ZMod 4, 2*x = 0 → 2*y = 2 → 2*z = 2 →
    Two.F x y z ≠ 0 := by
  decide +kernel

private theorem twice {x : ℤ} (h : (x : ZMod 2) = 0) :
    2*(x : ZMod 4) = 0 := by
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h
  rw [hy]
  push_cast
  rw [← mul_assoc, show (2:ZMod 4)*2 = 0 from rfl, zero_mul]

private theorem twice_odd {x : ℤ} (h : (x : ZMod 2) = 1) :
    2*(x : ZMod 4) = 2 := by
  have he := twice (x := x-1) (by simp [h])
  rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one] at he
  exact sub_eq_zero.mp he

theorem at_two {a b c x y z : ℤ} (hs : Signed a b c)
    (hf : Quartic 4 x y z = 0)
    (hj : TwistJ 4 x y z = 1728*(b:ℚ)^3/(c:ℚ)^7)
    (h2 : (x : ZMod 2) ≠ 0 ∨ (y : ZMod 2) ≠ 0 ∨ (z : ZMod 2) ≠ 0) :
    (x : ZMod 2) = 1 ∧ (y : ZMod 2) = (z : ZMod 2) := by
  obtain ⟨hs',ht,h⟩ := cross hs hj
  have he := ordinary 2 hs hs' ht h (Or.inl two)
  rw [cast_t, cast_raw] at he
  have hyz := dyadic _ _ _ he
  refine ⟨?_,hyz⟩
  have bit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases bit x with hx | hx
  · have hz : (z:ZMod 2) = 1 :=
      (bit z).resolve_left (by intro h0; simp [hx,hyz,h0] at h2)
    exfalso
    apply mod_four _ _ _ (twice hx) (twice_odd (hyz.trans hz)) (twice_odd hz)
    rw [← Two.original] at hf
    have hfi : Two.F x y z = 0 := by
      unfold Two.F Two.A Two.B Two.D at hf ⊢
      exact_mod_cast hf
    have hfm := congrArg (fun t : ℤ => (t : ZMod 4)) hfi
    unfold Two.F Two.A Two.B Two.D at hfm ⊢
    push_cast at hfm
    exact hfm
  exact hx

private theorem ternary : ∀ x y z : ZMod 3, T (raw x y z) = 0 → x = z := by
  decide +kernel

private theorem diagonal : ∀ y z : ZMod 3, z ≠ 0 →
    S (raw z y z) = 0 ∧ (raw z y z).u = 0 ∧ (raw z y z).w = 0 ∧
    ∀ u w : ZMod 3, det (raw z y z) u (raw z y z).v w ≠ 0 := by
  decide +kernel

theorem diagonal_val {x y z : ℤ} (hxz : (x : ZMod 3) = z) (hz : (z : ZMod 3) ≠ 0) :
    ((S (raw x y z) : ℤ) : ZMod 3) = 0 ∧ padicValInt 3 (T (raw x y z)) = 2 := by
  obtain ⟨hs,hu,hw,hd⟩ := diagonal y z hz
  have hr : (cast (raw x y z) : Data (ZMod 3)) = raw (z : ZMod 3) y z := by
    rw [cast_raw, hxz]
  refine ⟨by rw [cast_s,hr]; exact hs, ?_⟩
  rw [← hr] at hu hw hd
  obtain ⟨u,hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (raw x y z).u 3).mp hu
  obtain ⟨w,hw'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (raw x y z).w 3).mp hw
  let e := det (raw x y z) u (raw x y z).v w
  have he : (e : ZMod 3) ≠ 0 := by
    dsimp only [e]
    rw [cast_det]
    exact hd u w
  have hv : padicValInt 3 e = 0 :=
    padicValInt.eq_zero_of_not_dvd (mt (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mpr he)
  have he' : e ≠ 0 := fun h => he (by rw [h, Int.cast_zero])
  have h9 : T (raw x y z) = (3:ℤ)^2*e := by
    norm_num only [Nat.cast_ofNat] at hu' hw'
    unfold T
    rw [hu',hw']
    dsimp only [e,det]
    ring
  rw [h9, padicValInt.mul (by decide) he', hv, ord_pow]
  have hp : padicValInt 3 3 = 1 := padicValInt.self (by decide : 1 < 3)
  rw [hp]

theorem at_three {a b c x y z : ℤ} (hs : Signed a b c)
    (hj : TwistJ 4 x y z = 1728*(b:ℚ)^3/(c:ℚ)^7)
    (h3 : (x : ZMod 3) ≠ 0 ∨ (y : ZMod 3) ≠ 0 ∨ (z : ZMod 3) ≠ 0) :
    (x : ZMod 3) = 0 ∧ (y : ZMod 3) ≠ 0 ∧ (z : ZMod 3) = 0 := by
  obtain ⟨hs',ht,h⟩ := cross hs hj
  have he := ordinary 3 hs hs' ht h (Or.inr three)
  rw [cast_t, cast_raw] at he
  have hxz := ternary _ _ _ he
  by_cases hz : (z : ZMod 3) = 0
  · simpa [hxz,hz] using h3
  obtain ⟨hs0,ht2⟩ := diagonal_val hxz hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hs0
  have hv0 : padicValInt 3 (S (raw x y z)) ≠ 0 := by
    intro hv
    exact ((padicValInt.eq_zero_iff.mp hv).resolve_left (by decide) |>.resolve_left hs') hd
  obtain ⟨hv,hbc⟩ := ord_cross 3 hs hs' ht h
  rw [three, ht2] at hv
  omega

theorem subset {a b c x y z : ℤ} (hs : Signed a b c)
    (hf : Quartic 4 x y z = 0)
    (hj : TwistJ 4 x y z = 1728*(b:ℚ)^3/(c:ℚ)^7)
    (h2 : (x : ZMod 2) ≠ 0 ∨ (y : ZMod 2) ≠ 0 ∨ (z : ZMod 2) ≠ 0)
    (h3 : (x : ZMod 3) ≠ 0 ∨ (y : ZMod 3) ≠ 0 ∨ (z : ZMod 3) ≠ 0) :
    ((x : ZMod 2) = 1 ∧ (y : ZMod 2) = (z : ZMod 2)) ∧
    ((x : ZMod 3) = 0 ∧ (y : ZMod 3) ≠ 0 ∧ (z : ZMod 3) = 0) :=
  ⟨at_two hs hf hj h2, at_three hs hj h3⟩

end FctCubeSeven.C5.Local

/-!
A septic cut replacing the component computation in Poonen,
Schaefer and Stoll, section 13.2. Its zeros force residue degree
divisible by seven at three. The same irreducible septic governs
both smooth components. No regular model is required.
-/

namespace FctCubeSeven.C5.Three

variable {R : Type*} [CommRing R]

def B (x y z : R) := (x-z)^2*y+x*z*(x+z)
def C (x y z : R) := -x^3*y-x^3*z+3*x^2*y*z+x*y^3-3*x*y^2*z+y^3*z
def F (x y z : R) := (x-z)*B x y z+3*C x y z
def M (x y z : R) :=
  x^4-x^3*z-x^2*y^2+x^2*y*z-x*y^3-x*y^2*z-x*y*z^2-x*z^3+y^4-y^3*z+y^2*z^2+z^4
def N (y z : R) := -y^4*z-y^3*z^2-z^5
def W (y z : R) := y^5*z^2-y^4*z^3-y^3*z^4-y^2*z^5+y*z^6
def P (x y z : R) := 2*(x^2+z^2)*y^4+(x-z)^2*M x y z
def Q (x y z : R) :=
  (-3*x*y^2+4*x*y*z-5*x*z^2+4*y^3-3*y^2*z+3*z^3)*y^4+(x-z)^2*N y z+9*W y z
def D (x y z : R) :=
  (2*x^3*y+2*x^3*z-2*x^2*y*z+4*x^2*z^2-5*x*y^3+7*x*y^2*z-5*x*y*z^2+
    3*x*z^3+4*y^4-5*y^3*z+3*y*z^3)*y^4-C x y z*M x y z+B x y z*N y z
def T (x y z : R) := C x y z^2*D x y z+B x y z^3*W y z
def cut (x y z : R) := (x-z)*P x y z+3*Q x y z
def septic (y z : R) := y^7-y^6*z-y^5*z^2+y^2*z^5-z^7

theorem original (x y z : R) : F x y z = Two.F x y z := by
  unfold F B C Two.F Two.A Two.B Two.D
  ring

set_option maxHeartbeats 1400000 in
theorem cross (x y z : R) :
    B x y z*Q x y z - C x y z*P x y z = (x-z)^2*D x y z + 9*B x y z*W y z := by
  unfold Q P D C B
  ring

theorem norm_cut (x y z : R) (hf : F x y z = 0) :
    B x y z^3*cut x y z = 27*T x y z := by
  unfold cut T
  unfold F at hf
  linear_combination 3*(B x y z)^2*cross x y z +
    ((B x y z)^2*P x y z+3*((x-z)*B x y z-3*C x y z)*D x y z)*hf

variable {k : Type*} [Field k]

set_option maxHeartbeats 3500000 in
theorem period (h3 : (3:k) = 0) {r : k} (hp : r^7-r^6-r^5+r^2-1 = 0) :
    Function.minimalPeriod (fun x : k => x^3) r = 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime_iff.mpr
  have hn : r^3 ≠ r := by
    intro h
    apply (one_ne_zero : (1:k) ≠ 0)
    linear_combination -hp + (r^4-r^3-r)*h
  have h2 : (r^3)^3 = -r^5-r^4-r^3-r^2+r-1 := by
    linear_combination (r^2+r+2)*hp +
      (r^6+r^5+1)*h3
  have h3' : (-r^5-r^4-r^3-r^2+r-1)^3 = -r^6-r^2+r := by
    linear_combination (-r^8-4*r^7-11*r^6-25*r^5-45*r^4-78*r^3-126*r^2-197*r-311)*hp +
      (-158*r^6-87*r^5+26*r^4+41*r^3+60*r^2-65*r-104)*h3
  have h4 : (-r^6-r^2+r)^3 = r^6-r^4+r^3-r^2+r := by
    linear_combination (-r^11-r^10-2*r^9-3*r^8-8*r^7-7*r^6-14*r^5-20*r^4-35*r^3-43*r^2-77*r-114)*hp +
      (-60*r^6-30*r^5+7*r^4+14*r^3+24*r^2-26*r-38)*h3
  have h5 : (r^6-r^4+r^3-r^2+r)^3 = r^6-r^5-r^4+r^2+r+1 := by
    linear_combination (r^11+r^10-r^9+3*r^8+2*r^7+r^6+10*r^5+4*r^4+15*r^3+20*r^2+28*r+52)*hp +
      (22*r^6+18*r^5-6*r^4-4*r^3-11*r^2+9*r+17)*h3
  have h6 : (r^6-r^5-r^4+r^2+r+1)^3 = -r^6-r^5-r^3-r^2+r+1 := by
    linear_combination (r^11-2*r^10-r^9+2*r^8+4*r^7-r^6-2*r^5-4*r^4-r^3+2*r^2+7*r+6)*hp +
      (2*r^6-r^4+r^2+3*r+2)*h3
  have h7 : (-r^6-r^5-r^3-r^2+r+1)^3 = r := by
    linear_combination (-r^11-4*r^10-8*r^9-16*r^8-33*r^7-54*r^6-80*r^5-127*r^4-195*r^3-283*r^2-428*r-667)*hp +
      (-341*r^6-183*r^5+50*r^4+75*r^3+128*r^2-142*r-222)*h3

  refine ⟨?_,hn⟩
  change ((((((r^3)^3)^3)^3)^3)^3)^3 = r
  rw [h2,h3',h4,h5,h6,h7]

theorem free [Fintype k] {f : ℕ} (hc : Fintype.card k = 3^f) (hf : ¬ 7 ∣ f)
    (h3 : (3:k) = 0) (a b : k) (hb : b ≠ 0) : septic a b ≠ 0 := by
  intro he
  unfold septic at he
  have hp : (a/b)^7-(a/b)^6-(a/b)^5+(a/b)^2-1 = 0 := by
    field_simp
    linear_combination he
  have hi (n : ℕ) : (fun x : k => x^3)^[n] (a/b) = (a/b)^(3^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ (3 : ℕ) n,pow_mul]
  have hx : Function.IsPeriodicPt (fun x : k => x^3) f (a/b) := by
    change (fun x : k => x^3)^[f] (a/b) = a/b
    rw [hi,← hc,FiniteField.pow_card]
  exact hf ((period h3 hp) ▸ hx.minimalPeriod_dvd)

set_option maxHeartbeats 1600000 in
theorem first_factor (h3 : (3:k) = 0) (y z : k) :
    T z y z = z^2*(septic (y+z) z)^2 := by
  unfold T D M N W B C septic
  linear_combination (5*y^14*z^2-36*y^13*z^3+68*y^12*z^4-222*y^11*z^5+72*y^10*z^6-362*y^9*z^7+56*y^8*z^8-
      118*y^7*z^9+92*y^6*z^10+34*y^5*z^11+2*y^4*z^12+8*y^3*z^13-13*y^2*z^14+4*y*z^15-z^16)*h3

set_option maxHeartbeats 1700000 in
theorem second_factor (h3 : (3:k) = 0) (t y z : k) (hb : B (t+z) y z = 0) :
    P (t+z) y z * t^8 = (septic z t)^2 := by
  unfold P M septic
  unfold B at hb
  linear_combination (-t^10*y+2*t^10*z-t^9*y^2-2*t^9*y*z+6*t^9*z^2+3*t^8*y^3-5*t^8*y^2*z+7*t^8*y*z^2+t^8*z^3+
      4*t^7*y^3*z-13*t^7*y^2*z^2+30*t^7*y*z^3-47*t^7*z^4+4*t^6*y^3*z^2-22*t^6*y^2*z^3+
      71*t^6*y*z^4-175*t^6*z^5-20*t^5*y^2*z^4+112*t^5*y*z^5-385*t^5*z^6-8*t^4*y^2*z^5+
      112*t^4*y*z^6-590*t^4*z^7+64*t^3*y*z^7-624*t^3*z^8+16*t^2*y*z^8-432*t^2*z^9-176*t*z^10-
      32*z^11)*hb +
    (t^13*z+t^12*z^2-4*t^11*z^3-8*t^10*z^4+10*t^9*z^5+104*t^8*z^6+336*t^7*z^7+699*t^6*z^8+
      1054*t^5*z^9+1161*t^4*z^10+906*t^3*z^11+475*t^2*z^12+150*t*z^13+21*z^14)*h3

theorem no_common [IsDomain R] [Fintype k] (ρ : R →+* k) {f : ℕ}
    (hc : Fintype.card k = 3^f) (hd : ¬ 7 ∣ f)
    (h3 : (3:R) ≠ 0) (h3' : (3:k) = 0)
    {x y z : R} (hp : ρ x ≠ 0 ∨ ρ y ≠ 0 ∨ ρ z ≠ 0)
    (hf : F x y z = 0) : cut x y z ≠ 0 := by
  intro hg
  have hi := norm_cut x y z hf
  have h27 : (27:R) ≠ 0 := by
    rw [show (27:R) = 3^3 by ring]
    exact pow_ne_zero 3 h3
  rw [hg,mul_zero] at hi
  have ha := (mul_eq_zero.mp hi.symm).resolve_left h27
  by_cases hs : ρ x = ρ z
  · have hz : ρ z = 0 := by
      by_contra hz
      have he : T (ρ z) (ρ y) (ρ z) = 0 := by
        have hi' := congrArg ρ ha
        simp only [T,D,M,N,W,B,C,map_add,map_neg,map_sub,map_mul,map_ofNat,
          map_pow,map_zero,hs] at hi' ⊢
        exact hi'
      rw [first_factor h3'] at he
      exact mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 (free hc hd h3' _ _ hz)) he
    have hx := hs.trans hz
    have hy := (hp.resolve_left (not_not.mpr hx)).resolve_right (not_not.mpr hz)
    have hb : ρ (B x y z) = 0 := by simp [B,hx,hz]
    have hq : ρ (Q x y z) = (ρ y)^7 := by
      simp only [Q,N,W,map_mul,map_add,map_pow,map_sub,map_ofNat,map_neg,hx,hz]
      linear_combination (ρ y)^7*h3'
    have hv : ρ (D x y z) = (ρ y)^8 := by
      simp only [D,C,B,M,N,map_mul,map_add,map_pow,map_sub,map_ofNat,map_neg,hx,hz]
      linear_combination (ρ y)^8*h3'
    have hq' : Q x y z ≠ 0 := fun h => pow_ne_zero 7 hy
      (hq.symm.trans (by rw [h,map_zero]))
    have hne : x-z ≠ 0 := by
      intro he
      rw [cut,he,zero_mul,zero_add] at hg
      exact mul_ne_zero h3 hq' hg
    have hl : B x y z*Q x y z-C x y z*P x y z = 0 := by
      apply mul_left_cancel₀ hne
      unfold F at hf
      unfold cut at hg
      linear_combination Q x y z*hf - C x y z*hg
    have hm : (Q x y z)^2*D x y z+B x y z*(P x y z)^2*W y z = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hne)
      rw [cross] at hl
      unfold cut at hg
      linear_combination (Q x y z)^2*hl +
        B x y z*W y z*((x-z)*P x y z-3*Q x y z)*hg
    have hmr := congrArg ρ hm
    simp only [map_add,map_mul,map_pow,map_zero,hb,hq,hv,zero_mul,add_zero] at hmr
    exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 7 hy)) (pow_ne_zero 8 hy) hmr
  · have ht := sub_ne_zero.mpr hs
    have hb : B (ρ x-ρ z+ρ z) (ρ y) (ρ z) = 0 := by
      rw [sub_add_cancel]
      have hi' := congrArg ρ hf
      rw [F,map_add,map_mul,map_sub,map_mul,map_ofNat,h3',zero_mul,add_zero,map_zero] at hi'
      have hb' := (mul_eq_zero.mp hi').resolve_left ht
      simpa only [B,map_mul,map_sub,map_pow,map_add] using hb'
    have hpr : P (ρ x) (ρ y) (ρ z) = 0 := by
      have hi' := congrArg ρ hg
      rw [cut,map_add,map_mul,map_sub,map_mul,map_ofNat,h3',zero_mul,add_zero,map_zero] at hi'
      have hp' := (mul_eq_zero.mp hi').resolve_left ht
      simpa only [P,M,map_mul,map_sub,map_pow,map_add,map_ofNat] using hp'
    have he := second_factor h3' _ _ _ hb
    rw [sub_add_cancel,hpr,zero_mul] at he
    exact pow_ne_zero 2 (free hc hd h3' _ _ ht) he.symm

end FctCubeSeven.C5.Three

/-!
Local values for the bad-prime characters in the C5 sieve.
The quartic and septic cuts avoid the regular model computations in
Poonen, Schaefer and Stoll, sections 13.2 and 13.3. The values below
are evaluated on integer coordinates and use the actual j identity.
Descending them through principal divisors is a separate step.
-/

namespace FctCubeSeven.C5.Bad

theorem dyadic_free {k : Type*} [Field k] [Fintype k] {f : ℕ}
    (hc : Fintype.card k = 2^f) (hf : ¬ 2 ∣ f) (h2 : (2:k) = 0) : Two.NoThird k := by
  apply Two.noThird_of_no_root
  intro a ha
  have hp : Function.minimalPeriod (fun x : k => x^2) a = 2 := by
    apply Function.minimalPeriod_eq_prime_iff.mpr
    constructor
    · change (a^2)^2 = a
      linear_combination (a^2-a)*ha
    · change ¬ a^2 = a
      intro h
      apply (one_ne_zero : (1:k) ≠ 0)
      linear_combination ha - h - a*h2
  have hi (n : ℕ) : (fun x : k => x^2)^[n] a = a^(2^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ (2 : ℕ) n,pow_mul]
  have hx : Function.IsPeriodicPt (fun x : k => x^2) f a := by
    change (fun x : k => x^2)^[f] a = a
    rw [hi,← hc,FiniteField.pow_card]
  exact hf (hp ▸ hx.minimalPeriod_dvd)

noncomputable def chi (x y z : ℤ) : ZMod 2 := (padicValInt 2 (Two.cut x y z) : ZMod 2) - 1
noncomputable def psi (x y z : ℤ) : ZMod 7 := (padicValInt 3 (Three.cut x y z) : ZMod 7)

theorem ord {p k : ℕ} [Fact p.Prime] {v : ℤ}
    (hl : (v : ZMod (p^k)) = 0) (hu : (v : ZMod (p^(k+1))) ≠ 0) :
    padicValInt p v = k := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,padicValInt_dvd_iff] at hl
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,padicValInt_dvd_iff] at hu
  omega

private theorem mod_pow {m n : ℕ} (h : m ∣ n) (x : ℤ) :
    ((x : ZMod n).cast : ZMod m) = x := ZMod.cast_intCast h x

set_option maxHeartbeats 4000000 in
private theorem binary :
    ∀ x y z : ZMod 16, (x.cast : ZMod 2) = 1 → (y.cast : ZMod 2) = z.cast →
      Two.F x y z = 0 →
      (((Two.cut x y z).cast : ZMod 2) = 0 ∧ ((Two.cut x y z).cast : ZMod 4) ≠ 0) ∨
      (((Two.cut x y z).cast : ZMod 8) = 0 ∧ Two.cut x y z ≠ 0) := by
  decide +kernel

private theorem ternary :
    ∀ x y z : ZMod 9, (x.cast : ZMod 3) = 0 → (y.cast : ZMod 3) ≠ 0 →
      (z.cast : ZMod 3) = 0 →
      ((Three.cut x y z).cast : ZMod 3) = 0 ∧ Three.cut x y z ≠ 0 := by
  decide +kernel

theorem chi_ord {x y z : ℤ} (hf : Two.F x y z = 0)
    (hx : (x : ZMod 2) = 1) (hy : (y : ZMod 2) = (z : ZMod 2)) :
    padicValInt 2 (Two.cut x y z) = 1 ∨ padicValInt 2 (Two.cut x y z) = 3 := by
  have h := binary x y z
  rw [mod_pow (by decide : 2 ∣ 16) x,mod_pow (by decide : 2 ∣ 16) y,
    mod_pow (by decide : 2 ∣ 16) z] at h
  have hv : Two.F (x : ZMod 16) y z = 0 := by
    have e := congrArg (fun a : ℤ => (a : ZMod 16)) hf
    unfold Two.F Two.A Two.B Two.D at e ⊢
    push_cast at e
    exact e
  have hu : Two.cut (x : ZMod 16) y z = ((Two.cut x y z : ℤ) : ZMod 16) := by
    unfold Two.cut Two.U Two.B Two.H
    push_cast
    rfl
  specialize h hx hy hv
  rw [hu, mod_pow (by decide : 2 ∣ 16), mod_pow (by decide : 4 ∣ 16),
    mod_pow (by decide : 8 ∣ 16)] at h
  exact h.imp (fun e => ord (p := 2) (k := 1) e.1 e.2)
    (fun e => ord (p := 2) (k := 3) e.1 e.2)

theorem psi_ord {x y z : ℤ} (hx : (x : ZMod 3) = 0)
    (hy : (y : ZMod 3) ≠ 0) (hz : (z : ZMod 3) = 0) :
    padicValInt 3 (Three.cut x y z) = 1 := by
  have h := ternary x y z
  rw [mod_pow (by decide : 3 ∣ 9) x,mod_pow (by decide : 3 ∣ 9) y,
    mod_pow (by decide : 3 ∣ 9) z] at h
  have hu : Three.cut (x : ZMod 9) y z = ((Three.cut x y z : ℤ) : ZMod 9) := by
    unfold Three.cut Three.P Three.Q Three.M Three.N Three.W
    push_cast
    rfl
  specialize h hx hy hz
  rw [hu,mod_pow (by decide : 3 ∣ 9)] at h
  exact ord (p := 3) (k := 1) h.1 h.2

theorem required {a b c x y z : ℤ} (hs : Signed a b c)
    (hf : Quartic 4 x y z = 0)
    (hj : TwistJ 4 x y z = 1728*(b:ℚ)^3/(c:ℚ)^7)
    (h2 : (x : ZMod 2) ≠ 0 ∨ (y : ZMod 2) ≠ 0 ∨ (z : ZMod 2) ≠ 0)
    (h3 : (x : ZMod 3) ≠ 0 ∨ (y : ZMod 3) ≠ 0 ∨ (z : ZMod 3) ≠ 0) :
    chi x y z = 0 ∧ psi x y z = 1 := by
  obtain ⟨⟨hx,hy⟩,hh⟩ := Local.subset hs hf hj h2 h3
  have hv : Two.F x y z = 0 := by
    rw [← Two.original] at hf
    unfold Two.F Two.A Two.B Two.D at hf ⊢
    exact_mod_cast hf
  unfold chi psi
  rw [psi_ord hh.1 hh.2.1 hh.2.2]
  rcases chi_ord hv hx hy with h | h <;> rw [h] <;> decide +kernel

theorem known :
    (chi 1 0 0,chi 0 1 0,chi 0 0 1,chi 1 1 1) = (0,1,1,0) ∧
    (psi 1 0 0,psi 0 1 0,psi 0 0 1,psi 1 1 1) = (0,1,0,3) := by
  unfold chi psi
  rw [ord (p := 2) (k := 1) (v := Two.cut 1 0 0) (by decide) (by decide),
    ord (p := 2) (k := 0) (v := Two.cut 0 1 0) (by decide) (by decide),
    ord (p := 2) (k := 0) (v := Two.cut 0 0 1) (by decide) (by decide),
    ord (p := 2) (k := 3) (v := Two.cut 1 1 1) (by decide) (by decide),
    ord (p := 3) (k := 0) (v := Three.cut 1 0 0) (by decide) (by decide),
    ord (p := 3) (k := 1) (v := Three.cut 0 1 0) (by decide) (by decide),
    ord (p := 3) (k := 0) (v := Three.cut 0 0 1) (by decide) (by decide),
    ord (p := 3) (k := 3) (v := Three.cut 1 1 1) (by decide) (by decide)]
  decide +kernel

end FctCubeSeven.C5.Bad

/-!
Arithmetic of the closed points in the two cuts for curve C5.
For each of the two cuts the corresponding prime valuation of
the norm of every algebraic integer in a field of definition
is divisible by the required character order. The proof localizes
the projective coordinates at each maximal ideal before reducing.
This is the norm calculation needed on the second side of the
reciprocity identity in the sieve from Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.C5.CutNorm

def place (b : Bool) : ℕ := if b then 2 else 3
def order (b : Bool) : ℕ := if b then 2 else 7

variable {R S : Type*} [CommRing R] [CommRing S]

def cut (b : Bool) (x y z : R) := if b then Two.cut x y z else Three.cut x y z

theorem scale_F (x y z d : R) : Two.F (d*x) (d*y) (d*z) = d^4*Two.F x y z := by
  unfold Two.F Two.A Two.B Two.D
  ring

set_option maxHeartbeats 1100000 in
theorem scale_cut (b : Bool) (x y z d : R) :
    cut b (d*x) (d*y) (d*z) = d^(if b then 4 else 7 : ℕ)*cut b x y z := by
  cases b
  · simp only [cut,Bool.false_eq_true,ite_false,Three.cut,Three.P,Three.M,Three.Q,Three.N,Three.W]
    ring
  · simp only [cut,ite_true,Two.cut,Two.U,Two.B,Two.H]
    ring

theorem map_F (g : S →+* R) (x y z : S) :
    g (Two.F x y z) = Two.F (g x) (g y) (g z) := by
  simp only [Two.F,Two.A,Two.B,Two.D,map_sub,map_add,map_mul,map_neg,map_pow,map_ofNat]

theorem map_cut (g : S →+* R) (b : Bool) (x y z : S) :
    g (cut b x y z) = cut b (g x) (g y) (g z) := by
  cases b <;> simp only [cut,Bool.false_eq_true,ite_true,ite_false,Two.cut,Two.U,Two.B,Two.H,
    Three.cut,Three.P,Three.M,Three.Q,Three.N,Three.W,map_sub,map_add,map_mul,map_neg,
    map_pow,map_ofNat]


def denominator (b : Bool) (x y z : R) :=
  if b then ((x-y)^2-(x-y)*z+z^2)^2 else Three.septic (x-y) z

def hit (b : Bool) (x y z : R) := cut b x y z = 0 ∨ denominator b x y z = 0

theorem scale_den (b : Bool) (x y z d : R) :
    denominator b (d*x) (d*y) (d*z) = d^(if b then 4 else 7 : ℕ)*denominator b x y z := by
  cases b <;> simp only [denominator,Bool.false_eq_true,ite_false,ite_true,Three.septic] <;> ring

theorem map_den (g : S →+* R) (b : Bool) (x y z : S) :
    g (denominator b x y z) = denominator b (g x) (g y) (g z) := by
  cases b <;> simp only [denominator,Bool.false_eq_true,ite_true,ite_false,Three.septic,
    map_sub,map_add,map_mul,map_pow]

theorem den_ne {k : Type*} [Field k] [Fintype k] {b : Bool} {n : ℕ}
    (hc : Fintype.card k = place b ^ n) (hk : (place b : k) = 0) (hd : ¬ order b ∣ n)
    {x y z : k} (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hf : Two.F x y z = 0) :
    denominator b x y z ≠ 0 := by
  intro hg
  have h : x-y = 0 ∧ z = 0 := by
    cases b
    · simp only [place,order,denominator,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at hc hk hd hg
      have hz : z = 0 := by
        by_contra hz
        exact Three.free hc hd hk _ _ hz hg
      rw [hz] at hg
      have ha : (x-y)^7 = 0 := by simpa [Three.septic] using hg
      exact ⟨eq_zero_of_pow_eq_zero ha,hz⟩
    · simp only [place,order,denominator,ite_true,Nat.cast_ofNat] at hc hk hd hg
      exact Bad.dyadic_free hc hd hk _ _ (eq_zero_of_pow_eq_zero hg)
  rw [sub_eq_zero.mp h.1,h.2] at hf hp
  have hy : y^4 = 0 := by
    unfold Two.F Two.A Two.B Two.D at hf
    linear_combination hf
  simp [eq_zero_of_pow_eq_zero hy] at hp

theorem den_unit (b : Bool) {x y z : ℤ} (hf : Two.F x y z = 0)
    (hp : (x : ZMod (place b)) ≠ 0 ∨ (y : ZMod (place b)) ≠ 0 ∨
      (z : ZMod (place b)) ≠ 0) :
    padicValInt (place b) (denominator b x y z) = 0 := by
  have : Fact (place b).Prime := ⟨by cases b <;> decide⟩
  let ρ := Int.castRingHom (ZMod (place b))
  have hf' : Two.F (ρ x) (ρ y) (ρ z) = 0 := by rw [← map_F,hf,map_zero]
  have hk : (place b : ZMod (place b)) = 0 := ZMod.natCast_self _
  have hc : Fintype.card (ZMod (place b)) = place b ^ 1 := by rw [ZMod.card,pow_one]
  have hd := den_ne hc hk (by cases b <;> decide) hp hf'
  apply padicValInt.eq_zero_of_not_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ρ (denominator b x y z) ≠ 0
  rw [map_den]
  exact hd

theorem primitive [PreValuationRing R] (x y z : R) :
    ∃ d r s t : R, x = d*r ∧ y = d*s ∧ z = d*t ∧ (r = 1 ∨ s = 1 ∨ t = 1) := by
  obtain ⟨a,m,n,hx,hy,ho⟩ := Two.directions x y
  obtain ⟨d,u,v,ha,hz,hu⟩ := Two.directions a z
  refine ⟨d,u*m,u*n,v,by rw [hx,ha,mul_assoc],by rw [hy,ha,mul_assoc],hz,?_⟩
  rcases hu with rfl | rfl
  · simpa only [one_mul] using (show m = 1 ∨ n = 1 ∨ v = 1 from
      ho.imp_right Or.inl)
  · exact .inr (.inr rfl)

theorem local_degree [IsDomain R] [PreValuationRing R]
    {k : Type*} [Field k] [Fintype k] (ρ : R →+* k)
    {b : Bool} {n : ℕ} (hc : Fintype.card k = place b ^ n)
    (hr : (place b : R) ≠ 0) (hk : (place b : k) = 0)
    {x y z : R} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    order b ∣ n := by
  obtain ⟨d,r,s,t,hx,hy,hz,ho⟩ := primitive x y z
  have hd : d ≠ 0 := by
    intro hd
    simp only [hx,hy,hz,hd,zero_mul,ne_eq,not_true_eq_false,or_self] at hn
  have hp : ρ r ≠ 0 ∨ ρ s ≠ 0 ∨ ρ t ≠ 0 := by
    rcases ho with he | he | he
    · exact Or.inl (by rw [he,map_one]; exact one_ne_zero)
    · exact Or.inr (Or.inl (by rw [he,map_one]; exact one_ne_zero))
    · exact Or.inr (Or.inr (by rw [he,map_one]; exact one_ne_zero))
  rw [hx,hy,hz,scale_F] at hf
  rw [hit,hx,hy,hz,scale_cut,scale_den] at hg
  have he := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hd)
  by_contra hd'
  have hv : cut b r s t = 0 := by
    rcases hg with hg|hg
    · exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hd)
    have hz := (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hd)
    have hf' : Two.F (ρ r) (ρ s) (ρ t) = 0 := by rw [← map_F,he,map_zero]
    exact False.elim (den_ne hc hk hd' hp hf' (by rw [← map_den,hz,map_zero]))
  cases b
  · simp only [place,order,cut,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at hc hr hk hd' hv
    exact Three.no_common ρ hc hd' hr hk hp ((Three.original _ _ _).trans he) hv
  · simp only [place,order,cut,ite_true,Nat.cast_ofNat] at hc hr hk hd' hv
    exact Two.no_common ρ (Bad.dyadic_free hc hd' hk) hr hk hp he hv

variable [IsDedekindDomain S] [CharZero S]
    [Module.Free ℤ S] [Module.Finite ℤ S]

omit [Module.Free ℤ S] [Module.Finite ℤ S] in
theorem ideal_degree (I : Ideal S) [I.IsMaximal] (hi : I ≠ ⊥)
    {b : Bool} {n : ℕ} (hc : I.absNorm = place b ^ n)
    (hp : ((place b : ℕ) : S) ∈ I)
    {x y z : S} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    order b ∣ n := by
  let T := Localization.AtPrime I
  let g := algebraMap S T
  have gi : Function.Injective g := IsLocalization.injective T I.primeCompl_le_nonZeroDivisors
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hi T
  let := Ideal.Quotient.field I
  have hi' : I.absNorm ≠ 0 := by
    rw [hc]
    exact pow_ne_zero n
      (show place b ≠ 0 by cases b <;> decide)
  have := (Ideal.absNorm_ne_zero_iff I).mp hi'
  let := Fintype.ofFinite (S ⧸ I)
  let ρ : T →+* (S ⧸ I) := IsLocalization.lift (M := I.primeCompl)
    (g := Ideal.Quotient.mk I) (fun y => isUnit_iff_ne_zero.mpr
      (mt Ideal.Quotient.eq_zero_iff_mem.mp y.2))
  have hr : (place b : T) ≠ 0 := by
    have h : (place b : S) ≠ 0 := Nat.cast_ne_zero.mpr (by cases b <;> decide)
    rw [← map_natCast g]
    exact (map_ne_zero_iff g gi).mpr h
  have hk : (place b : S ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at hc
  have hn' : g x ≠ 0 ∨ g y ≠ 0 ∨ g z ≠ 0 := by
    simpa only [map_ne_zero_iff g gi] using hn
  apply local_degree ρ hc hr hk hn'
  · rw [← map_F,hf,map_zero]
  · rw [hit,← map_cut,← map_den]
    exact hg.imp (fun h => by rw [h,map_zero]) (fun h => by rw [h,map_zero])

theorem ideal_ord (I : Ideal S) {b : Bool}
    {x y z : S} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    order b ∣ multiplicity (place b) I.absNorm := by
  have hp : Fact (place b).Prime := ⟨by cases b <;> decide⟩
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hi =>
    obtain rfl : I = ⊤ := by simpa using hi
    simp
  | h₃ J P _ hP ih =>
    rw [map_mul]
    by_cases hJ : J.absNorm = 0
    · simp [hJ]
    have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    obtain ⟨q,n,_,hqP,hq,hc⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    rw [hc,Nat.multiplicity_mul (pow_ne_zero n hq.ne_zero) hJ]
    apply dvd_add _ ih
    by_cases he : place b = q
    · subst q
      rw [Nat.multiplicity_prime_pow]
      exact ideal_degree P hP.ne_zero hc hqP hn hf hg
    have : Fact q.Prime := ⟨hq⟩
    rw [multiplicity_prime_prime_pow n he]
    exact dvd_zero _

theorem integral_norm (a : S) {b : Bool}
    {x y z : S} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    order b ∣ padicValInt (place b) (Algebra.norm ℤ a) := by
  unfold padicValInt
  rw [← Ideal.absNorm_span_singleton]
  exact ideal_ord _ hn hf hg

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem clear_three (x y z : K) :
    ∃ (d : K) (r s t : 𝓞 K), d ≠ 0 ∧ (r : K) = d*x ∧ (s : K) = d*y ∧ (t : K) = d*z := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain ⟨c,d,hd,hy⟩ := IsFractionRing.div_surjective (𝓞 K) y
  obtain ⟨e,f,hf,hz⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hb' := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hb)
  have hd' := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd)
  have hf' := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hf)
  refine ⟨(b:K)*d*f,a*d*f,b*c*f,b*d*e,mul_ne_zero (mul_ne_zero hb' hd') hf',?_⟩
  change (a:K)/b = x at hx
  change (c:K)/d = y at hy
  change (e:K)/f = z at hz
  rw [← hx,← hy,← hz]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem field_norm (v : K) {b : Bool}
    {x y z : K} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ v) := by
  have : Fact (place b).Prime := ⟨by cases b <;> decide⟩
  obtain ⟨d,r,s,t,hd,hr,hs,ht⟩ := clear_three x y z
  let g := algebraMap (𝓞 K) K
  have gi : Function.Injective g := IsFractionRing.injective (𝓞 K) K
  change g r = d*x at hr
  change g s = d*y at hs
  change g t = d*z at ht
  have h0 : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 := by
    rw [← map_ne_zero_iff g gi,← map_ne_zero_iff g gi,← map_ne_zero_iff g gi,hr,hs,ht]
    exact hn.imp (mul_ne_zero hd) (Or.imp (mul_ne_zero hd) (mul_ne_zero hd))
  have h1 : Two.F r s t = 0 := by
    apply gi
    rw [map_F,hr,hs,ht,scale_F,hf,mul_zero,map_zero]
  have h2 : hit b r s t := by
    rcases hg with hg | hg
    · exact Or.inl (gi (by rw [map_cut,hr,hs,ht,scale_cut,hg,mul_zero,map_zero]))
    · exact Or.inr (gi (by rw [map_den,hr,hs,ht,scale_den,hg,mul_zero,map_zero]))
  have hi (a : 𝓞 K) : (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ (a : K)) := by
    rw [← Algebra.coe_norm_int,padicValRat.of_int,Int.natCast_dvd_natCast]
    exact integral_norm a h0 h1 h2
  by_cases hv : v = 0
  · rw [hv,Algebra.norm_zero,padicValRat.zero]
    exact dvd_zero _
  obtain ⟨a,c,hc,he⟩ := IsFractionRing.div_surjective (𝓞 K) v
  change (a:K)/c = v at he
  rw [← he] at hv ⊢
  have ha : (a:K) ≠ 0 := by
    intro ha
    exact hv (by rw [ha,zero_div])
  have hc' := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hc)
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,← div_eq_mul_inv,
    padicValRat.div (Algebra.norm_ne_zero_iff.mpr ha) (Algebra.norm_ne_zero_iff.mpr hc')]
  exact dvd_sub (hi a) (hi c)

end FctCubeSeven.C5.CutNorm

/-!
Norm divisibility on all finite rational algebras supported on
the two cuts of C5. Nilpotents are allowed, so a non-transversal
intersection does not require a separate multiplicity argument.
The determinant proof passes through simple factors of the regular
module. Source for the sieve problem: Poonen, Schaefer and Stoll,
sections 13.2 and 13.3.
-/

namespace FctCubeSeven.C5.CutNorm

variable {A M : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup M] [Module A M]

private theorem mul_dvd {p : ℕ} [Fact p.Prime] {d : ℤ} {x y : ℚ}
    (hx : d ∣ padicValRat p x) (hy : d ∣ padicValRat p y) :
    d ∣ padicValRat p (x*y) := by
  by_cases h : x = 0
  · simp [h]
  by_cases h' : y = 0
  · simp [h']
  rw [padicValRat.mul h h']
  exact dvd_add hx hy

private theorem simple_det [Module ℚ M] [IsScalarTower ℚ A M] [SMulCommClass A ℚ M]
    [hm : IsSimpleModule A M] (a : A) {p : ℕ} {d : ℤ}
    (h : ∀ I : Ideal A, I.IsMaximal →
      d ∣ padicValRat p (Algebra.norm ℚ (Ideal.Quotient.mk I a))) :
    d ∣ padicValRat p (LinearMap.det (Algebra.lsmul ℚ ℚ M a)) := by
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hm
  let u := e.restrictScalars ℚ
  have he : (u : M →ₗ[ℚ] (A ⧸ I)) ∘ₗ (Algebra.lsmul ℚ ℚ M a) ∘ₗ
      (u.symm : (A ⧸ I) →ₗ[ℚ] M) = Algebra.lmul ℚ (A ⧸ I) (Ideal.Quotient.mk I a) := by
    apply LinearMap.ext
    intro x
    change e (a • (e.symm x)) = Ideal.Quotient.mk I a * x
    rw [map_smul,e.apply_symm_apply]
    rfl
  rw [← LinearMap.det_conj _ u,he,← Algebra.norm_apply]
  exact h I hI

private theorem module_det (a : A) {p : ℕ} [Fact p.Prime] {d : ℤ}
    (h : ∀ I : Ideal A, I.IsMaximal →
      d ∣ padicValRat p (Algebra.norm ℚ (Ideal.Quotient.mk I a)))
    (hl : IsFiniteLength A M) :
    ∀ [Module ℚ M] [IsScalarTower ℚ A M] [SMulCommClass A ℚ M] [FiniteDimensional ℚ M],
    d ∣ padicValRat p (LinearMap.det (Algebra.lsmul ℚ ℚ M a)) := by
  induction hl with
  | of_subsingleton =>
    intro _ _ _ _
    rw [LinearMap.det_eq_one_of_subsingleton,padicValRat.one]
    exact dvd_zero _
  | @of_simple_quotient M _ _ N _ _ ih =>
    intro _ _ _ _
    let W := N.restrictScalars ℚ
    have : FiniteDimensional ℚ N := inferInstanceAs (FiniteDimensional ℚ W)
    let l := Algebra.lsmul ℚ ℚ M a
    have hl' : W ≤ W.comap l := fun _ hx => N.smul_mem a hx
    rw [LinearMap.det_eq_det_mul_det W l hl']
    apply mul_dvd
    · exact ih
    · let q := Submodule.Quotient.restrictScalarsEquiv ℚ N
      have ht : (q : (M ⧸ W) →ₗ[ℚ] (M ⧸ N)) ∘ₗ (W.mapQ W l hl') ∘ₗ
          (q.symm : (M ⧸ N) →ₗ[ℚ] (M ⧸ W)) =
          Algebra.lsmul ℚ ℚ (M ⧸ N) a := by
        apply LinearMap.ext
        intro x
        obtain ⟨v,rfl⟩ := N.mkQ_surjective x
        rfl
      rw [← LinearMap.det_conj _ q,ht]
      exact simple_det a h

private theorem norm_agree {L : Type*} [Ring L] (u v : Algebra ℚ L) (x : L) :
    @Algebra.norm ℚ L _ _ u x = @Algebra.norm ℚ L _ _ v x := by
  rw [Subsingleton.elim u v]

theorem artin_norm [FiniteDimensional ℚ A] (a : A) {b : Bool}
    {x y z : A} (hn : ∃ r s t : A, x*r+y*s+z*t = 1)
    (hf : Two.F x y z = 0) (hg : hit b x y z) :
    (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ a) := by
  have : Fact (place b).Prime := ⟨by cases b <;> decide⟩
  have hl : IsFiniteLength A A := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower ℚ inferInstance,isArtinian_of_tower ℚ inferInstance⟩
  have h (I : Ideal A) (hI : I.IsMaximal) :
      (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ (Ideal.Quotient.mk I a)) := by
    let g := Ideal.Quotient.mk I
    let := Ideal.Quotient.field I
    let := NumberField.of_module_finite ℚ (A ⧸ I)
    have hn' : g x ≠ 0 ∨ g y ≠ 0 ∨ g z ≠ 0 := by
      obtain ⟨r,s,t,he⟩ := hn
      by_contra! h0
      have ht := congrArg g he
      simp only [map_add,map_mul,h0.1,h0.2.1,h0.2.2,zero_mul,zero_add,map_one] at ht
      exact zero_ne_one ht
    have hf' : Two.F (g x) (g y) (g z) = 0 := by rw [← map_F,hf,map_zero]
    have hg' : hit b (g x) (g y) (g z) := by
      rw [hit,← map_cut,← map_den]
      exact hg.imp (fun h => by rw [h,map_zero]) (fun h => by rw [h,map_zero])
    rw [norm_agree (L := A ⧸ I) _ (@DivisionRing.toRatAlgebra _ _ _)]
    exact field_norm (g a) hn' hf' hg'
  exact module_det a h hl

end FctCubeSeven.C5.CutNorm

/-!
Determinantal reciprocity for the two pairs of sections used in
the C5 sieve, after Poonen, Schaefer and Stoll, section 13.

Think of A, B, C, D as the degree n, n+e, n+d and n+d+e pieces
of a homogeneous coordinate ring. The horizontal sections f, g
have degree d, the vertical sections h, k have degree e.
The proof needs only exactness of the multiplication squares.
It computes the equality of the four norms on their quotients,
not just the equality for cycles supported on simple points.
-/

namespace FctCubeSeven.C5.Reciprocity
open LinearMap

variable {A B C D X Y Z W : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]

structure Fibre (f : B →ₗ[ℚ] D) (q : D →ₗ[ℚ] X) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective q
  ker : ∀ v, q v = 0 ↔ ∃ b, f b = v

structure Square (f : B →ₗ[ℚ] D) (h : C →ₗ[ℚ] D)
    (f₀ : A →ₗ[ℚ] C) (h₀ : A →ₗ[ℚ] B) : Prop where
  cover : ∀ d, ∃ b c, f b + h c = d
  syzygy : ∀ b c, f b + h c = 0 → ∃ a, b = h₀ a ∧ c = -f₀ a
  commute : ∀ a, f (h₀ a) = h (f₀ a)

theorem Square.flip {f : B →ₗ[ℚ] D} {h : C →ₗ[ℚ] D}
    {f₀ : A →ₗ[ℚ] C} {h₀ : A →ₗ[ℚ] B} (S : Square f h f₀ h₀) :
    Square h f h₀ f₀ where
  cover d := by
    obtain ⟨b,c,e⟩ := S.cover d
    exact ⟨c,b,(add_comm _ _).trans e⟩
  syzygy c b he := by
    obtain ⟨a,rfl,rfl⟩ := S.syzygy b c ((add_comm _ _).trans he)
    exact ⟨-a,by simp,by simp⟩
  commute a := (S.commute a).symm

private theorem conjugate (e : X ≃ₗ[ℚ] Y) (u : X →ₗ[ℚ] X) (v : Y →ₗ[ℚ] Y)
    (h : ∀ x, v (e x) = e (u x)) : v.det = u.det := by
  rw [← det_conj u e]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,h]

theorem exact_det [FiniteDimensional ℚ D] {f : B →ₗ[ℚ] D} {q : D →ₗ[ℚ] X}
    (hf : Fibre f q) (T : D →ₗ[ℚ] D) (U : B →ₗ[ℚ] B) (M : X →ₗ[ℚ] X)
    (he : ∀ b, T (f b) = f (U b)) (hm : ∀ d, q (T d) = M (q d)) :
    T.det = U.det * M.det := by
  have hi : q.ker ≤ q.ker.comap T := by
    intro d hd
    change q (T d) = 0
    rw [hm,mem_ker.mp hd,map_zero]
  let j := f.codRestrict q.ker (fun b => mem_ker.mpr ((hf.ker _).mpr ⟨b,rfl⟩))
  have hj : Function.Bijective j := by
    constructor
    · exact fun _ _ e => hf.inj (congrArg Subtype.val e)
    · rintro ⟨w,hw⟩
      obtain ⟨b,hb⟩ := (hf.ker w).mp (mem_ker.mp hw)
      exact ⟨b,Subtype.ext hb⟩
  let e := LinearEquiv.ofBijective j hj
  let r := q.quotKerEquivOfSurjective hf.surj
  rw [LinearMap.det_eq_det_mul_det q.ker T hi]
  congr 1
  · exact conjugate e U _ (fun b => Subtype.ext (he b))
  · apply Eq.symm
    apply conjugate r
    intro d
    obtain ⟨v,rfl⟩ := q.ker.mkQ_surjective d
    exact (hm v).symm

theorem extend [FiniteDimensional ℚ B] {u v : A →ₗ[ℚ] B}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ e : B ≃ₗ[ℚ] B, ∀ a, e (u a) = v a := by
  let f := LinearEquiv.ofInjective u hu
  let g := LinearEquiv.ofInjective v hv
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  refine ⟨e,fun a => ?_⟩
  have h := he (f a)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem transition [FiniteDimensional ℚ D]
    {f : B →ₗ[ℚ] D} {h k : C →ₗ[ℚ] D} {q : D →ₗ[ℚ] X}
    {f₀ : A →ₗ[ℚ] C} {h₀ k₀ : A →ₗ[ℚ] B}
    (hf : Fibre f q) (S : Square f h f₀ h₀) (hc : ∀ a, f (k₀ a) = k (f₀ a))
    (U : B →ₗ[ℚ] B) (hu : ∀ a, U (h₀ a) = k₀ a)
    (M : X →ₗ[ℚ] X) (hm : ∀ c, q (k c) = M (q (h c))) :
    ∃ T : D →ₗ[ℚ] D, (∀ b c, T (f b+h c) = f (U b)+k c) ∧
      T.det = U.det * M.det := by
  let s := f.coprod h
  let r := (f.comp U).coprod k
  have hs : Function.Surjective s := by
    intro d
    obtain ⟨b,c,e⟩ := S.cover d
    exact ⟨(b,c),e⟩
  have hr : s.ker ≤ r.ker := by
    rintro ⟨b,c⟩ hbc
    obtain ⟨a,rfl,rfl⟩ := S.syzygy b c (mem_ker.mp hbc)
    change f (U (h₀ a)) + k (-f₀ a) = 0
    rw [hu,hc,map_neg,add_neg_cancel]
  let T := s.liftOfSurjective hs ⟨r,hr⟩
  have he (b : B) (c : C) : T (f b+h c) = f (U b)+k c := by
    exact equivOfSurjective_apply hs hr (m := (b,c))
  refine ⟨T,he,exact_det hf T U M ?_ ?_⟩
  · intro b
    simpa only [map_zero,add_zero] using he b 0
  · intro d
    obtain ⟨b,c,rfl⟩ := S.cover d
    rw [he,map_add,map_add,(hf.ker _).mpr ⟨U b,rfl⟩,(hf.ker _).mpr ⟨b,rfl⟩,
      zero_add,zero_add,hm]

theorem reciprocity [FiniteDimensional ℚ B] [FiniteDimensional ℚ C] [FiniteDimensional ℚ D]
    {f g : B →ₗ[ℚ] D} {h k : C →ₗ[ℚ] D}
    {f₀ g₀ : A →ₗ[ℚ] C} {h₀ k₀ : A →ₗ[ℚ] B}
    {q : D →ₗ[ℚ] X} {r : D →ₗ[ℚ] Y} {s : D →ₗ[ℚ] Z} {t : D →ₗ[ℚ] W}
    (hf : Function.Injective f₀) (hg : Function.Injective g₀)
    (hh : Function.Injective h₀) (hk : Function.Injective k₀)
    (fq : Fibre f q) (gr : Fibre g r) (hs : Fibre h s) (kt : Fibre k t)
    (fh : Square f h f₀ h₀) (fk : Square f k f₀ k₀)
    (gh : Square g h g₀ h₀) (gk : ∀ a, g (k₀ a) = k (g₀ a))
    (L : X →ₗ[ℚ] X) (M : Y →ₗ[ℚ] Y) (N : Z →ₗ[ℚ] Z) (P : W →ₗ[ℚ] W)
    (hl : ∀ c, q (k c) = L (q (h c))) (hm : ∀ c, r (k c) = M (r (h c)))
    (hn : ∀ b, s (g b) = N (s (f b))) (hp : ∀ b, t (g b) = P (t (f b))) :
    M.det * N.det = P.det * L.det := by
  obtain ⟨u,hu⟩ := extend hh hk
  obtain ⟨v,hv⟩ := extend hf hg
  obtain ⟨T₁,h₁,d₁⟩ := transition fq fh fk.commute u.toLinearMap hu L hl
  obtain ⟨T₂,h₂,d₂⟩ := transition gr gh gk u.toLinearMap hu M hm
  obtain ⟨R₁,e₁,a₁⟩ := transition hs fh.flip gh.flip.commute v.toLinearMap hv N hn
  obtain ⟨R₂,e₂,a₂⟩ := transition kt fk.flip (fun a => (gk a).symm) v.toLinearMap hv P hp
  have he : T₂.comp R₁ = R₂.comp T₁ := by
    apply LinearMap.ext
    intro d
    obtain ⟨b,c,rfl⟩ := fh.cover d
    simp only [comp_apply]
    rw [h₁,add_comm (f b),e₁,add_comm (h _),h₂,add_comm (f _),e₂,add_comm]
  have hdet := congrArg LinearMap.det he
  rw [det_comp,det_comp,d₂,a₁,a₂,d₁] at hdet
  apply mul_left_cancel₀ (mul_ne_zero u.isUnit_det'.ne_zero v.isUnit_det'.ne_zero)
  linear_combination hdet

end FctCubeSeven.C5.Reciprocity

/-!
The determinant identity applies to a filtered affine algebra
with one point at infinity. The spaces of functions of bounded
degree need no dimension formula: surjectivity on every finite
fibre is automatic in large degree. Only additivity of degree
under multiplication by the four sections is used.
-/

namespace FctCubeSeven.C5.Reciprocity
open CutNorm

variable {R X Y Z W : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
  [CommRing X] [Algebra ℚ X] [CommRing Y] [Algebra ℚ Y]
  [CommRing Z] [Algebra ℚ Z] [CommRing W] [Algebra ℚ W]
  {A B C D : Submodule ℚ R} {f g h k : R}

def Shift (f : R) (A C : Submodule ℚ R) := ∀ x : R, f*x ∈ C ↔ x ∈ A

noncomputable def Shift.mul (u : Shift f A C) : A →ₗ[ℚ] C where
  toFun a := ⟨f*a.val,(u _).mpr a.property⟩
  map_add' a b := Subtype.ext (mul_add f a.val b.val)
  map_smul' c a := Subtype.ext (Algebra.mul_smul_comm c f a.val)

theorem Shift.inj (u : Shift f A C) (hf : f ≠ 0) : Function.Injective u.mul :=
  fun _ _ e => Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val e))

structure Cut (f : R) (q : R →ₐ[ℚ] X) : Prop where
  surj : Function.Surjective q
  ker : ∀ x, q x = 0 ↔ f ∣ x

variable {q : R →ₐ[ℚ] X} {r : R →ₐ[ℚ] Y} {s : R →ₐ[ℚ] Z} {t : R →ₐ[ℚ] W}

omit [IsDomain R] in
theorem Cut.zero (u : Cut f q) : q f = 0 := (u.ker _).mpr dvd_rfl

omit [IsDomain R] in
theorem Cut.unit (u : Cut f q) (ht : IsCoprime f h) : IsUnit (q h) := by
  obtain ⟨a,b,he⟩ := ht
  apply IsUnit.of_mul_eq_one (q b)
  have hq := congrArg q he
  rwa [map_add,map_mul,map_mul,u.zero,mul_zero,zero_add,mul_comm,map_one] at hq

def Onto (q : R →ₐ[ℚ] X) (A : Submodule ℚ R) := ∀ x : X, ∃ a ∈ A, q a = x

theorem Onto.fibre (v : Onto q C) (hcd : C ≤ D) (u : Cut f q)
    (hf : f ≠ 0) (w : Shift f B D) :
    Fibre w.mul (q.toLinearMap.domRestrict D) where
  inj := w.inj hf
  surj x := by
    obtain ⟨c,hc,he⟩ := v x
    exact ⟨⟨c,hcd hc⟩,he⟩
  ker d := by
    change q d.val = 0 ↔ _
    rw [u.ker]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨⟨b,(w b).mp (hb ▸ d.property)⟩,Subtype.ext hb.symm⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b.val,rfl⟩

theorem Onto.square (v : Onto q C) (u : Cut f q)
    (hf : f ≠ 0) (hc : IsCoprime f h)
    (f₀ : Shift f A C) (h₀ : Shift h A B) (f₁ : Shift f B D) (h₁ : Shift h C D) :
    Square f₁.mul h₁.mul f₀.mul h₀.mul where
  cover d := by
    obtain ⟨i,hi⟩ := (u.unit hc).exists_right_inv
    obtain ⟨c,hw,he⟩ := v (i*q d.val)
    have hz : f ∣ d.val-h*c := by
      rw [← u.ker,map_sub,map_mul,he,← mul_assoc,hi,one_mul,sub_self]
    obtain ⟨b,hb⟩ := hz
    have hm : b ∈ B := (f₁ b).mp (hb ▸ D.sub_mem d.property ((h₁ _).mpr hw))
    exact ⟨⟨b,hm⟩,⟨c,hw⟩,Subtype.ext (sub_eq_iff_eq_add.mp hb).symm⟩
  syzygy b c he := by
    have e : f*b.val + h*c.val = 0 := congrArg Subtype.val he
    have hd : f ∣ c.val := hc.dvd_of_dvd_mul_left
      ⟨-b.val,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right e⟩
    obtain ⟨a,ha⟩ := hd
    have hm : a ∈ A := (f₀ a).mp (ha ▸ c.property)
    refine ⟨-⟨a,hm⟩,Subtype.ext ?_,Subtype.ext ?_⟩
    · change b.val = h * -a
      apply mul_left_cancel₀ hf
      rw [mul_neg,mul_neg,mul_left_comm f h,← ha]
      exact eq_neg_of_add_eq_zero_left e
    · change c.val = -(f * -a)
      rw [mul_neg,neg_neg,ha]
  commute a := Subtype.ext (mul_left_comm f h a.val)

structure Levels (R : Type*) [CommRing R] [Algebra ℚ R] where
  L : ℕ → Submodule ℚ R
  mono : Monotone L
  finite : ∀ n, FiniteDimensional ℚ (L n)
  exhaustive : ∀ a : R, ∃ n, a ∈ L n

def Weight (l : Levels R) (f : R) (d : ℕ) := ∀ n, Shift f (l.L n) (l.L (n+d))

omit [IsDomain R] in
theorem Cut.eventual [FiniteDimensional ℚ X] (u : Cut f q) (l : Levels R) :
    ∃ n, ∀ m ≥ n, Onto q (l.L m) := by
  let N : ℕ →o Submodule ℚ X :=
    ⟨fun n => (l.L n).map q.toLinearMap,fun _ _ h => Submodule.map_mono (l.mono h)⟩
  have ht : iSup N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,rfl⟩ := u.surj x
    obtain ⟨n,hn⟩ := l.exhaustive a
    exact (le_iSup N n : N n ≤ _) ⟨a,hn,rfl⟩
  obtain ⟨n,hn⟩ := Module.Finite.fg_top.stabilizes_of_iSup_eq N ht
  refine ⟨n,fun m hm x => ?_⟩
  exact (N.monotone hm : N n ≤ N m) (show x ∈ N n by rw [← hn]; trivial)

variable [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    [FiniteDimensional ℚ Z] [FiniteDimensional ℚ W]

theorem norm_reciprocity (l : Levels R) {d e : ℕ}
    (fd : Weight l f d) (gd : Weight l g d) (he : Weight l h e) (ke : Weight l k e)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (fh : IsCoprime f h) (fk : IsCoprime f k) (gh : IsCoprime g h)
    (fq : Cut f q) (gr : Cut g r) (hs : Cut h s) (kt : Cut k t)
    {a : X} {b : Y} {c : Z} {w : W}
    (ha : q k = a*q h) (hb : r k = b*r h)
    (hc : s g = c*s f) (hw : t g = w*t f) :
    Algebra.norm ℚ b * Algebra.norm ℚ c = Algebra.norm ℚ w * Algebra.norm ℚ a := by
  obtain ⟨i,hi⟩ := fq.eventual l
  obtain ⟨j,hj⟩ := gr.eventual l
  obtain ⟨u,hu⟩ := hs.eventual l
  obtain ⟨v,hv⟩ := kt.eventual l
  let n := i+j+u+v
  have hq := hi (n+d) (by unfold n; omega)
  have hr := hj (n+d) (by unfold n; omega)
  have h₁ : Shift h (l.L (n+d)) (l.L (n+e+d)) := by rw [add_right_comm n e d]; exact he _
  have k₁ : Shift k (l.L (n+d)) (l.L (n+e+d)) := by rw [add_right_comm n e d]; exact ke _
  have bd := l.mono (Nat.le_add_right (n+e) d)
  have cd : l.L (n+d) ≤ l.L (n+e+d) := l.mono (by omega)
  have := l.finite (n+d)
  have := l.finite (n+e)
  have := l.finite (n+e+d)
  refine reciprocity ((fd n).inj hf) ((gd n).inj hg) ((he n).inj hh) ((ke n).inj hk)
    (hq.fibre cd fq hf (fd _)) (hr.fibre cd gr hg (gd _))
    ((hu (n+e) (by unfold n; omega)).fibre bd hs hh h₁)
    ((hv (n+e) (by unfold n; omega)).fibre bd kt hk k₁)
    (hq.square fq hf fh (fd n) (he n) (fd _) h₁)
    (hq.square fq hf fk (fd n) (ke n) (fd _) k₁)
    (hr.square gr hg gh (gd n) (he n) (gd _) h₁)
    (fun m => Subtype.ext (mul_left_comm g k m.val))
    (Algebra.lmul ℚ X a) (Algebra.lmul ℚ Y b)
    (Algebra.lmul ℚ Z c) (Algebra.lmul ℚ W w) ?_ ?_ ?_ ?_
  · intro m
    change q (k*m.val) = a*q (h*m.val)
    rw [map_mul,map_mul,ha,mul_assoc]
  · intro m
    change r (k*m.val) = b*r (h*m.val)
    rw [map_mul,map_mul,hb,mul_assoc]
  · intro m
    change s (g*m.val) = c*s (f*m.val)
    rw [map_mul,map_mul,hc,mul_assoc]
  · intro m
    change t (g*m.val) = w*t (f*m.val)
    rw [map_mul,map_mul,hw,mul_assoc]

end FctCubeSeven.C5.Reciprocity

namespace FctCubeSeven.C5.Reciprocity
open CutNorm

variable {R X Y Z W : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
  [CommRing X] [Algebra ℚ X] [CommRing Y] [Algebra ℚ Y]
  [CommRing Z] [Algebra ℚ Z] [CommRing W] [Algebra ℚ W]
  {q : R →ₐ[ℚ] X} {r : R →ₐ[ℚ] Y} {s : R →ₐ[ℚ] Z} {t : R →ₐ[ℚ] W}
  [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
  [FiniteDimensional ℚ Z] [FiniteDimensional ℚ W]

omit [IsDomain R] in
private theorem local_norm (b : Bool) {x y z : R} (hx : x+y+z = 1)
    (hf : Two.F x y z = 0) (hu : q (cut b x y z) = 0 ∨ q (denominator b x y z) = 0)
    (a : X) : (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ a) := by
  let ρ : R →+* X := q.toRingHom
  change ρ (cut b x y z) = 0 ∨ ρ (denominator b x y z) = 0 at hu
  refine artin_norm a (x := ρ x) (y := ρ y) (z := ρ z) ?_ ?_ ?_
  · use 1,1,1
    rw [mul_one,mul_one,mul_one,← map_add,← map_add,hx,map_one]
  · rw [← map_F,hf,map_zero]
  · rw [hit,← map_cut,← map_den]
    exact hu

omit [IsDomain R] [FiniteDimensional ℚ X] in
private theorem ratio {f h k : R} (fq : Cut f q) (fh : IsCoprime f h)
    (fk : IsCoprime f k) :
    ∃ a : X, q k = a*q h ∧ Algebra.norm ℚ a ≠ 0 := by
  obtain ⟨u,hu⟩ := (fq.unit fh).exists_left_inv
  exact ⟨q k*u,by rw [mul_assoc,hu,mul_one],
    ((fq.unit fk).mul (IsUnit.of_mul_eq_one _ hu) |>.map (Algebra.norm ℚ)).ne_zero⟩

omit [IsDomain R] [FiniteDimensional ℚ Z] in
private theorem norm_ne {h g f : R} (hs : Cut h s) (gh : IsCoprime g h)
    {c : Z} (hc : s g = c*s f) : Algebra.norm ℚ c ≠ 0 := by
  have h := hs.unit gh.symm
  rw [hc] at h
  exact ((isUnit_of_mul_isUnit_left h).map (Algebra.norm ℚ)).ne_zero

theorem principal (l : Levels R) (b : Bool) {x y z f g h k : R} {d e : ℕ}
    (hx : x+y+z = 1) (hF : Two.F x y z = 0)
    (defF : f = denominator b x y z) (defG : g = cut b x y z)
    (fd : Weight l f d) (gd : Weight l g d) (he : Weight l h e) (ke : Weight l k e)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (fh : IsCoprime f h) (fk : IsCoprime f k) (gh : IsCoprime g h) (gk : IsCoprime g k)
    (fq : Cut f q) (gr : Cut g r) (hs : Cut h s) (kt : Cut k t)
    {c : Z} {w : W} (hc : s g = c*s f) (hw : t g = w*t f) :
    (order b : ℤ) ∣ padicValRat (place b) (Algebra.norm ℚ c) -
      padicValRat (place b) (Algebra.norm ℚ w) := by
  have : Fact (place b).Prime := ⟨by cases b <;> decide⟩
  obtain ⟨a,ha,ha'⟩ := ratio fq fh fk
  obtain ⟨v,hv,hv'⟩ := ratio gr gh gk
  have ha'' := local_norm b hx hF (q := q) (Or.inr (by rw [← defF,fq.zero])) a
  have hv'' := local_norm b hx hF (q := r) (Or.inl (by rw [← defG,gr.zero])) v
  have h := congrArg (padicValRat (place b))
    (norm_reciprocity l fd gd he ke hf hg hh hk fh fk gh fq gr hs kt ha hv hc hw)
  rw [padicValRat.mul hv' (norm_ne hs gh hc),padicValRat.mul (norm_ne kt gk hw) ha'] at h
  convert dvd_sub ha'' hv'' using 1
  omega

end FctCubeSeven.C5.Reciprocity

/-!
Dyadic square-class obstruction for the octic of curve C5 in
Poonen, Schaefer and Stoll, section 11, Table 5.
The octic is reduced modulo four; the index of the power order is
odd in the intended application. The six residues below correspond
to two divided by the fourth power of the local uniformizer,
three units, and two local descent values each divided by a
generator at two. No assertion about the Jacobian is used here.
-/

namespace FctCubeSeven.C5.Dyadic

open Polynomial

abbrev R := ZMod 4
abbrev V := R × R × R × R × R × R × R × R

noncomputable def small : R[X] := 2*X^7-X^4+2*X+1

noncomputable def T : R[X] := X^8 + small

lemma small_lt : small.degree < (8 : ℕ) := by
  have h : small.natDegree ≤ 7 := by unfold small; compute_degree
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)

theorem hmonic : T.Monic := monic_X_pow_add small_lt

theorem hdeg : T.natDegree = 8 := by
  let : Nontrivial R := ⟨⟨0,1,by decide⟩⟩
  rw [T,natDegree_add_eq_left_of_degree_lt,natDegree_X_pow]
  rw [degree_X_pow]
  exact small_lt

abbrev A := AdjoinRoot T
noncomputable def t : A := AdjoinRoot.root T
noncomputable def r := algebraMap R A

theorem relation : t^8 + 2*t^7-t^4+2*t+1 = 0 := by
  have h := AdjoinRoot.eval₂_root T
  change eval₂ r t T = 0 at h
  simp only [T,small,eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,eval₂_sub,eval₂_one,
    eval₂_ofNat] at h
  linear_combination h

noncomputable def pack (v : V) : A :=
  r v.1+r v.2.1*t^1+r v.2.2.1*t^2+r v.2.2.2.1*t^3+r v.2.2.2.2.1*t^4+r v.2.2.2.2.2.1*t^5
    +r v.2.2.2.2.2.2.1*t^6+r v.2.2.2.2.2.2.2*t^7

def vec (v : V) : Fin 8 → R := ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2]

private theorem pack_eq (v : V) :
    pack v = ((AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdeg)).equivFun.symm
      (vec v) := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,Algebra.smul_def]
  change _ = ∑ i : Fin 8, r (vec v i) * t^(i.val)
  simp [Fin.sum_univ_succ,vec,pack,add_assoc]

theorem pack_bijective : Function.Bijective pack := by
  constructor
  · intro v w e
    rw [pack_eq,pack_eq] at e
    have h := ((AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdeg)).equivFun.symm.injective e
    simp only [Prod.ext_iff]
    exact ⟨(congrFun h 0 : v.1 = w.1),
      (congrFun h 1 : v.2.1 = w.2.1),
      (congrFun h 2 : v.2.2.1 = w.2.2.1),
      (congrFun h 3 : v.2.2.2.1 = w.2.2.2.1),
      (congrFun h 4 : v.2.2.2.2.1 = w.2.2.2.2.1),
      (congrFun h 5 : v.2.2.2.2.2.1 = w.2.2.2.2.2.1),
      (congrFun h 6 : v.2.2.2.2.2.2.1 = w.2.2.2.2.2.2.1),
      (congrFun h 7 : v.2.2.2.2.2.2.2 = w.2.2.2.2.2.2.2)⟩
  · intro a
    let e := ((AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdeg)).equivFun
    let w := e a
    refine ⟨(w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7),?_⟩
    rw [pack_eq,← e.symm_apply_apply a]
    apply congrArg e.symm
    funext i
    fin_cases i <;> rfl

def fold (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : R) : V :=
  (x0-x8+2*x9-4*x10+8*x11-17*x12+36*x13-76*x14,
   x1-2*x8+3*x9-6*x10+12*x11-26*x12+55*x13-116*x14,
   x2-2*x9+3*x10-6*x11+12*x12-26*x13+55*x14,
   x3-2*x10+3*x11-6*x12+12*x13-26*x14,
   x4+x8-2*x9+4*x10-10*x11+20*x12-42*x13+88*x14,
   x5+x9-2*x10+4*x11-10*x12+20*x13-42*x14,
   x6+x10-2*x11+4*x12-10*x13+20*x14,
   x7-2*x8+4*x9-8*x10+17*x11-36*x12+76*x13-162*x14)

set_option maxHeartbeats 2800000 in
lemma fold_spec (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : R) :
    pack (fold x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) =
      r x0*t^0+r x1*t^1+r x2*t^2+r x3*t^3+r x4*t^4+r x5*t^5+r x6*t^6+r x7*t^7+r x8*t^8
      +r x9*t^9+r x10*t^10+r x11*t^11+r x12*t^12+r x13*t^13+r x14*t^14 := by
  simp only [pack,fold,map_add,map_sub,map_mul,map_ofNat]
  linear_combination -(r x8*(1) +
    r x9*(t - 2) +
    r x10*(t^2 - 2*t + 4) +
    r x11*(t^3 - 2*t^2 + 4*t - 8) +
    r x12*(t^4 - 2*t^3 + 4*t^2 - 8*t + 17) +
    r x13*(t^5 - 2*t^4 + 4*t^3 - 8*t^2 + 17*t - 36) +
    r x14*(t^6 - 2*t^5 + 4*t^4 - 8*t^3 + 17*t^2 - 36*t + 76)) * relation

def mul (u v : V) : V :=
  fold
    (u.1*v.1)
    (u.1*v.2.1+u.2.1*v.1)
    (u.1*v.2.2.1+u.2.1*v.2.1+u.2.2.1*v.1)
    (u.1*v.2.2.2.1+u.2.1*v.2.2.1+u.2.2.1*v.2.1+u.2.2.2.1*v.1)
    (u.1*v.2.2.2.2.1+u.2.1*v.2.2.2.1+u.2.2.1*v.2.2.1+u.2.2.2.1*v.2.1+u.2.2.2.2.1*v.1)
    (u.1*v.2.2.2.2.2.1+u.2.1*v.2.2.2.2.1+u.2.2.1*v.2.2.2.1+u.2.2.2.1*v.2.2.1+u.2.2.2.2.1*v.2.1+u.2.2.2.2.2.1*v.1)
    (u.1*v.2.2.2.2.2.2.1+u.2.1*v.2.2.2.2.2.1+u.2.2.1*v.2.2.2.2.1+u.2.2.2.1*v.2.2.2.1+u.2.2.2.2.1*v.2.2.1+u.2.2.2.2.2.1*v.2.1+u.2.2.2.2.2.2.1*v.1)
    (u.1*v.2.2.2.2.2.2.2+u.2.1*v.2.2.2.2.2.2.1+u.2.2.1*v.2.2.2.2.2.1+u.2.2.2.1*v.2.2.2.2.1+u.2.2.2.2.1*v.2.2.2.1+u.2.2.2.2.2.1*v.2.2.1+u.2.2.2.2.2.2.1*v.2.1+u.2.2.2.2.2.2.2*v.1)
    (u.2.1*v.2.2.2.2.2.2.2+u.2.2.1*v.2.2.2.2.2.2.1+u.2.2.2.1*v.2.2.2.2.2.1+u.2.2.2.2.1*v.2.2.2.2.1+u.2.2.2.2.2.1*v.2.2.2.1+u.2.2.2.2.2.2.1*v.2.2.1+u.2.2.2.2.2.2.2*v.2.1)
    (u.2.2.1*v.2.2.2.2.2.2.2+u.2.2.2.1*v.2.2.2.2.2.2.1+u.2.2.2.2.1*v.2.2.2.2.2.1+u.2.2.2.2.2.1*v.2.2.2.2.1+u.2.2.2.2.2.2.1*v.2.2.2.1+u.2.2.2.2.2.2.2*v.2.2.1)
    (u.2.2.2.1*v.2.2.2.2.2.2.2+u.2.2.2.2.1*v.2.2.2.2.2.2.1+u.2.2.2.2.2.1*v.2.2.2.2.2.1+u.2.2.2.2.2.2.1*v.2.2.2.2.1+u.2.2.2.2.2.2.2*v.2.2.2.1)
    (u.2.2.2.2.1*v.2.2.2.2.2.2.2+u.2.2.2.2.2.1*v.2.2.2.2.2.2.1+u.2.2.2.2.2.2.1*v.2.2.2.2.2.1+u.2.2.2.2.2.2.2*v.2.2.2.2.1)
    (u.2.2.2.2.2.1*v.2.2.2.2.2.2.2+u.2.2.2.2.2.2.1*v.2.2.2.2.2.2.1+u.2.2.2.2.2.2.2*v.2.2.2.2.2.1)
    (u.2.2.2.2.2.2.1*v.2.2.2.2.2.2.2+u.2.2.2.2.2.2.2*v.2.2.2.2.2.2.1)
    (u.2.2.2.2.2.2.2*v.2.2.2.2.2.2.2)

set_option maxHeartbeats 1800000 in
lemma pack_mul (u v : V) : pack (mul u v) = pack u * pack v := by
  rw [mul,fold_spec]
  simp only [pack,map_add,map_mul]
  ring

def bit (a : Bool) : R := if a then 1 else 0

def bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : V := (bit b0,bit b1,bit b2,bit b3,bit b4,bit b5,bit b6,bit b7)

theorem bit_rep : ∀ a : R, ∃ b : Bool, ∃ c : R, a = bit b + 2*c := by decide

theorem square_rep (a : A) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, a^2 = pack (bits b0 b1 b2 b3 b4 b5 b6 b7)^2 := by
  obtain ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,rfl⟩ := pack_bijective.surjective a
  obtain ⟨b0,c0,rfl⟩ := bit_rep a0
  obtain ⟨b1,c1,rfl⟩ := bit_rep a1
  obtain ⟨b2,c2,rfl⟩ := bit_rep a2
  obtain ⟨b3,c3,rfl⟩ := bit_rep a3
  obtain ⟨b4,c4,rfl⟩ := bit_rep a4
  obtain ⟨b5,c5,rfl⟩ := bit_rep a5
  obtain ⟨b6,c6,rfl⟩ := bit_rep a6
  obtain ⟨b7,c7,rfl⟩ := bit_rep a7
  refine ⟨b0,b1,b2,b3,b4,b5,b6,b7,?_⟩
  have h4 : (4 : A) = 0 := by
    have h := congrArg r (show (4 : R) = 0 by decide)
    rwa [map_zero,map_ofNat] at h
  generalize hv : pack (bits b0 b1 b2 b3 b4 b5 b6 b7) = u
  let w := pack (c0,c1,c2,c3,c4,c5,c6,c7)
  have he : pack (bit b0+2*c0, bit b1+2*c1, bit b2+2*c2, bit b3+2*c3, bit b4+2*c4, bit b5+2*c5, bit b6+2*c6, bit b7+2*c7) =
      u+2*w := by
    rw [← hv]
    simp only [pack,bits,w,map_add,map_mul,map_ofNat]
    ring
  rw [he]
  linear_combination (u*w+w^2)*h4

def u0 : V := (0, 2, 3, 3, 0, 1, 2, 3)
def u1 : V := (0, 2, 2, 1, 1, 2, 0, 0)
def u2 : V := (0, 0, 3, 2, 1, 2, 3, 3)
def u3 : V := (0, 1, 1, 0, 2, 0, 2, 1)
def u4 : V := (2, 1, 1, 0, 2, 0, 1, 3)
def u5 : V := (2, 1, 2, 2, 3, 2, 0, 3)

def included (u : V) (b : Bool) : V := if b then u else (1,0,0,0,0,0,0,0)

def combine (b0 b1 b2 b3 b4 b5 : Bool) : V :=
  (mul (mul (mul (mul (mul (included u0 b0) (included u1 b1)) (included u2 b2)) (included u3 b3)) (included u4 b4)) (included u5 b5))

def test (v : V) : Bool :=
  2*v.2.1 == 0 && 2*v.2.2.2.1 == 0 && 2*v.2.2.2.2.2.1 == 0 && 2*v.2.2.2.2.2.2.2 == 0 &&
  v != (3, 2, 0, 2, 2, 0, 0, 2) &&
  v != (2, 2, 2, 2, 0, 0, 1, 2) &&
  v != (2, 0, 3, 2, 2, 2, 0, 2)

set_option maxHeartbeats 5000000 in
theorem square_test : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    let u := bits b0 b1 b2 b3 b4 b5 b6 b7
    test (mul u u) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem product_test : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    test (combine b0 b1 b2 b3 b4 b5) = true →
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false := by
  decide +kernel

theorem independent (b0 b1 b2 b3 b4 b5 : Bool)
    (hs : IsSquare (pack (included u0 b0) *
      pack (included u1 b1) *
      pack (included u2 b2) *
      pack (included u3 b3) *
      pack (included u4 b4) *
      pack (included u5 b5))) :
    b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,h⟩ := square_rep a
  let u := bits c0 c1 c2 c3 c4 c5 c6 c7
  have e : combine b0 b1 b2 b3 b4 b5 = mul u u := by
    apply pack_bijective.injective
    rw [combine]
    simp only [pack_mul,ha]
    simpa only [pow_two] using h
  apply product_test
  rw [e]
  exact square_test c0 c1 c2 c3 c4 c5 c6 c7

end FctCubeSeven.C5.Dyadic

namespace FctCubeSeven.C5.Dyadic

open Polynomial

/- The second C5 local basis entry in Table 5 cannot be used as
printed. The congruence three modulo eight gives an actual point. -/

theorem excluded : ∀ z : ZMod 16, (z.cast : ZMod 8) = 5 →
    Two.F 1 1 z ≠ 0 := by decide +kernel

private theorem lift (a b c : ℤ) (hb : ¬ (2 : ℤ) ∣ b) (hc : (2 : ℤ) ∣ c) :
    ∃ w : ℤ_[2], (a : ℤ_[2])*w^2+b*w+c = 0 := by
  let f : Polynomial ℤ := C a * X^2 + C b * X + C c
  have h : ‖f.aeval (0 : ℤ_[2])‖ < ‖f.derivative.aeval (0 : ℤ_[2])‖^2 := by
    have he : f.aeval (0 : ℤ_[2]) = (c : ℤ_[2]) := by simp [f]
    have hd : f.derivative.aeval (0 : ℤ_[2]) = (b : ℤ_[2]) := by
      simp [f,derivative_mul,derivative_pow]
    have hd1 : ‖(b : ℤ_[2])‖ = 1 := by
      apply le_antisymm (PadicInt.norm_le_one _)
      exact le_of_not_gt fun h => hb ((PadicInt.norm_intCast_lt_one_iff (p := 2)).mp h)
    rw [he,hd,hd1,one_pow]
    exact PadicInt.norm_int_lt_one_iff_dvd c |>.mpr hc
  obtain ⟨w,hw,_⟩ := hensels_lemma h
  exact ⟨w,by simpa [f] using hw⟩

theorem corrected :
    (∃ w : ℤ_[2], Two.F 1 1 (3+8*w) = 0) ∧
    (∃ w : ℤ_[2], Two.F 2 2 (3+8*w) = 0) ∧
    (∃ w : ℤ_[2], Two.F (-1) 1 (3+8*w) = 0) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := lift 16 11 2 (by decide) (by decide)
    norm_num at hw
    refine ⟨w,?_⟩
    unfold Two.F Two.A Two.B Two.D
    linear_combination 8*(1-(3+8*w))*hw
  · obtain ⟨w,hw⟩ := lift 8 21 14 (by decide) (by decide)
    norm_num at hw
    refine ⟨1+w,?_⟩
    unfold Two.F Two.A Two.B Two.D
    linear_combination 32*(2-(3+8*(1+w)))*hw
  · obtain ⟨w,hw⟩ := lift (-12) 1 2 (by decide) (by decide)
    norm_num at hw
    refine ⟨w,?_⟩
    unfold Two.F Two.A Two.B Two.D
    linear_combination 16*hw

end FctCubeSeven.C5.Dyadic
