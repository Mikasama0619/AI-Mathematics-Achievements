import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Conjectures.Goldbach.FctCube7.C4Dual
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Conjectures.Goldbach.FctCube7.KummerGroup
import Mathlib.RingTheory.Prime
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Localization.FractionRing
import Conjectures.Goldbach.FctCube7.PrimitiveRep
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Padics.RingHoms
import Conjectures.Goldbach.FctCube7.SevenReal

/-!
The sixth quartic of Poonen, Schaefer and Stoll. A rational slope on
the norm conic avoids a separate analysis at two and three. The only
prime that can divide both factors after clearing denominators is seven.
-/
namespace FctCubeSeven.C6

private theorem extract {u v : ℤ} (hu : 0 < u) (h : IsCoprime u v)
    (w : ℚ) (hw : (u:ℚ)*v=w^2) : ∃ t : ℤ, u=t^2 := by
  have he : IsSquare (u*v) := by
    rw [← Rat.isSquare_intCast_iff, Int.cast_mul, isSquare_iff_exists_sq]
    exact ⟨w,hw⟩
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp he
  obtain ⟨t,ht|ht⟩ := Int.sq_of_isCoprime h ha
  · exact ⟨t,ht⟩
  · nlinarith [sq_nonneg t]

private theorem seven (k n : ℤ) (w : ℚ) (hk : 0<k) (hn : 0<n)
    (h : IsCoprime (7*k) n)
    (he : 7*(k:ℚ)^2+42*k*n-(n:ℚ)^2=w^2*k*n) (hw : w ≠ 0) : False := by
  let d := 7*k^2+42*k*n-n^2
  obtain ⟨h7,hk'⟩ := IsCoprime.mul_left_iff.mp h
  have hc : IsCoprime (k*n) d := by
    apply IsCoprime.mul_left
    · rw [show d=k*(7*k+42*n)+ -(n^2) by unfold d; ring]
      exact (hk'.pow_right (n := 2)).neg_right.mul_add_left_right _
    · rw [show d=7*k^2+n*(42*k-n) by unfold d; ring]
      exact (h7.symm.mul_right (hk'.symm.pow_right (n := 2))).add_mul_left_right _
  have hd : (d:ℚ)=w^2*k*n := by
    unfold d
    push_cast
    exact he
  have hp : 0<d := by
    have hp' : 0 < (d:ℚ) := by
      rw [hd]
      positivity
    exact_mod_cast hp'
  obtain ⟨t,ht⟩ := extract hp hc.symm (w*k*n) (by rw [hd]; push_cast; ring)
  have hz : (n:ZMod 7)=0 := by
    have hf : ∀ a b c : ZMod 7, 7*a^2+42*a*b-b^2=c^2 → b=0 := by decide +kernel
    apply hf k n t
    unfold d at ht
    have he' := congrArg (fun x : ℤ => (x : ZMod 7)) ht
    push_cast at he'
    exact he'
  have hdv : (7:ℤ) ∣ n := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp hz
  have hp7 : Prime (7:ℤ) := by norm_num
  exact hp7.coprime_iff_not_dvd.mp h7 hdv

private theorem clear_square (m n : ℤ) (w : ℚ) (hm : 0<m) (hn : 0<n)
    (h : IsCoprime m n)
    (he : (m:ℚ)^2+42*m*n-7*(n:ℚ)^2=w^2*m*n) (hw : w ≠ 0) :
    ∃ t : ℤ, m*n=t^2 := by
  by_cases hm7 : (7:ℤ) ∣ m
  · obtain ⟨k,rfl⟩ := hm7
    push_cast at he
    exact (seven k n w (by linarith) hn h (by linear_combination he/7) hw).elim
  have hp7 : Prime (7:ℤ) := by norm_num
  have h7 := (hp7.coprime_iff_not_dvd.mpr hm7).symm
  let d := m^2+42*m*n-7*n^2
  have hc : IsCoprime (m*n) d := by
    apply IsCoprime.mul_left
    · rw [show d=m*(m+42*n)+ -(7*n^2) by unfold d; ring]
      exact (h7.mul_right (h.pow_right (n := 2))).neg_right.mul_add_left_right _
    · rw [show d=m^2+n*(42*m-7*n) by unfold d; ring]
      exact (h.symm.pow_right (n := 2)).add_mul_left_right _
  apply extract (mul_pos hm hn) hc (w*m*n)
  unfold d
  push_cast
  rw [he]
  ring

theorem slope_square (W Y : ℚ) (hw : W≠0)
    (hY : Y^2=(W^2)^2-21*W^2+112) :
    ∃ r : ℚ, r ≠ 0 ∧ r^4+(42-4*W^2)*r^2-7=0 := by
  let R := 2*|Y|+2*W^2-21
  have hs : |Y|^2=(W^2)^2-21*W^2+112 := (sq_abs Y).trans hY
  have hr : 0<R := by
    by_contra! hle
    have hu : 0≤2*|Y|-2*W^2+21 := by
      unfold R at hle
      linarith [abs_nonneg Y]
    have hm := mul_nonpos_of_nonpos_of_nonneg hle hu
    unfold R at hm
    linarith only [hm,hs]
  have he : R^2+(42-4*W^2)*R-7=0 := by
    unfold R
    linear_combination 4*hs
  let m := R.num
  let n : ℤ := R.den
  have hn : 0<n := by unfold n; exact_mod_cast R.pos
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : 0<m := Rat.num_pos.mpr hr
  have hmn : R=(m:ℚ)/n := by
    unfold m n
    rw [Int.cast_natCast,Rat.num_div_den]
  have hq : (m:ℚ)^2+42*m*n-7*(n:ℚ)^2=(2*W)^2*m*n := by
    rw [hmn] at he
    field_simp at he
    linear_combination he
  obtain ⟨a,ha⟩ := clear_square m n (2*W) hm hn R.isCoprime_num_den hq (by positivity)
  have ha' : (m:ℚ)*n=(a:ℚ)^2 := by exact_mod_cast ha
  have hr' : R=((a:ℚ)/n)^2 := by
    rw [hmn]
    field_simp
    exact ha'
  refine ⟨(a:ℚ)/n,?_,?_⟩
  · intro hz
    rw [hr',hz] at hr
    norm_num at hr
  · rw [hr'] at he
    linear_combination he

theorem norm_square (α t Y : ℚ) (hα : α=3 ∨ α=6) (ht : t≠0)
    (hY : Y^2=(α^2*t^4)^2-21*(α^2*t^4)+112) :
    ∃ a b : ℚ, a^2-7*b^2=α^2*t^4-21/2 ∧ 2*a*b= -1/2 := by
  have ha : α ≠ 0 := by rcases hα with rfl|rfl <;> norm_num
  have hs : (α*t^2)^2=α^2*t^4 := by ring
  rw [← hs] at hY
  obtain ⟨r,hr,he⟩ := slope_square (α*t^2) Y (by positivity) hY
  refine ⟨r/2,-1/(2*r),?_,?_⟩
  · rw [← hs]
    field_simp
    linear_combination he
  · field_simp

end FctCubeSeven.C6

/-!
The quadratic order used for descent on the sixth twist of
Poonen, Schaefer and Stoll. Round the imaginary coordinate first,
then the trace. The squared distance is at most eleven sixteenths.
-/
namespace FctCubeSeven.C6

open QuadraticAlgebra

abbrev Order7 := QuadraticAlgebra ℤ (-2) 1
abbrev K7 := QuadraticAlgebra ℚ (-2) 1
def s7 : Order7 := 2*QuadraticAlgebra.omega-1

theorem domain : IsDomain Order7 := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  rw [isSquare_iff_exists_sq]
  rintro ⟨t,ht⟩
  norm_num [QuadraticAlgebra.discr] at ht
  nlinarith [sq_nonneg t]

theorem norm_four (x : Order7) :
    4*x.norm = (2*x.re+x.im)^2+7*x.im^2 := by
  rw [norm_def]
  ring

theorem norm_nonneg (x : Order7) : 0 ≤ x.norm := by
  nlinarith [norm_four x, sq_nonneg (2*x.re+x.im), sq_nonneg x.im]

theorem norm_pos {x : Order7} (hx : x ≠ 0) : 0 < x.norm := by
  by_contra! h
  apply hx
  have him : x.im = 0 := by
    nlinarith [norm_four x, sq_nonneg (2*x.re+x.im)]
  have hre : x.re = 0 := by
    rw [norm_def,him] at h
    nlinarith
  exact QuadraticAlgebra.ext hre him

private theorem nearest (x d : ℤ) (hd : 0 < d) :
    ∃ n : ℤ, -d ≤ 2*(x-d*n) ∧ 2*(x-d*n) ≤ d := by
  have he := Int.emod_add_mul_ediv x d
  have hn := Int.emod_nonneg x hd.ne'
  have hl := Int.emod_lt_of_pos x hd
  by_cases h : 2*(x % d) ≤ d
  · exact ⟨x/d,by omega,by omega⟩
  · exact ⟨x/d+1,by rw [mul_add,mul_one]; omega,by rw [mul_add,mul_one]; omega⟩

theorem divide (x y : Order7) (hy : y ≠ 0) : ∃ q : Order7, (x-q*y).norm < y.norm := by
  let w := x * star y
  let d := y.norm
  have hd : 0 < d := norm_pos hy
  obtain ⟨b,hb,hb'⟩ := nearest w.im d hd
  let r := w.im-d*b
  obtain ⟨a,ha,ha'⟩ := nearest (2*w.re+r) (2*d) (by omega)
  let s := 2*(w.re-d*a)+r
  have hs : -d ≤ s ∧ s ≤ d := by
    unfold s
    constructor <;> linarith
  have h1 : s^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤d+s by omega)]
  have h2 : 4*r^2 ≤ d^2 := by
    have h2a : 0 ≤ d+2*r := by unfold r; omega
    have h2b : 0 ≤ d-2*r := by unfold r; omega
    nlinarith [mul_nonneg h2a h2b]
  let q : Order7 := ⟨a,b⟩
  have eq : (x-q*y)*star y = w - d • q := by
    rw [sub_mul,mul_assoc,←algebraMap_norm_eq_mul_star,Algebra.smul_def,mul_comm q]
  have h3 : 4*((x-q*y).norm*d)=s^2+7*r^2 := by
    have he := norm_four ((x-q*y)*star y)
    rw [map_mul,QuadraticAlgebra.norm_star,eq] at he
    simpa only [s,r,d,q,re_sub,im_sub,re_smul,im_smul,smul_eq_mul] using he
  refine ⟨q,?_⟩
  change _ < d
  apply lt_of_mul_lt_mul_right _ hd.le
  nlinarith [sq_pos_of_pos hd]

theorem pid : IsPrincipalIdealRing Order7 := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    use 0
    simp only [Set.singleton_zero, Submodule.span_zero]
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have ex : ∃ n : ℕ, ∃ y ∈ I, y ≠ (0 : Order7) ∧ y.norm.toNat = n :=
    ⟨_,x,hx,hx0,rfl⟩
  obtain ⟨y,hy,hy0,hyn⟩ := Nat.find_spec ex
  constructor
  use y
  change I = Ideal.span {y}
  apply le_antisymm
  · intro z hz
    obtain ⟨q,hq⟩ := divide z y hy0
    have hr : z-q*y = 0 := by
      by_contra hr
      have hm := Nat.find_min' ex ⟨z-q*y,I.sub_mem hz (I.mul_mem_left q hy),hr,rfl⟩
      have hp := norm_pos hy0
      omega
    rw [Ideal.mem_span_singleton]
    exact ⟨q, (sub_eq_zero.mp hr).trans (mul_comm q y)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hy

theorem unit_eq {x : Order7} (h : IsUnit x) : x = 1 ∨ x = -1 := by
  have hu := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp h)
  have hm := norm_nonneg x
  have h1 : x.norm = 1 := by omega
  have h2 := norm_four x
  have hi : x.im = 0 := by
    by_contra hn
    have hp : 1 ≤ x.im^2 := by have := sq_pos_of_ne_zero hn; omega
    nlinarith [sq_nonneg (2*x.re+x.im)]
  rw [hi] at h2
  have hr : x.re=1 ∨ x.re= -1 := by
    have he : (x.re-1)*(x.re+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h'|h' <;> omega
  rcases hr with hr|hr
  · exact Or.inl (QuadraticAlgebra.ext hr hi)
  · exact Or.inr (QuadraticAlgebra.ext hr hi)

private theorem prime_of_norm {x : Order7} (h : x.norm = 2 ∨ x.norm = 7 ∨ x.norm = 9) :
    Prime x := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  apply Irreducible.prime
  constructor
  · intro hu
    rcases Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu) with h1|h1 <;> omega
  intro a b he
  rw [he,map_mul] at h
  have h0 : 0 < a.norm*b.norm := by omega
  have ha : 1 ≤ a.norm := by
    by_contra! h'
    have he' : a.norm = 0 := by have := norm_nonneg a; omega
    rw [he',zero_mul] at h0
    omega
  have hb : 1 ≤ b.norm := by
    by_contra! h'
    have he' : b.norm = 0 := by have := norm_nonneg b; omega
    rw [he',mul_zero] at h0
    omega
  have hn : a.norm ≠ 3 := by
    intro h3
    have he' := norm_four a
    rw [h3] at he'
    have hm := congrArg (fun t : ℤ => (t : ZMod 7)) he'
    push_cast at hm
    exact (show ∀ s t : ZMod 7, 4*3 ≠ s^2+7*t^2 by decide +kernel)
      (2*(a.re:ZMod 7)+a.im) a.im hm
  have ha' : a.norm ≤ 9 := by
    have h9 : a.norm*b.norm ≤ 9 := by omega
    nlinarith
  have hl : a.norm = 1 ∨ b.norm = 1 := by
    interval_cases a.norm <;> omega
  rcases hl with h1|h1
  · exact Or.inl (isUnit_iff_norm_isUnit.mpr (by rw [h1]; exact isUnit_one))
  · exact Or.inr (isUnit_iff_norm_isUnit.mpr (by rw [h1]; exact isUnit_one))

theorem prime_beta : Prime (QuadraticAlgebra.omega : Order7) := by
  exact prime_of_norm (Or.inl (by decide +kernel))

theorem prime_betabar : Prime (1-QuadraticAlgebra.omega : Order7) := by
  exact prime_of_norm (Or.inl (by decide +kernel))

theorem prime_s : Prime (2*QuadraticAlgebra.omega-1 : Order7) := by
  exact prime_of_norm (Or.inr (Or.inl (by decide +kernel)))

theorem prime_three : Prime (3 : Order7) := by
  exact prime_of_norm (Or.inr (Or.inr (by decide +kernel)))

end FctCubeSeven.C6

/-!
Two-adic tests for the four quadratic twists used on the sixth
quartic of Poonen, Schaefer and Stoll. The chosen root lifts six
modulo sixteen to thirty-eight modulo sixty-four. Six fourth-power
residues suffice and the two coordinates cannot both be even.
-/
namespace FctCubeSeven.C6

def mask7 (i j k l m : Fin 2) : Order7 :=
  (-1:Order7)^i.val*QuadraticAlgebra.omega^j.val*(1-QuadraticAlgebra.omega)^k.val*s7^l.val*3^m.val

def betaBar64 : Order7 →+* ZMod 64 :=
  (QuadraticAlgebra.lift
    (⟨27,by decide +kernel⟩ : {x : ZMod 64 // x*x=(-2:ℤ) • 1 + (1:ℤ) • x})).toRingHom

theorem betaBar64_beta : betaBar64 QuadraticAlgebra.omega = 27 := by decide +kernel

theorem betaBar64_s : betaBar64 s7 = -11 := by decide +kernel

def beta64 : Order7 →+* ZMod 64 :=
  (QuadraticAlgebra.lift
    (⟨38,by decide +kernel⟩ : {x : ZMod 64 // x*x=(-2:ℤ) • 1 + (1:ℤ) • x})).toRingHom

theorem beta64_beta : beta64 QuadraticAlgebra.omega = 38 := by decide +kernel

theorem beta64_s : beta64 s7 = 11 := by decide +kernel

namespace Local64

private def parity : ZMod 64 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 64) _

private def p4 (i : Fin 6) : ZMod 64 :=
  match i.val with
  | 0 => 0
  | 1 => 16
  | 2 => 1
  | 3 => 17
  | 4 => 33
  | _ => 49

private theorem fourth (x : ZMod 64) :
    ∃ i : Fin 6, x^4 = p4 i ∧ (parity x ≠ 0 → 2 ≤ i.val) := by
  revert x
  decide +kernel

private abbrev square (x : ZMod 64) : Prop :=
  x.val % 8 = 1 ∨ x.val % 32 = 4 ∨ x.val = 0 ∨ x.val = 16

private theorem sq (x : ZMod 64) : square (x^2) := by
  revert x
  decide +kernel

private abbrev A (d : ZMod 64) : Prop := d.val % 8 = 1 ∨ d.val % 8 = 5
private abbrev B (d : ZMod 64) : Prop := d.val % 8 = 1 ∨ d.val % 8 = 5 ∨ d.val % 8 = 6
private abbrev C (d : ZMod 64) : Prop := d.val % 2 = 1
private abbrev D (d : ZMod 64) : Prop := d.val % 8 = 1 ∨ d.val % 8 = 3

set_option maxHeartbeats 1600000 in
private theorem rows (d : ZMod 64) (i j : Fin 6)
    (hd : d.val % 4 ≠ 0) (h : 2 ≤ i.val ∨ 2 ≤ j.val) :
    (square (d^3*p4 i+29*d*p4 j) → A d) ∧
    (square (d^3*p4 i+52*d*p4 j) → B d) ∧
    (square (d^3*p4 i+12*d*p4 j) → C d) ∧
    (square (d^3*p4 i+35*d*p4 j) → D d) := by
  refine ⟨?_,?_,?_,?_⟩
  · revert d i j
    unfold A square
    decide +kernel
  · revert d i j
    unfold B square
    decide +kernel
  · revert d i j
    unfold C square
    decide +kernel
  · revert d i j
    unfold D square
    decide +kernel

theorem sieve (d x y w b : ZMod 64)
    (hd : d.val % 4 ≠ 0) (h : parity x ≠ 0 ∨ parity y ≠ 0)
    (he : w^2 = d^3*x^4+b*d*y^4) :
    (b=29 → A d) ∧ (b=52 → B d) ∧
    (b=12 → C d) ∧ (b=35 → D d) := by
  obtain ⟨i,hi,hx⟩ := fourth x
  obtain ⟨j,hj,hy⟩ := fourth y
  obtain ⟨ha,hb,hc,hd'⟩ := rows d i j hd (h.imp hx hy)
  have hs := sq w
  rw [he,hi,hj] at hs
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact ha hs
  · rintro rfl
    exact hb hs
  · rintro rfl
    exact hc hs
  · rintro rfl
    exact hd' hs

end Local64

private theorem both_beta {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    (f : Order7 →+* ZMod 64) {X Y z : L} {D B : Order7} (hx : X ≠ 0)
    (he : Y^2 = X^3 + algebraMap Order7 L B * X)
    (hz : X = algebraMap Order7 L D * z^2)
    (hd : (f D).val % 4 ≠ 0) :
    let d := f D
    (f B=29 → d.val % 8 = 1 ∨ d.val % 8 = 5) ∧
    (f B=52 → d.val % 8 = 1 ∨ d.val % 8 = 5 ∨ d.val % 8 = 6) ∧
    (f B=12 → d.val % 2 = 1) ∧
    (f B=35 → d.val % 8 = 1 ∨ d.val % 8 = 3) := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  let p := ZMod.castHom (by decide : 2 ∣ 64) (ZMod 2)
  have he' : Y^2 = X^3 + algebraMap Order7 L 0 * X^2 + algebraMap Order7 L B * X := by
    simpa only [map_zero,zero_mul,add_zero] using he
  obtain ⟨x,y,w,hxy,hw⟩ := C4.primitive_cover (p.comp f) D 0 B hx he' hz
  apply Local64.sieve (f D) (f x) (f y) (f w) (f B) hd hxy
  simpa only [map_pow,map_add,map_mul,map_zero,zero_mul,add_zero] using congrArg f hw

theorem beta_sieve {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    {X Y z : L} {D B : Order7} (hx : X ≠ 0)
    (he : Y^2 = X^3 + algebraMap Order7 L B * X)
    (hz : X = algebraMap Order7 L D * z^2)
    (hd : (beta64 D).val % 4 ≠ 0) :
    let d := beta64 D
    (B= -9*s7 → d.val % 8 = 1 ∨ d.val % 8 = 5) ∧
    (B= -36*s7 → d.val % 8 = 1 ∨ d.val % 8 = 5 ∨ d.val % 8 = 6) ∧
    (B=36*s7 → d.val % 2 = 1) ∧
    (B=9*s7 → d.val % 8 = 1 ∨ d.val % 8 = 3) := by
  obtain ⟨ha,hb,hc,hd'⟩ := both_beta beta64 hx he hz hd
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact ha (by decide +kernel)
  · rintro rfl
    exact hb (by decide +kernel)
  · rintro rfl
    exact hc (by decide +kernel)
  · rintro rfl
    exact hd' (by decide +kernel)

theorem beta_bar_sieve {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    {X Y z : L} {D B : Order7} (hx : X ≠ 0)
    (he : Y^2 = X^3 + algebraMap Order7 L B * X)
    (hz : X = algebraMap Order7 L D * z^2)
    (hd : (betaBar64 D).val % 4 ≠ 0) :
    let d := betaBar64 D
    (B=9*s7 → d.val % 8 = 1 ∨ d.val % 8 = 5) ∧
    (B=36*s7 → d.val % 8 = 1 ∨ d.val % 8 = 5 ∨ d.val % 8 = 6) ∧
    (B= -36*s7 → d.val % 2 = 1) ∧
    (B= -9*s7 → d.val % 8 = 1 ∨ d.val % 8 = 3) := by
  obtain ⟨ha,hb,hc,hd'⟩ := both_beta betaBar64 hx he hz hd
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact ha (by decide +kernel)
  · rintro rfl
    exact hb (by decide +kernel)
  · rintro rfl
    exact hc (by decide +kernel)
  · rintro rfl
    exact hd' (by decide +kernel)

end FctCubeSeven.C6

/-!
Odd prime filters in the quadratic order for the sixth quartic
of Poonen, Schaefer and Stoll. At three we work in the nine element
residue field. At the radical above seven the unit coefficient of
the first term of least valuation must reduce to a square.
-/
namespace FctCubeSeven.C6

open QuadraticAlgebra IsDedekindDomain

namespace LocalOdd

variable {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]

theorem integral_cover (p : Order7) (hp : Prime p) {D B : Order7} {X Y z : L}
    (hx : X ≠ 0) (he : Y^2=X^3+algebraMap Order7 L B*X)
    (hz : X=algebraMap Order7 L D*z^2) :
    ∃ x y w : Order7, (¬p ∣ x ∨ ¬p ∣ y) ∧ w^2 = D^3*x^4+B*D*y^4 := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  let v : HeightOneSpectrum Order7 :=
    ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,
      fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩
  obtain ⟨n,d,hn⟩ := v.exists_primeCompl_mul_eq_or_mul_eq z
  have hd : ¬p ∣ (d:Order7) := fun h => d.prop (Ideal.mem_span_singleton.mpr h)
  have hxy : ∃ x y : Order7, (¬p ∣ x ∨ ¬p ∣ y) ∧
      z*algebraMap Order7 L y=algebraMap Order7 L x := by
    rcases hn with hn|hn
    · exact ⟨n,d,Or.inr hd,hn⟩
    · exact ⟨d,n,Or.inl hd,hn⟩
  obtain ⟨x,y,hxy,hz'⟩ := hxy
  have hzn : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    simp [hz] at hx
  let q := Y/z*(algebraMap Order7 L y)^2
  let t := D^3*x^4+B*D*y^4
  have hs : q^2 = algebraMap Order7 L t := by
    unfold q t
    rw [hz] at he
    simp only [map_add,map_mul,map_pow,← hz']
    field_simp
    linear_combination (algebraMap Order7 L y)^4*he
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := Order7)
    (K := L) (x := q) (n := 2) (by decide) (IsIntegrallyClosed.isIntegral_iff.mpr ⟨t,hs.symm⟩)
  refine ⟨x,y,w,hxy,?_⟩
  apply IsFractionRing.injective Order7 L
  rw [map_pow,hw]
  exact hs

private abbrev F9 := QuadraticAlgebra (ZMod 3) ((Int.castRingHom (ZMod 3)) (-2))
  ((Int.castRingHom (ZMod 3)) 1)

private def f : Order7 →+* F9 := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 3)) (-2) 1

private theorem three_zero : (3 : F9) = 0 := by
  apply QuadraticAlgebra.ext <;> decide +kernel

private theorem nine_zero : (9 : F9) = 0 := by
  apply QuadraticAlgebra.ext <;> decide +kernel

private theorem one_ne_neg : (1:F9) ≠ -1 := by
  intro h
  exact (by decide : (1:ZMod 3) ≠ -1) (congrArg QuadraticAlgebra.re h)

private theorem ker3 (x : Order7) : f x = 0 ↔ 3 ∣ x := by
  constructor
  · intro h
    have hr : (x.re:ZMod 3) = 0 := congrArg QuadraticAlgebra.re h
    have hi : (x.im:ZMod 3) = 0 := congrArg QuadraticAlgebra.im h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re 3).mp hr
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 3).mp hi
    norm_num at ha hb
    refine ⟨⟨a,b⟩,?_⟩
    rw [show (3:Order7)=1+1+1 by norm_num,add_mul,add_mul,one_mul]
    apply QuadraticAlgebra.ext
    · simp only [re_add]; linarith
    · simp only [im_add]; linarith
  · rintro ⟨y,rfl⟩
    rw [map_mul,show f 3=0 by exact (map_ofNat f 3).trans three_zero,zero_mul]

private theorem fourth (x : F9) : x=0 ∨ x^4=1 ∨ x^4= -1 := by
  have h : ∀ a b : ZMod 3, let t : F9 := ⟨a,b⟩;
      (a=0 ∧ b=0) ∨ ((t^4).re=1 ∧ (t^4).im=0) ∨ ((t^4).re= -1 ∧ (t^4).im=0) := by
    decide +kernel
  rcases h x.re x.im with h|h|h
  · exact Or.inl (QuadraticAlgebra.ext h.1 h.2)
  · exact Or.inr (Or.inl (QuadraticAlgebra.ext h.1 h.2))
  · exact Or.inr (Or.inr (QuadraticAlgebra.ext h.1 h.2))

private theorem eighth (x : F9) : x=0 ∨ x^8=1 := by
  rcases fourth x with h|h|h
  · exact Or.inl h
  · right; rw [show x^8=(x^4)^2 by ring,h,one_pow]
  · right; rw [show x^8=(x^4)^2 by ring,h]; ring

private theorem cube_unit (x y w A B : Order7) (ha : (f A)^4= -1)
    (he : w^2=A*x^4+9*B*y^4) : 3 ∣ x ∧ 3 ∣ w := by
  have hw : (f w)^2=f A*(f x)^4 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,nine_zero,zero_mul,add_zero] using congrArg f he
  have hx : f x = 0 := by
    by_contra hn
    have hx := (eighth (f x)).resolve_left hn
    have ht : (f w)^8= -1 := by
      rw [show (f w)^8=((f w)^2)^4 by ring,hw,mul_pow,ha,
        show ((f x)^4)^4=((f x)^8)^2 by ring,hx]
      ring
    rcases eighth (f w) with h|h
    · rw [h,zero_pow (by decide : 8≠0)] at ht
      exact (neg_ne_zero.mpr one_ne_zero) ht.symm
    · exact one_ne_neg (h.symm.trans ht)
  refine ⟨(ker3 x).mp hx,prime_three.dvd_of_dvd_pow ((ker3 (w^2)).mp ?_)⟩
  rw [map_pow,hw,hx]
  ring

private theorem cube_regular (x y w D B : Order7) (hD : (f D)^4= -1) (hB : (f B)^2= -1)
    (hxy : ¬3 ∣ x ∨ ¬3 ∣ y)
    (he : w^2=D^3*x^4+9*B*D*y^4) : False := by
  let _ : IsDomain Order7 := domain
  have h1 : (f (D^3))^4= -1 := by rw [map_pow,←pow_mul,mul_comm 3 4,pow_mul,hD]; ring
  have h2 : (f (B*D))^4= -1 := by
    rw [map_mul,mul_pow,hD,show f B ^ 4=((f B)^2)^2 by ring,hB]
    ring
  rw [mul_assoc (9:Order7) B D] at he
  obtain ⟨hx,⟨t,rfl⟩⟩ := cube_unit x y w (D^3) (B*D) h1 he
  have hy := hxy.resolve_left (not_not.mpr hx)
  obtain ⟨u,rfl⟩ := hx
  have ht : t^2=(B*D)*y^4+9*(D^3)*u^4 := by
    apply mul_left_cancel₀ (by norm_num : (9:Order7) ≠ 0)
    linear_combination he
  exact hy (cube_unit y u t (B*D) (D^3) h2 ht).1

private theorem cube_odd {a w : Order7} (he : w^2=27*a) : 3 ∣ a := by
  let _ : IsDomain Order7 := domain
  have ht : 3 ∣ w := prime_three.dvd_of_dvd_pow
    (show (3:Order7) ∣ w^2 from ⟨9*a,by linear_combination he⟩)
  obtain ⟨t,rfl⟩ := ht
  have ht : t^2=3*a := by
    apply mul_left_cancel₀ (by norm_num : (9:Order7) ≠ 0)
    linear_combination he
  obtain ⟨s,rfl⟩ := prime_three.dvd_of_dvd_pow (show (3:Order7) ∣ t^2 from ⟨a,ht⟩)
  refine ⟨s^2,?_⟩
  apply mul_left_cancel₀ prime_three.ne_zero
  linear_combination -ht

private theorem cube_ramified (x y w D B : Order7) (hD : (f D)^4=1) (hB : (f B)^2= -1)
    (hxy : ¬3 ∣ x ∨ ¬3 ∣ y)
    (he : w^2=(3*D)^3*x^4+9*B*(3*D)*y^4) : False := by
  have hk := cube_odd (show w^2=27*(D^3*x^4+B*D*y^4) by linear_combination he)
  have hr := (ker3 _).mpr hk
  simp only [map_add,map_mul,map_pow] at hr
  have ht : (f x)^8 + (f y)^8 = 0 := by
    have hv := eq_neg_of_add_eq_zero_left hr
    have hv' := congrArg (fun t : F9 => t^2) hv
    simp only [mul_pow,neg_sq,← pow_mul] at hv'
    norm_num only [Nat.reduceMul] at hv'
    rw [hB,show f D ^ 6=(f D)^4*(f D)^2 by ring,hD,one_mul] at hv'
    linear_combination (f D)^2*hv' - ((f x)^8+(f y)^8)*hD
  rcases eighth (f x) with hx|hx <;> rcases eighth (f y) with hy|hy
  · exact hxy.elim (fun h => h ((ker3 x).mp hx)) (fun h => h ((ker3 y).mp hy))
  · rw [hx,hy,zero_pow (by decide : 8≠0),zero_add] at ht
    exact one_ne_zero ht
  · rw [hx,hy,zero_pow (by decide : 8≠0),add_zero] at ht
    exact one_ne_zero ht
  · rw [hx,hy] at ht
    exact one_ne_neg (eq_neg_of_add_eq_zero_left ht)

private theorem mask3 (i j k l : Fin 2) :
    (f (mask7 i j k l 0))^4 = if j=k then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply QuadraticAlgebra.ext <;> decide +kernel

theorem three (i j k l m : Fin 2) (x y w B : Order7)
    (hB : (f B)^2 = -1)
    (hxy : ¬3 ∣ x ∨ ¬3 ∣ y)
    (he : w^2=(mask7 i j k l m)^3*x^4+9*B*mask7 i j k l m*y^4) : (m=0 ↔ j=k) := by
  fin_cases m
  · have hjk : j=k := by
      by_contra hn
      have hd := mask3 i j k l
      rw [ite_eq_right hn] at hd
      exact cube_regular x y w _ B hd hB hxy he
    exact iff_of_true rfl hjk
  · have hjk : j≠k := by
      intro hjk
      have hd := mask3 i j k l
      rw [ite_eq_left hjk] at hd
      have hm : mask7 i j k l 1=3*mask7 i j k l 0 := by simp [mask7]; ring
      change w^2=(mask7 i j k l 1)^3*x^4+9*B*mask7 i j k l 1*y^4 at he
      rw [hm] at he
      exact cube_ramified x y w _ B hd hB hxy he
    exact iff_of_false (by decide) hjk

end LocalOdd

theorem three_sieve {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    {X Y z : L} {i j k l m : Fin 2} {B : Order7}
    (hx : X ≠ 0) (he : Y^2=X^3+algebraMap Order7 L B*X)
    (hz : X=algebraMap Order7 L (mask7 i j k l m)*z^2)
    (hb : B= -9*s7 ∨ B= -36*s7 ∨ B=36*s7 ∨ B=9*s7) : (m=0 ↔ j=k) := by
  obtain ⟨x,y,w,hxy,hw⟩ := LocalOdd.integral_cover 3 prime_three hx he hz
  rcases hb with rfl|rfl|rfl|rfl
  · exact LocalOdd.three i j k l m x y w (-s7) (by apply QuadraticAlgebra.ext <;> decide +kernel) hxy
      (by linear_combination hw)
  · exact LocalOdd.three i j k l m x y w (-4*s7) (by apply QuadraticAlgebra.ext <;> decide +kernel) hxy
      (by linear_combination hw)
  · exact LocalOdd.three i j k l m x y w (4*s7) (by apply QuadraticAlgebra.ext <;> decide +kernel) hxy
      (by linear_combination hw)
  · exact LocalOdd.three i j k l m x y w s7 (by apply QuadraticAlgebra.ext <;> decide +kernel) hxy
      (by linear_combination hw)

namespace LocalOdd

private def g : Order7 →+* ZMod 7 :=
  (QuadraticAlgebra.lift
    (⟨4,by decide +kernel⟩ : {x : ZMod 7 // x*x=(-2:ℤ) • 1 + (1:ℤ) • x})).toRingHom

private theorem gs : g s7 = 0 := by decide +kernel

private theorem ker7 (x : Order7) : g x = 0 ↔ s7 ∣ x := by
  constructor
  · intro h
    change x.re • (1:ZMod 7) + x.im • (4:ZMod 7) = 0 at h
    have he : ((x.re+4*x.im:ℤ):ZMod 7) = 0 := by
      push_cast
      simpa only [zsmul_eq_mul,mul_one,mul_comm] using h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp he
    norm_num at ha
    refine ⟨⟨a,x.im-2*a⟩,?_⟩
    change x = (⟨-1,2⟩ : Order7) * ⟨a,x.im-2*a⟩
    apply QuadraticAlgebra.ext
    · simp only [re_mul]; linarith
    · simp only [im_mul]; ring
  · rintro ⟨y,rfl⟩
    rw [map_mul,gs,zero_mul]

private theorem unit7 (x y w D E : Order7) (hd : g D ≠ 0) (he : g E ≠ 0)
    (hxy : ¬s7 ∣ x ∨ ¬s7 ∣ y) (hh : w^2=D*x^4+s7*E*y^4) : (g D)^3 = 1 := by
  let _ : IsDomain Order7 := domain
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hr : g w ^ 2 = g D * g x ^ 4 := by
    simpa only [map_pow,map_add,map_mul,gs,zero_mul,add_zero] using congrArg g hh
  have hx : g x ≠ 0 := by
    intro hx
    have hx' := (ker7 x).mp hx
    have hy : g y ≠ 0 := fun h => (hxy.resolve_left (not_not.mpr hx')) ((ker7 y).mp h)
    have hw : s7 ∣ w := prime_s.dvd_of_dvd_pow (show s7 ∣ w^2 from (ker7 _).mp (by
      rw [map_pow,hr,hx]; ring))
    obtain ⟨a,rfl⟩ := hx'
    obtain ⟨b,rfl⟩ := hw
    have hs : s7*b^2=D*s7^3*a^4+E*y^4 := by
      apply mul_left_cancel₀ (show s7 ≠ 0 from prime_s.ne_zero)
      linear_combination hh
    have hy0 : g E * (g y)^4 = 0 := by
      simpa [gs] using congrArg g hs.symm
    exact (mul_ne_zero he (pow_ne_zero 4 hy)) hy0
  exact (show ∀ a b c : ZMod 7, a≠0 → b≠0 → c^2=a*b^4 → a^3=1 by decide +kernel)
    _ _ _ hd hx hr

private theorem mask_cube (i j k m : Fin 2) :
    (g (mask7 i j k 0 m))^3 = if i=m then 1 else -1 := by
  revert i j k m
  decide +kernel

private theorem seven (i j k l m : Fin 2) (x y w J : Order7)
    (hj : g J ≠ 0)
    (hxy : ¬s7 ∣ x ∨ ¬s7 ∣ y)
    (he : w^2=(mask7 i j k l m)^3*x^4+s7*J*mask7 i j k l m*y^4) :
    ((g J)^3 = -1 → (i=m ↔ l=0)) ∧ ((g J)^3 = 1 → i=m) := by
  let _ : IsDomain Order7 := domain
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let D := mask7 i j k 0 m
  have hc : (g D)^3=if i=m then 1 else -1 := mask_cube i j k m
  have hd : g D ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3≠0)] at hc
    split at hc <;> revert hc <;> decide +kernel
  have hue : g (J*D) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hj hd
  have hud : g (D^3) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 3 hd
  fin_cases l
  · have hh := unit7 x y w _ _ hud hue hxy (by
      change w^2=D^3*x^4+s7*J*D*y^4 at he
      linear_combination he)
    rw [map_pow,hc] at hh
    have hi : i=m := by
      by_contra hi
      rw [ite_eq_right hi] at hh
      exact (by decide : (-1:ZMod 7)^3 ≠ 1) hh
    exact ⟨fun _ => iff_of_true hi rfl, fun _ => hi⟩
  · have hm : mask7 i j k 1 m = s7*D := by simp [D,mask7]; ring
    change w^2=(mask7 i j k 1 m)^3*x^4+s7*J*mask7 i j k 1 m*y^4 at he
    rw [hm] at he
    have hw : s7 ∣ w := prime_s.dvd_of_dvd_pow (show s7 ∣ w^2 from
      ⟨s7^2*D^3*x^4+s7*J*D*y^4,by linear_combination he⟩)
    obtain ⟨t,rfl⟩ := hw
    have hh := unit7 y x t _ _ hue hud hxy.symm (by
      apply mul_left_cancel₀ (pow_ne_zero 2 (show s7 ≠ 0 from prime_s.ne_zero))
      linear_combination he)
    rw [map_mul,mul_pow,hc] at hh
    constructor
    · intro hj'
      have hi : i≠m := by
        intro hi
        rw [ite_eq_left hi,hj'] at hh
        exact (by decide : (-1:ZMod 7)*1 ≠ 1) hh
      exact iff_of_false hi (by decide)
    · intro hj'
      by_contra hi
      rw [ite_eq_right hi,hj'] at hh
      exact (by decide : (1:ZMod 7)* -1 ≠ 1) hh

end LocalOdd

theorem seven_sieve {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    {X Y z : L} {i j k l m : Fin 2} {B : Order7}
    (hx : X ≠ 0) (he : Y^2=X^3+algebraMap Order7 L B*X)
    (hz : X=algebraMap Order7 L (mask7 i j k l m)*z^2)
    (_hb : B= -9*s7 ∨ B= -36*s7 ∨ B=36*s7 ∨ B=9*s7) :
    (B= -9*s7 ∨ B= -36*s7 → ((i=m) ↔ l=0)) ∧ (B=36*s7 ∨ B=9*s7 → i=m) := by
  obtain ⟨x,y,w,hxy,hw⟩ := LocalOdd.integral_cover s7 prime_s hx he hz
  constructor
  · rintro (rfl|rfl)
    · exact (LocalOdd.seven i j k l m x y w (-9) (by decide +kernel) hxy
        (by linear_combination hw)).1 (by decide +kernel)
    · exact (LocalOdd.seven i j k l m x y w (-36) (by decide +kernel) hxy
        (by linear_combination hw)).1 (by decide +kernel)
  · rintro (rfl|rfl)
    · exact (LocalOdd.seven i j k l m x y w 36 (by decide +kernel) hxy
        (by linear_combination hw)).2 (by decide +kernel)
    · exact (LocalOdd.seven i j k l m x y w 9 (by decide +kernel) hxy
        (by linear_combination hw)).2 (by decide +kernel)

end FctCubeSeven.C6

/-!
Square class support for the two isogenies on the sixth twist of
Poonen, Schaefer and Stoll. Cancel the greatest common factor of
the two terms in the plane product before extracting a square.
Over the quadratic order this leaves five binary exponents.
-/
namespace FctCubeSeven.C6

section Support
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private theorem extract_factor {a b c : R} (ha : a ≠ 0) (hs : a*b=c^2) :
    ∃ d z : R, d ∣ a ∧ d ∣ b ∧ a=d*z^2 := by
  obtain ⟨u,v,g,hcop,hu,hv⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
  have hg : g ≠ 0 := left_ne_zero_of_mul (hu.symm ▸ ha : g*u≠0)
  have he : c^2 = g^2*(u*v) := by rw [← hs,← hu,← hv]; ring
  obtain ⟨w,hw⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (show g^2 ∣ c^2 from ⟨u*v,he⟩)
  have hq : u*v=w^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [←he,hw,mul_pow]
  obtain ⟨z,r,hr⟩ := exists_associated_pow_of_mul_eq_pow' hcop.isCoprime hq
  have hd : g*(r:R) ∣ g := ⟨↑(r⁻¹:Rˣ), by simp [mul_assoc]⟩
  refine ⟨g*(r:R),z,hd.trans ⟨u,hu.symm⟩,hd.trans ⟨v,hv.symm⟩,?_⟩
  rw [← hu,←hr]
  ring

private theorem factors {a b B w : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) (hw : a*b*(a^2+B*b^2)=w^2) :
    ∃ d z : R, d ∣ B ∧ a*b=d*z^2 := by
  obtain ⟨d,z,hd,he,hf⟩ := extract_factor (mul_ne_zero ha hb) hw
  have hc : IsCoprime (a^2+B*b^2) b := by
    rw [show B*b^2=B*b*b by ring]
    exact (hab.pow_left (m:=2)).add_mul_right_left _
  have hk := hc.of_isCoprime_of_dvd_left he
  have hu := hk.dvd_of_dvd_mul_right hd
  refine ⟨d,z,(hk.pow_right (n:=2)).dvd_of_dvd_mul_right ?_,hf⟩
  have hm := dvd_sub he (show d ∣ a^2 by rw [sq]; exact hu.mul_right _)
  rw [add_sub_cancel_left] at hm
  exact hm

variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

theorem support {X Y : K} {B : R} (hx : X ≠ 0)
    (he : Y^2=X^3+algebraMap R K B*X) :
    ∃ d : R, ∃ z : K, d ∣ B ∧ X=algebraMap R K d*z^2 := by
  let f := algebraMap R K
  let a := IsFractionRing.num R X
  let b : R := IsFractionRing.den R X
  have hb : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R X).prop
  have hb' : f b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den R X).prop
  have hac : X*f b = f a := ((div_eq_iff hb').mp (IsFractionRing.mk'_num_den' R X)).symm
  have ha : a≠0 := by
    intro h
    rw [h,map_zero] at hac
    exact mul_ne_zero hx hb' hac
  let q := Y*(f b)^2
  let t := a*b*(a^2+B*b^2)
  have ht : q^2=f t := by
    unfold q t
    simp only [map_mul,map_pow,map_add,← hac]
    change Y^2 = X^3+f B*X at he
    rw [mul_pow,he]
    ring
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R)
    (K := K) (x := q) (n := 2) (by decide) (IsIntegrallyClosed.isIntegral_iff.mpr ⟨t,ht.symm⟩)
  have hs : t=w^2 := by
    apply IsFractionRing.injective R K
    rw [map_pow,hw]
    exact ht.symm
  obtain ⟨d,z,hd,hz⟩ := factors ha hb (IsFractionRing.num_den_reduced R X).isCoprime hs
  refine ⟨d,f z/f b,hd,?_⟩
  change X = f d*(f z/f b)^2
  rw [div_pow,←mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hb')).mpr
  rw [←map_pow f z,←map_mul,←hz,map_mul,←hac]
  ring

private theorem strip {p g M : R} (hp : Prime p) (n : ℕ) (h : g ∣ p^n*M) :
    ∃ i : Fin 2, ∃ z k : R, k ∣ M ∧ g=p^i.val*z^2*k := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact ⟨0,1,g,h,by simp⟩
  | succ n ih =>
    by_cases hd : p ∣ g
    · obtain ⟨r,rfl⟩ := hd
      rw [pow_succ',mul_assoc] at h
      obtain ⟨i,z,k,hk,hz⟩ := ih ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
      rw [hz]
      by_cases hi : i.val=0
      · exact ⟨1,z,k,hk,by rw [hi]; simp [mul_assoc]⟩
      · have ht : i.val=1 := by omega
        exact ⟨0,p*z,k,hk,by rw [ht]; change _=p^0*(p*z)^2*k; ring⟩
    · exact ⟨0,1,g,(hp.coprime_iff_not_dvd.mpr hd).symm.pow_right.dvd_of_dvd_mul_left h,
        by simp⟩

end Support

private theorem binary_mask {d B : Order7} (hd : d ∣ B)
    (hB : B = -9*s7 ∨ B = -36*s7 ∨ B = 36*s7 ∨ B = 9*s7) :
    ∃ i j k l m : Fin 2, ∃ z : Order7, d=mask7 i j k l m*z^2 := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  let r : Order7 := QuadraticAlgebra.omega
  have h : B ∣ r^2*((1-r)^2*(s7^1*(3^2*1))) := by
    have hm : r*(1-r) = 2 := by unfold r; decide +kernel
    rw [show r^2*((1-r)^2*(s7^1*(3^2*1))) = 9*(r*(1-r))^2*s7 by ring,hm]
    rcases hB with rfl|rfl|rfl|rfl
    · exact ⟨-4,by ring⟩
    · exact ⟨-1,by ring⟩
    · exact ⟨1,by ring⟩
    · exact ⟨4,by ring⟩
  obtain ⟨j,z0,d0,hd0,h0⟩ := strip prime_beta 2 (hd.trans h)
  obtain ⟨k,z1,d1,hd1,h1⟩ := strip prime_betabar 2 hd0
  obtain ⟨l,z2,d2,hd2,h2⟩ := strip (show Prime s7 from prime_s) 1 hd1
  obtain ⟨m,z3,d3,hd3,h3⟩ := strip prime_three 2 hd2
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, d3=(-1:Order7)^i.val := by
    rcases unit_eq (isUnit_of_dvd_one hd3) with hu|hu
    · exact ⟨0,by simpa using hu⟩
    · exact ⟨1,by simpa using hu⟩
  refine ⟨i,j,k,l,m,z0*z1*z2*z3,?_⟩
  rw [h0,h1,h2,h3,hi]
  unfold mask7
  ring

theorem masks {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    {X Y : L} {B : Order7} (hx : X ≠ 0) (he : Y^2=X^3+algebraMap Order7 L B*X)
    (hB : B = -9*s7 ∨ B = -36*s7 ∨ B = 36*s7 ∨ B = 9*s7) :
    ∃ i j k l m : Fin 2, ∃ z : L, X=algebraMap Order7 L (mask7 i j k l m)*z^2 := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  obtain ⟨d,z,hd,hz⟩ := support hx he
  obtain ⟨i,j,k,l,m,w,hw⟩ := binary_mask hd hB
  refine ⟨i,j,k,l,m,algebraMap Order7 L w*z,?_⟩
  rw [hz,hw,map_mul,map_pow,mul_pow,mul_assoc]

end FctCubeSeven.C6

/-!
The four simultaneous square class bounds for the sixth quartic
of Poonen, Schaefer and Stoll. The two inert and ramified tests
are combined with both dyadic embeddings. The order is the
quadratic order of discriminant minus seven.
-/
namespace FctCubeSeven.C6

private theorem ok (i j k l m : Fin 2) :
    (beta64 (mask7 i j k l m)).val % 4 ≠ 0 ∧ (betaBar64 (mask7 i j k l m)).val % 4 ≠ 0 := by
  revert i j k l m
  decide +kernel

private abbrev a3 (d : Order7) := d=1 ∨ d= -s7
private abbrev b3 (d : Order7) := d=1 ∨ d=s7
private def a6 (d : Order7) :=
  d=1 ∨ d= -s7 ∨ d= -3*QuadraticAlgebra.omega ∨ d=3*QuadraticAlgebra.omega*s7
private def b6 (d : Order7) :=
  d=1 ∨ d=s7 ∨ d= -3*(1-QuadraticAlgebra.omega) ∨ d= -3*(1-QuadraticAlgebra.omega)*s7

private instance decA (d : Order7) : Decidable (a6 d) := by
  unfold a6
  infer_instance

private instance decB (d : Order7) : Decidable (b6 d) := by
  unfold b6
  infer_instance

set_option maxHeartbeats 1800000 in
private theorem check (i j k l m : Fin 2) (ht : m=0 ↔ j=k) :
    let d := mask7 i j k l m
    let u := (beta64 d).val
    let v := (betaBar64 d).val
    (((i=m) ↔ l=0) → (u % 8 = 1 ∨ u % 8 = 5) →
       (v % 8 = 1 ∨ v % 8 = 3) → a3 d) ∧
    (((i=m) ↔ l=0) → (u % 8 = 1 ∨ u % 8 = 5 ∨ u % 8 = 6) →
       v % 2 = 1 → a6 d) ∧
    (i=m → u % 2 = 1 → (v % 8 = 1 ∨ v % 8 = 5 ∨ v % 8 = 6) → b6 d) ∧
    (i=m → (u % 8 = 1 ∨ u % 8 = 3) →
       (v % 8 = 1 ∨ v % 8 = 5) → b3 d) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> revert i j k l m <;> decide +kernel

variable {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]

private theorem classes {X Y : L} {B : Order7} (hx : X ≠ 0)
    (he : Y^2=X^3+algebraMap Order7 L B*X)
    (hB : B = -9*s7 ∨ B = -36*s7 ∨ B = 36*s7 ∨ B = 9*s7) :
    ∃ d : Order7, ∃ z : L, X=algebraMap Order7 L d*z^2 ∧
      (B= -9*s7 → a3 d) ∧ (B= -36*s7 → a6 d) ∧
      (B=36*s7 → b6 d) ∧ (B=9*s7 → b3 d) := by
  obtain ⟨i,j,k,l,m,z,hz⟩ := masks hx he hB
  obtain ⟨h₁,h₂⟩ := ok i j k l m
  obtain ⟨q,r,s,t⟩ := beta_sieve hx he hz h₁
  obtain ⟨q',r',s',t'⟩ := beta_bar_sieve hx he hz h₂
  have ht := three_sieve hx he hz hB
  obtain ⟨ha,hb⟩ := seven_sieve hx he hz hB
  obtain ⟨a,b,c,d⟩ := check i j k l m ht
  exact ⟨_,z,hz,fun h => a (ha (Or.inl h)) (q h) (t' h),
    fun h => b (ha (Or.inr h)) (r h) (s' h),
    fun h => c (hb (Or.inl h)) (s h) (r' h),
    fun h => d (hb (Or.inr h)) (t h) (q' h)⟩

theorem six {X Y : L} (hx : X≠0)
    (he : Y^2=X^3-36*(algebraMap Order7 L s7)*X) :
    ∃ z : L, X=z^2 ∨ X= -(algebraMap Order7 L s7)*z^2 ∨
      X= -3*algebraMap Order7 L QuadraticAlgebra.omega*z^2 ∨
      X=3*algebraMap Order7 L QuadraticAlgebra.omega*(algebraMap Order7 L s7)*z^2 := by
  have h : Y^2=X^3+algebraMap Order7 L (-36*s7)*X := by
    rw [map_mul,map_neg,map_ofNat,neg_mul,neg_mul,← sub_eq_add_neg]
    exact he
  obtain ⟨d,z,hz,_,hh,_⟩ := classes hx h (Or.inr (Or.inl rfl))
  refine ⟨z,?_⟩
  rcases hh rfl with rfl|rfl|rfl|rfl
  · exact Or.inl (by simpa only [map_one,one_mul] using hz)
  · exact Or.inr (Or.inl (by simpa only [map_neg] using hz))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [map_mul,map_neg,map_ofNat] using hz)))
  · exact Or.inr (Or.inr (Or.inr (by simpa only [map_mul,map_ofNat] using hz)))

theorem dual_six (L : Type) [Field L] [CharZero L] [Algebra Order7 L] [IsFractionRing Order7 L] :
    Kummer.Dual 0 (-36*algebraMap Order7 L s7) := by
  intro x y hx hy
  let s := algebraMap Order7 L s7
  have he : (y/8)^2=(x/4)^3+algebraMap Order7 L (9*s7)*(x/4) := by
    rw [map_mul,map_ofNat]
    linear_combination hy/64
  obtain ⟨d,z,hz,_,_,_,hh⟩ := classes (div_ne_zero hx (by norm_num)) he
    (Or.inr (Or.inr (Or.inr rfl)))
  rcases hh rfl with rfl|rfl
  · left
    rw [map_one,one_mul] at hz
    exact ⟨2*z,by linear_combination 4*hz⟩
  · right
    exact ⟨24*s*z,by unfold s; linear_combination 576*(algebraMap Order7 L s7)*hz⟩

theorem beta_nonzero (L : Type) [Field L] [Algebra Order7 L] [IsFractionRing Order7 L] :
    algebraMap Order7 L QuadraticAlgebra.omega ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Order7 L)).mpr prime_beta.ne_zero

theorem beta_power (L : Type) [Field L] [Algebra Order7 L] :
    10 + algebraMap Order7 L QuadraticAlgebra.omega =
      algebraMap Order7 L s7 * (algebraMap Order7 L QuadraticAlgebra.omega)^4 := by
  have hp : 10+QuadraticAlgebra.omega=s7*(QuadraticAlgebra.omega:Order7)^4 := by decide +kernel
  simpa only [map_add,map_ofNat,map_mul,map_pow] using congrArg (algebraMap Order7 L) hp

private theorem nonsquare {p : Order7} (hp : Prime p) :
    ¬ IsSquare (algebraMap Order7 L p) := by
  let _ : IsDomain Order7 := domain
  let _ : IsPrincipalIdealRing Order7 := pid
  rintro ⟨a,h⟩
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=Order7)
    (K:=L) (x:=a) (n:=2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨p,by rw [sq,h]⟩)
  have he : p=v*v := by
    apply IsFractionRing.injective Order7 L
    rw [map_mul,hv,h]
  have hu := (hp.irreducible.isUnit_or_isUnit he).elim id id
  exact hp.not_isUnit (he.symm ▸ hu.mul hu)

theorem nonsquare_three (L : Type) [Field L] [CharZero L] [Algebra Order7 L]
    [IsFractionRing Order7 L] :
    ¬ IsSquare (-9*(10+algebraMap Order7 L QuadraticAlgebra.omega)) := by
  rintro ⟨a,ha⟩
  rw [beta_power] at ha
  apply nonsquare (L:=L) (p:= -s7) prime_s.neg
  refine ⟨a/(3*(algebraMap Order7 L QuadraticAlgebra.omega)^2),?_⟩
  rw [map_neg,div_mul_div_comm,←ha]
  have hn := beta_nonzero L
  field_simp
  ring

theorem classes_three (L : Type) [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    (X Y : L) (hx : X ≠ 0) (he : Y^2=X^3+(-9*(10+algebraMap Order7 L QuadraticAlgebra.omega))*X) :
    IsSquare X ∨ IsSquare (X*(-9*(10+algebraMap Order7 L QuadraticAlgebra.omega))) := by
  let t := algebraMap Order7 L QuadraticAlgebra.omega
  have ht : t ≠ 0 := beta_nonzero L
  rw [beta_power] at he ⊢
  have h : (Y/t^3)^2=(X/t^2)^3+algebraMap Order7 L (-9*s7)*(X/t^2) := by
    rw [map_mul,map_neg,map_ofNat]
    change Y^2 = X^3+ -9*(algebraMap Order7 L s7*t^4)*X at he
    field_simp
    linear_combination he
  obtain ⟨d,z,hz,hh,_⟩ := classes (div_ne_zero hx (pow_ne_zero 2 ht)) h (Or.inl rfl)
  have hm := (div_eq_iff (pow_ne_zero 2 ht)).mp hz
  rcases hh rfl with rfl|rfl
  · left
    rw [hm,map_one,one_mul]
    exact ⟨z*t,by ring⟩
  · right
    rw [hm,map_neg]
    refine ⟨3*algebraMap Order7 L s7*z*t^3,?_⟩
    unfold t
    ring

theorem dual_three (L : Type) [Field L] [Algebra Order7 L] [IsFractionRing Order7 L] :
    Kummer.Classes 0 0 (36*(10+algebraMap Order7 L QuadraticAlgebra.omega))
      (24-6*algebraMap Order7 L QuadraticAlgebra.omega) := by
  intro X Y hx he
  let t := algebraMap Order7 L QuadraticAlgebra.omega
  let s := algebraMap Order7 L s7
  have ht : t ≠ 0 := beta_nonzero L
  rw [beta_power] at he ⊢
  have h : (Y/t^3)^2=(X/t^2)^3+algebraMap Order7 L (36*s7)*(X/t^2) := by
    rw [map_mul,map_ofNat]
    change (Y+0*X)^2=X*(X^2+0*X+36*(s*t^4)) at he
    change _ = _ + 36*s*_
    field_simp
    linear_combination he
  obtain ⟨d,z,hz,_,_,hh,_⟩ := classes (div_ne_zero hx (pow_ne_zero 2 ht)) h
    (Or.inr (Or.inr (Or.inl rfl)))
  have hm := (div_eq_iff (pow_ne_zero 2 ht)).mp hz
  have hu : 24-6*t= -3*(1-t)*s*t^2 := by
    have hp : 24-6*(QuadraticAlgebra.omega:Order7) =
        -3*(1-QuadraticAlgebra.omega)*s7*QuadraticAlgebra.omega^2 := by decide +kernel
    simpa only [map_sub,map_ofNat,map_mul,map_pow,map_one,map_neg] using
      congrArg (algebraMap Order7 L) hp
  change IsSquare X ∨ IsSquare (X*(36*(s*t^4))) ∨ IsSquare (X*(24-6*t)) ∨
    IsSquare (X*(36*(s*t^4)*(24-6*t)))
  rw [hm,hu]
  rcases hh rfl with rfl|rfl|rfl|rfl
  · left
    rw [map_one]
    exact ⟨z*t,by ring⟩
  · right; left
    exact ⟨6*s*z*t^3,by unfold s; ring⟩
  · right; right; right
    rw [map_mul,map_neg,map_ofNat,map_sub,map_one]
    exact ⟨18*(1-t)*s*z*t^4,by unfold s t; ring⟩
  · right; right; left
    rw [map_mul,map_mul,map_neg,map_ofNat,map_sub,map_one]
    exact ⟨3*(1-t)*s*z*t^2,by unfold s t; ring⟩

end FctCubeSeven.C6

/-!
The two completions above two for the sixth Poonen, Schaefer and Stoll
quartic. Substituting six plus sixteen times a parameter before applying
Hensel gives the required precision directly from integrality.
-/
namespace FctCubeSeven.C6

open Polynomial QuadraticAlgebra

private theorem beta_root :
    ∃ u : ℤ_[2], (6+16*(u:ℚ_[2]))^2-(6+16*(u:ℚ_[2]))+2=0 := by
  let F : Polynomial ℤ := C 16*X^2+C 11*X+C 2
  have he : F.aeval (0:ℤ_[2]) = 2 := by simp [F,map_ofNat]
  have hd : F.derivative.aeval (0:ℤ_[2]) = 11 := by
    simp [F,derivative_mul,derivative_pow,map_ofNat]
  have h : ‖F.aeval (0:ℤ_[2])‖ < ‖F.derivative.aeval (0:ℤ_[2])‖ ^ 2 := by
    have h2 : ‖(2:ℤ_[2])‖ < 1 := by
      simpa using (PadicInt.norm_natCast_lt_one_iff (p := 2) (n := 2)).mpr (by decide)
    have h11 : ‖(11:ℤ_[2])‖ = 1 := by
      simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 11)).mpr (by decide)
    rw [he,hd,h11,one_pow]
    exact h2
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have h0 : 16*u^2+11*u+2=0 := by simpa [F,map_ofNat] using hu
  have hq : 16*(u:ℚ_[2])^2+11*(u:ℚ_[2])+2=0 := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) h0
  exact ⟨u,by linear_combination 16*hq⟩

theorem embedding_injective {L : Type} [Field L] [CharZero L]
    (f : Order7 →+* L) : Function.Injective f := by
  intro x y h
  by_contra he
  have hp := norm_pos (sub_ne_zero.mpr he)
  have hn : ((x-y).norm:L) = 0 := by
    rw [← map_intCast f]
    change f (algebraMap ℤ Order7 (x-y).norm) = 0
    rw [algebraMap_norm_eq_mul_star,map_mul,map_sub,h,sub_self,zero_mul]
  exact (Int.cast_ne_zero.mpr hp.ne') hn

private theorem embed_root {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L]
    (r : ℚ_[2]) (hr : r^2-r+2=0) :
    ∃ f : L →+* ℚ_[2], f (algebraMap Order7 L QuadraticAlgebra.omega) = r := by
  have ht : r*r = (-2:ℤ) • (1:ℚ_[2])+(1:ℤ) • r := by
    norm_num [zsmul_eq_mul]
    linear_combination hr
  let g : Order7 →+* ℚ_[2] := (QuadraticAlgebra.lift ⟨r,ht⟩).toRingHom
  refine ⟨IsFractionRing.lift (embedding_injective g),?_⟩
  rw [IsFractionRing.lift_algebraMap]
  change (0:ℤ) • (1:ℚ_[2]) + (1:ℤ) • r = r
  simp

theorem embeddings {L : Type} [Field L] [Algebra Order7 L] [IsFractionRing Order7 L] :
    ∃ f g : L →+* ℚ_[2], let β := algebraMap Order7 L QuadraticAlgebra.omega;
                         (∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2])) ∧ f β+g β=1 := by
  obtain ⟨u,hu⟩ := beta_root
  let r := 6+16*(u:ℚ_[2])
  have hr : r^2-r+2=0 := hu
  obtain ⟨f,hf⟩ := embed_root (L := L) r hr
  obtain ⟨g,hg⟩ := embed_root (L := L) (1-r) (by linear_combination hr)
  exact ⟨f,g,⟨u,hf⟩,by rw [hf,hg];ring⟩

end FctCubeSeven.C6

/-!
A descent on the sixth Poonen, Schaefer and Stoll quartic.
The conics below encode the two tangent divisors above z = 0.
Their integral product together with primitivity fixes a fourth
power class and gives just two octics over the rationals.
-/
namespace FctCubeSeven.C6

def F (u v z : ℤ) :=
  u*v*(2*u^2-3*u*v+2*v^2) + 9*z^2*(u^2-v^2-z^2)

def A (u v z : ℤ) := 2*u*v+9*v^2+9*z^2
def B (u v z : ℤ) := 9*u^2+2*u*v-9*z^2

theorem product (u v z : ℤ) :
    A u v z * B u v z - 112*u^2*v^2 = 9 * F u v z := by
  unfold A B F
  ring

private theorem family (x y z : ℤ) (hf : Quartic 5 x y z = 0) : F (x+y) x z = 0 := by
  change (x:ℚ)^4+2*(x:ℚ)^3*y+3*(x:ℚ)^2*y^2+2*(x:ℚ)*y^3+18*(x:ℚ)*y*z^2+
    9*(y:ℚ)^2*z^2-9*(z:ℚ)^4 = 0 at hf
  apply Int.cast_injective (α := ℚ)
  unfold F
  push_cast
  linear_combination hf

private def val (p : ℕ) (k : ℤ) := k.natAbs.factorization p

private theorem times (p : ℕ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    val p (x*y) = val p x + val p y := by
  unfold val
  rw [Int.natAbs_mul,Nat.factorization_mul (by omega) (by omega)]
  rfl

private theorem vp (p : ℕ) (x : ℤ) (n : ℕ) : val p (x^n) = n * val p x := by
  simp [val,Int.natAbs_pow,Nat.factorization_pow]

private theorem v0 {p : ℕ} {x : ℤ} (hx : ¬ (p:ℤ) ∣ x) : val p x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (mt Int.ofNat_dvd_left.mpr hx)

private theorem vseven : val 7 7 = 1 := by
  change (7:ℕ).factorization 7 = 1
  rw [Nat.Prime.factorization (by decide : Nat.Prime 7),Finsupp.single_eq_same]

private theorem vnine : val 3 9 = 2 := by
  change ((3:ℕ)^2).factorization 3 = 2
  rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3),Finsupp.single_eq_same]

private theorem pp {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp

private theorem pn {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a.Prime) (h : p ≠ a) :
    ¬ (p:ℤ) ∣ (a:ℤ) := by
  intro hd
  have h' : p ∣ a := by exact_mod_cast hd
  exact h ((ha.dvd_iff_eq hp.ne_one).mp h').symm

private theorem avoid {p a b : ℤ} (hp : Prime p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a*b := fun h => (hp.dvd_or_dvd h).elim ha hb

private theorem nz {p a : ℤ} (ha : ¬ p ∣ a) : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)

private theorem good (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ¬ (p:ℤ) ∣ 2 ∧ ¬ (p:ℤ) ∣ 4 ∧ ¬ (p:ℤ) ∣ 9 := by
  have hu : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast pn hp (by decide : Nat.Prime 2) h2
  have hv : ¬ (p:ℤ) ∣ 3 := by exact_mod_cast pn hp (by decide : Nat.Prime 3) h3
  exact ⟨hu,by rw [show (4:ℤ)=2*2 by decide]; exact avoid (pp hp) hu hu,
    by rw [show (9:ℤ)=3*3 by decide]; exact avoid (pp hp) hv hv⟩

private theorem not_zero {u v z : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hf : F u v z = 0) :
    z ≠ 0 := by
  intro hz
  rw [hz] at hf
  have h : 2*u^2-3*u*v+2*v^2 ≠ 0 := by
    nlinarith only [sq_pos_of_ne_zero hu,sq_nonneg v,sq_nonneg (u-v)]
  apply mul_ne_zero (mul_ne_zero hu hv) h
  simpa only [F,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero] using hf

private theorem primitive {x y z : ℤ} (hp : PrimitiveRep x y z) (hf : F (x+y) x z = 0) :
    ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ x+y ∧ (p:ℤ) ∣ x) := by
  intro p h hh
  have hd : (p:ℤ) ∣ y := by simpa only [add_sub_cancel_left] using dvd_sub hh.1 hh.2
  have hz : ¬ (p:ℤ) ∣ z := by
    intro hz
    have he := hp p h
    simp only [(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hh.2,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hd,
      (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz,ne_eq,not_true_eq_false,or_self] at he
  apply hz
  generalize hu : x+y = u at hf
  have h1 := hh.1
  rw [hu] at h1
  obtain ⟨m,hm⟩ := h1
  obtain ⟨n,hn⟩ := hh.2
  rw [hm,hn] at hf
  unfold F at hf
  apply (pp h).dvd_of_dvd_pow (n := 4)
  by_cases hs : p = 3
  · subst p
    refine ⟨3*(m*n*(2*m^2-3*m*n+2*n^2)+z^2*(m^2-n^2)),?_⟩
    push_cast at hf ⊢
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination -hf
  · have h3 : ¬ (p:ℤ) ∣ 3 := by exact_mod_cast pn h (by decide : Nat.Prime 3) hs
    have h9 : ¬ (p:ℤ) ∣ 9 := by
      rw [show (9:ℤ) = 3*3 by decide]
      exact avoid (pp h) h3 h3
    apply ((pp h).coprime_iff_not_dvd.mpr h9).dvd_of_dvd_mul_left
    refine ⟨(p:ℤ)^3*m*n*(2*m^2-3*m*n+2*n^2)+9*p*z^2*(m^2-n^2),?_⟩
    linear_combination -hf

private theorem separate {u v z : ℤ}
    (hc : ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ u ∧ (p:ℤ) ∣ v))
    (hf : F u v z = 0) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ¬ ((p:ℤ) ∣ A u v z ∧ (p:ℤ) ∣ B u v z) := by
  intro h
  have he := product u v z
  rw [hf,mul_zero,sub_eq_zero] at he
  have h9 := (good p hp h2 h3).2.2
  have hsum : (p:ℤ) ∣ 9*u^2+4*u*v+9*v^2 := by
    rw [show 9*u^2+4*u*v+9*v^2 = A u v z + B u v z by unfold A B; ring]
    exact dvd_add h.1 h.2
  have hne : ¬ (p:ℤ) ∣ u*v := by
    intro hd
    apply hc p hp
    have h' : (p:ℤ) ∣ 9*(u^2+v^2) := by
      rw [show 9*(u^2+v^2) = 9*u^2+4*u*v+9*v^2-4*(u*v) by ring]
      exact dvd_sub hsum (hd.mul_left 4)
    have hs := ((pp hp).coprime_iff_not_dvd.mpr h9).dvd_of_dvd_mul_left h'
    rcases (pp hp).dvd_or_dvd hd with h|h
    · refine ⟨h,(pp hp).dvd_of_dvd_pow (n := 2) ?_⟩
      have hu : (p:ℤ) ∣ u^2 := by rw [sq]; exact h.mul_right _
      simpa only [add_sub_cancel_left] using dvd_sub hs hu
    · refine ⟨(pp hp).dvd_of_dvd_pow (n := 2) ?_,h⟩
      have hv : (p:ℤ) ∣ v^2 := by rw [sq]; exact h.mul_right _
      simpa only [add_sub_cancel_right] using dvd_sub hs hv
  have h7 : p = 7 := by
    by_contra h7
    have hu : ¬ (p:ℤ) ∣ 7 := by exact_mod_cast pn hp (by decide : Nat.Prime 7) h7
    have hv := (good p hp h2 h3).2.1
    have h112 : ¬ (p:ℤ) ∣ 112 := by
      rw [show (112:ℤ) = 4*4*7 by decide]
      exact avoid (pp hp) (avoid (pp hp) hv hv) hu
    apply avoid (pp hp) h112 (avoid (pp hp) hne hne)
    rw [show 112*(u*v*(u*v)) = A u v z * B u v z by rw [he]; ring]
    exact h.1.mul_right _
  subst p
  have hj : (7:ℤ) ∣ u+v ∧ (7:ℤ) ∣ z := by
    have htest : ∀ x y w : ZMod 7, 2*x*y+9*y^2+9*w^2 = 0 →
        9*x^2+2*x*y-9*w^2 = 0 → x+y = 0 ∧ w = 0 := by decide +kernel
    have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h.1
    have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h.2
    unfold A at ha
    unfold B at hb
    push_cast at ha hb
    obtain ⟨h1,h2⟩ := htest u v z ha hb
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by rw [Int.cast_add]; exact h1),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h2⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hj
  apply hne
  apply (pp hp).dvd_of_dvd_pow (n := 2)
  refine ⟨2*u*v*i^2+9*j^2*(u^2-v^2-z^2),?_⟩
  apply mul_left_cancel₀ (by decide : (7:ℤ) ≠ 0)
  unfold F at hf
  linear_combination -hf + 2*u*v*(u+v+7*i)*hi + 9*(u^2-v^2-z^2)*(z+7*j)*hj

private structure Pair (x y z a b : ℤ) : Prop where
  x0 : x ≠ 0
  y0 : y ≠ 0
  z0 : z ≠ 0
  pos : 0 < a
  pos' : 0 < b
  prod : a*b = 112*x^2*y^2
  left : a = 9*y^2+2*y*x+9*z^2 ∨ a = 9*y^2+2*y*x-9*z^2
  right : b = 9*x^2+2*x*y+9*z^2 ∨ b = 9*x^2+2*x*y-9*z^2
  cop : ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)
  sep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b)

variable {x y z a b : ℤ}

private theorem Pair.swap (h : Pair x y z a b) : Pair y x z b a :=
  ⟨h.y0,h.x0,h.z0,h.pos',h.pos,by rw [mul_comm,h.prod]; ring,h.right,h.left,
   fun p hp e => h.cop p hp e.symm,fun p hp h2 h3 e => h.sep p hp h2 h3 e.symm⟩

private theorem pair (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)) (hf : F x y z = 0) :
    Pair x y z (A x y z) (B x y z) := by
  have he := product x y z
  rw [hf,mul_zero,sub_eq_zero] at he
  have hk : 0 < A x y z * B x y z := by rw [he]; positivity
  have ht : 0 < A x y z + B x y z := by
    unfold A B
    nlinarith only [sq_pos_of_ne_zero hx,sq_nonneg y,sq_nonneg (x+y)]
  have hl : 0 < A x y z ∧ 0 < B x y z :=
    (mul_pos_iff.mp hk).resolve_right (by intro hz; omega)
  refine ⟨hx,hy,not_zero hx hy hf,hl.1,hl.2,he,Or.inl ?_,Or.inr rfl,hc,separate hc hf⟩
  unfold A
  ring

private def measure (a x : ℤ) := 4*a*x^2

private theorem Pair.sm (h : Pair x y z a b) : 0 < measure a x := by
  have ha := h.pos
  have hx := h.x0
  unfold measure
  positivity

private theorem Pair.vm (h : Pair x y z a b) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (ha : ¬ (p:ℤ) ∣ a) :
    val p (measure a x) % 4 = 0 := by
  obtain ⟨hn,h4,h9⟩ := good p hp h2 h3
  unfold measure
  rw [times p (mul_ne_zero (by decide) h.pos.ne') (pow_ne_zero 2 h.x0),
    times p (by decide : (4:ℤ) ≠ 0) h.pos.ne',vp,v0 h4,v0 ha]
  by_cases hx : (p:ℤ) ∣ x
  · have hy : ¬ (p:ℤ) ∣ y := fun he => h.cop p hp ⟨hx,he⟩
    let t := 112*x*y^2 - (9*x+2*y)*a
    have ht : ¬ (p:ℤ) ∣ t := by
      intro hd
      apply avoid (pp hp) (avoid (pp hp) hn hy) ha
      rw [show 2*y*a = x*(112*y^2-9*a)-t by unfold t; ring]
      exact dvd_sub (hx.mul_right _) hd
    have he : (x*t)^2 = (9*a*z^2)^2 := by
      rcases h.right with hb|hb
      · have hl : x*t = 9*a*z^2 := by
          unfold t
          linear_combination -h.prod + a*hb
        rw [hl]
      · have hl : x*t = -(9*a*z^2) := by
          unfold t
          linear_combination -h.prod + a*hb
        rw [hl,neg_sq]
    have hr := congrArg (val p) he
    rw [vp,vp,times p h.x0 (nz ht),
      times p (mul_ne_zero (by decide) h.pos.ne') (pow_ne_zero 2 h.z0),
      times p (by decide : (9:ℤ) ≠ 0) h.pos.ne',vp,v0 ht,v0 h9,v0 ha] at hr
    omega
  · rw [v0 hx]

private theorem Pair.residue (h : Pair x y z a b) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    val p (measure a x) % 4 = 0 ∨ val p (measure a x) % 4 = val p 7 := by
  by_cases ha : (p:ℤ) ∣ a
  · right
    have hb := h.swap.vm p hp h2 h3 (fun hb => h.sep p hp h2 h3 ⟨ha,hb⟩)
    have hg : measure a x * measure b y = 7*(4*x*y)^4 := by
      unfold measure
      linear_combination 16*x^2*y^2*h.prod
    have he := congrArg (val p) hg
    rw [times p h.sm.ne' h.swap.sm.ne',
      times p (by decide : (7:ℤ) ≠ 0) (pow_ne_zero 4
        (mul_ne_zero (mul_ne_zero (by decide) h.x0) h.y0)),vp] at he
    by_cases hp7 : p = 7
    · subst p
      rw [vseven] at he ⊢
      omega
    · have h7 : ¬ (p:ℤ) ∣ 7 := by exact_mod_cast pn hp (by decide : Nat.Prime 7) hp7
      rw [v0 h7] at he ⊢
      omega
  · exact Or.inl (h.vm p hp h2 h3 ha)

private def Fine (a x : ℤ) : Prop :=
  val 3 x % 2 = 0 ∧ ∃ l : ℤ, a = 9*l ∧ (l : ZMod 3) = 1

private theorem local3 {u w L R : ℤ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hL : ¬ 3 ∣ L) (hR : ¬ 3 ∣ R) (he : u*L = 9*w^2*R) :
    val 3 u % 2 = 0 := by
  have ht := congrArg (val 3) he
  rw [times 3 hu (nz hL),times 3 (mul_ne_zero (by decide) (pow_ne_zero 2 hw)) (nz hR),
    times 3 (by decide : (9:ℤ) ≠ 0) (pow_ne_zero 2 hw),vp,
    v0 (p := 3) hL,v0 (p := 3) hR,vnine] at ht
  omega

private theorem not3 {m : ℤ} (hm : (m:ZMod 3) ≠ 0) : ¬ (3:ℤ) ∣ m :=
  fun h => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mpr h)

private theorem nine {u L R : ℤ} (he : u*L = 9*R) (hL : ¬ (3:ℤ) ∣ L) : 9 ∣ u := by
  have hp : Prime (3:ℤ) := Int.prime_three
  have hc : IsCoprime ((3:ℤ)^2) L := (hp.coprime_iff_not_dvd.mpr hL).pow_left
  exact hc.dvd_of_dvd_mul_right ⟨R,he⟩

set_option maxRecDepth 4096 in
private theorem select (h : Pair x y z a b) (ha : a = A x y z) (hb : b = B x y z)
    (hf : F x y z = 0) : Fine a x ∨ Fine b y := by
  have hk : (x:ZMod 3) ≠ 0 ∨ (y:ZMod 3) ≠ 0 := by
    by_contra! e
    exact h.cop 3 (by decide) ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp e.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp e.2⟩
  have hcase : ∀ u v w : ZMod 3, u ≠ 0 ∨ v ≠ 0 →
      u*v*(2*u^2-3*u*v+2*v^2)+9*w^2*(u^2-v^2-w^2) = 0 →
      (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by decide +kernel
  have hu' : ∀ u v w : ZMod 3, u=0 → v≠0 →
      v*(2*u^2-3*u*v+2*v^2) ≠ 0 ∧ v^2+w^2-u^2 ≠ 0 := by decide +kernel
  have hv' : ∀ u v w : ZMod 3, v=0 → u≠0 →
      u*(2*u^2-3*u*v+2*v^2) ≠ 0 ∧ (w=0 → v^2+w^2-u^2 ≠ 0) := by decide +kernel
  unfold F at hf
  have hf' := congrArg (fun n : ℤ => (n:ZMod 3)) hf
  push_cast at hf'
  rcases hcase x y z hk hf' with ⟨hx,hy⟩|⟨hx,hy⟩
  · obtain ⟨hl,hr⟩ := hu' x y z hx hy
    have hL : ¬ (3:ℤ) ∣ y*(2*x^2-3*x*y+2*y^2) := not3 (by push_cast; exact hl)
    have hR : ¬ (3:ℤ) ∣ y^2+z^2-x^2 := not3 (by push_cast; exact hr)
    have he : x*(y*(2*x^2-3*x*y+2*y^2)) = 9*z^2*(y^2+z^2-x^2) := by
      linear_combination hf
    obtain ⟨j,hj⟩ := nine (R := z^2*(y^2+z^2-x^2))
      (show x*_ = _ from he.trans (mul_assoc _ _ _)) hL
    refine Or.inl ⟨local3 h.x0 h.z0 hL hR he,2*j*y+y^2+z^2,?_,?_⟩
    · rw [ha,A,hj]; ring
    have hd : j*y*(2*x^2-3*x*y+2*y^2)+z^2*(x^2-y^2-z^2) = 0 := by
      apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
      linear_combination hf - y*(2*x^2-3*x*y+2*y^2)*hj
    rw [hj] at hd
    have ht := congrArg (fun n : ℤ => (n:ZMod 3)) hd
    push_cast at ht ⊢
    have hc : ∀ j y z : ZMod 3, y ≠ 0 →
        j*y*(2*(9*j)^2-3*(9*j)*y+2*y^2)+z^2*((9*j)^2-y^2-z^2) = 0 →
        2*j*y+y^2+z^2 = 1 := by decide +kernel
    exact hc j y z hy ht
  · obtain ⟨hl,hr⟩ := hv' x y z hy hx
    have hL : ¬ (3:ℤ) ∣ x*(2*x^2-3*x*y+2*y^2) := not3 (by push_cast; exact hl)
    have he : y*(x*(2*x^2-3*x*y+2*y^2)) = 9*z^2*(y^2+z^2-x^2) := by
      linear_combination hf
    obtain ⟨j,hj⟩ := nine (R := z^2*(y^2+z^2-x^2))
      (show y*_ = _ from he.trans (mul_assoc _ _ _)) hL
    have hd : x*j*(2*x^2-3*x*y+2*y^2)+z^2*(x^2-y^2-z^2) = 0 := by
      apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
      linear_combination hf - x*(2*x^2-3*x*y+2*y^2)*hj
    rw [hj] at hd
    have ht := congrArg (fun n : ℤ => (n:ZMod 3)) hd
    push_cast at ht
    have hc : ∀ j x z : ZMod 3, x ≠ 0 →
        x*j*(2*x^2-3*x*(9*j)+2*(9*j)^2)+z^2*(x^2-(9*j)^2-z^2) = 0 →
        (z = 0 → x^2+2*x*j-z^2 = 1) ∧ (z ≠ 0 → 2*x*j+(9*j)^2+z^2 = 1) :=
      by decide +kernel
    by_cases hz : (z:ZMod 3) = 0
    · have hR : ¬ (3:ℤ) ∣ y^2+z^2-x^2 := not3 (by push_cast; exact hr hz)
      refine Or.inr ⟨local3 h.y0 h.z0 hL hR he,x^2+2*x*j-z^2,?_,?_⟩
      · rw [hb,B,hj]; ring
      · push_cast; exact (hc j x z hx ht).1 hz
    · refine Or.inl ⟨?_,2*x*j+(9*j)^2+z^2,?_,?_⟩
      · rw [v0 (p := 3) (not3 hx)]
      · rw [ha,A,hj]; ring
      · push_cast; exact (hc j x z hx ht).2 hz

private theorem Fine.three (hg : Fine a x) (hx : x ≠ 0) :
    val 3 (measure a x) % 4 = 2 := by
  obtain ⟨he,l,h,h1⟩ := hg
  have hl : ¬ (3:ℤ) ∣ l := not3 (by rw [h1]; decide)
  rw [measure,h,times 3 (mul_ne_zero (by decide) (mul_ne_zero (by decide) (nz hl)))
    (pow_ne_zero 2 hx),times 3 (by decide : (4:ℤ) ≠ 0) (mul_ne_zero (by decide) (nz hl)),
    times 3 (by decide : (9:ℤ) ≠ 0) (nz hl),vp,v0 (p := 3) hl,
    vnine,v0 (p := 3) (by decide : ¬ (3:ℤ) ∣ 4)]
  omega

private theorem peel (n : ℕ) (hn : n ≠ 0) (h3 : n.factorization 3 % 4 = 2)
    (h7 : n.factorization 7 % 4 = 0 ∨ n.factorization 7 % 4 = 1)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 → n.factorization p % 4 = 0) :
    ∃ i j t : ℕ, i ≤ 3 ∧ j ≤ 1 ∧ n = 2^i*9*7^j*t^4 := by
  let i := n.factorization 2 % 4
  let j := n.factorization 7 % 4
  let t := Nat.floorRoot 4 n
  have ht : t ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hn⟩
  refine ⟨i,j,t,by unfold i; omega,by unfold j; omega,?_⟩
  apply Nat.eq_of_factorization_eq hn (by positivity)
  intro p
  have h9 : (9:ℕ).factorization =
      Finsupp.single 3 2 := Nat.Prime.factorization_pow (k := 2) (by decide : Nat.Prime 3)
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ ht),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 2),h9,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 7),Nat.factorization_pow]
  unfold t
  rw [Nat.factorization_floorRoot]
  simp only [Finsupp.add_apply,Finsupp.single_apply,Finsupp.smul_apply,
    smul_eq_mul,Finsupp.floorDiv_def,Finsupp.mapRange_apply,Nat.floorDiv_eq_div]
  unfold i j
  by_cases h2 : p = 2
  · subst p; norm_num; omega
  by_cases he : p = 3
  · subst p
    simp only [ite_true,ite_eq_right (by decide : (2:ℕ) ≠ 3),ite_eq_right (by decide : (7:ℕ) ≠ 3)]
    omega
  by_cases hs : p = 7
  · subst p; norm_num; omega
  have hh : n.factorization p % 4 = 0 := by
    by_cases hp : p.Prime
    · exact h p hp h2 he hs
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  simp only [Ne.symm h2,Ne.symm he,Ne.symm hs,ite_false,zero_add]
  omega

private theorem unit_three (l d X T : ℤ) (hl : (l:ZMod 3)=1) (hx : X ≠ 0)
    (he : l*X^2 = d*T^2) : (d:ZMod 3) ≠ 2 := by
  intro hd
  let r := (T:ℚ)/X
  have hh : (l:ℚ)=d*r^2 := by
    have hx' : (X:ℚ)≠0 := by exact_mod_cast hx
    unfold r
    rw [div_pow,← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hx')).mpr
    exact_mod_cast he
  have hf : l*(r.den:ℤ)^2 = d*r.num^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num,hh]
    ring
  have hz := congrArg (fun n : ℤ => (n:ZMod 3)) hf
  push_cast at hz
  rw [hl,hd] at hz
  have ht : ∀ x y : ZMod 3, 1*x^2=2*y^2 → x=0 ∧ y=0 := by decide +kernel
  obtain ⟨h1,h2⟩ := ht _ _ hz
  have hp : Prime (3:ℤ) := Int.prime_three
  have hm : ¬ (3:ℤ) ∣ (r.den:ℤ) := hp.coprime_iff_not_dvd.mp
    (r.isCoprime_num_den.of_isCoprime_of_dvd_left
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2))
  exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact h1))

private theorem Pair.classes (h : Pair x y z a b) (ha : Fine a x) :
    ∃ k : ℤ, k ≠ 0 ∧ (measure a x = 9*k^4 ∨ measure a x = 36*k^4 ∨
      measure a x = 63*k^4 ∨ measure a x = 252*k^4) := by
  have h7 := h.residue 7 (by decide) (by decide) (by decide)
  rw [vseven] at h7
  have hh (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (hn : p≠7) :
      val p (measure a x) % 4 = 0 := by
    have hv := h.residue p hp h2 h3
    have hu : ¬ (p:ℤ) ∣ 7 := by exact_mod_cast pn hp (by decide : Nat.Prime 7) hn
    rwa [v0 hu,or_self] at hv
  obtain ⟨i,j,t,hi,hj,ht⟩ := peel (measure a x).natAbs
    (Int.natAbs_ne_zero.mpr h.sm.ne') (ha.three h.x0) h7 hh
  have he : measure a x = 2^i*9*7^j*(t:ℤ)^4 := by
    rw [← Int.natAbs_of_nonneg h.sm.le,ht]
    push_cast
    rfl
  have hn : (t:ℤ) ≠ 0 := by
    intro h0
    apply h.sm.ne'
    rw [he,h0]
    norm_num
  obtain ⟨_,l,hl,hr⟩ := ha
  have hd : ((2^i*7^j:ℤ):ZMod 3) ≠ 2 := by
    apply unit_three l _ (2*x) ((t:ℤ)^2) hr (mul_ne_zero (by decide) h.x0)
    unfold measure at he
    rw [hl] at he
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination he
  push_cast at hd
  have hc : ∀ i : Fin 4, ∀ j : Fin 2, (2:ZMod 3)^i.val*7^j.val ≠ 2 →
      i.val = 0 ∨ i.val = 2 := by decide +kernel
  refine ⟨t,hn,?_⟩
  have hi' : i=0 ∨ i=2 := hc ⟨i,by omega⟩ ⟨j,by omega⟩ hd
  rcases hi' with rfl|rfl <;> interval_cases j <;> norm_num at he <;> simp only [he,true_or,
    or_true]

private theorem Pair.scale (h : Pair x y z a b) (ha : Fine a x) :
    ∃ α t : ℚ, (α=3 ∨ α=6) ∧ t≠0 ∧
      (α^2*t^4*(x:ℚ)^2 = a ∨ α^2*t^4*(y:ℚ)^2 = b) := by
  obtain ⟨k,hk,hc⟩ := h.classes ha
  have hx : (x:ℚ) ≠ 0 := by exact_mod_cast h.x0
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  have hs (u : ℚ) (he : u*a=112*(x:ℚ)^2) : u*(y:ℚ)^2=b := by
    have hm : (a:ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
    have hb : (a:ℚ)*b=112*(x:ℚ)^2*y^2 := by exact_mod_cast h.prod
    apply mul_left_cancel₀ hm
    linear_combination (y:ℚ)^2*he - hb
  unfold measure at hc
  rcases hc with h1|h2|h3|h4
  · refine ⟨6,k/(2*(x:ℚ)),Or.inr rfl,by positivity,Or.inl ?_⟩
    have he : 4*(a:ℚ)*x^2=9*(k:ℚ)^4 := by exact_mod_cast h1
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination -4*(x:ℚ)^2*he
  · refine ⟨3,(k:ℚ)/x,Or.inl rfl,by positivity,Or.inl ?_⟩
    have he : 4*(a:ℚ)*x^2=36*(k:ℚ)^4 := by exact_mod_cast h2
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination -(x:ℚ)^2*he/4
  · refine ⟨6,2*(x:ℚ)/(3*k),Or.inr rfl,by positivity,Or.inr (hs _ ?_)⟩
    have he : 4*(a:ℚ)*x^2=63*(k:ℚ)^4 := by exact_mod_cast h3
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination 144*(x:ℚ)^2*he
  · refine ⟨3,2*(x:ℚ)/(3*k),Or.inl rfl,by positivity,Or.inr (hs _ ?_)⟩
    have he : 4*(a:ℚ)*x^2=252*(k:ℚ)^4 := by exact_mod_cast h4
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination 36*(x:ℚ)^2*he

private theorem Pair.not_nine (h : Pair x y z a b) (hs : a+b=9*x^2+4*x*y+9*y^2) :
    a ≠ 9*x^2 := by
  intro he
  have hb : 9*b=112*y^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.x0)
    linear_combination h.prod - b*he
  have ht : 36*x=31*y := by
    apply mul_left_cancel₀ h.y0
    linear_combination hb - 9*hs + 9*he
  have hz : (1296*z^2)^2=(583*y^2)^2 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rcases h.left with hl|hl
    · right
      linear_combination 144*(he-hl) + (36*x+23*y)*ht
    · left
      linear_combination 144*(hl-he) - (36*x+23*y)*ht
  have hv := congrArg (val 11) hz
  have hh : val 11 583 = 1 := by
    rw [show (583:ℤ)=11*53 by decide,times 11 (by decide) (by decide),
      v0 (p:=11) (by decide : ¬ (11:ℤ) ∣ 53),add_zero]
    change (11:ℕ).factorization 11 = 1
    rw [Nat.Prime.factorization (by decide : Nat.Prime 11),Finsupp.single_eq_same]
  rw [vp,vp,times 11 (by decide : (1296:ℤ) ≠ 0) (pow_ne_zero 2 h.z0),
    times 11 (by decide : (583:ℤ) ≠ 0) (pow_ne_zero 2 h.y0),vp,vp,
    v0 (p:=11) (by decide : ¬ (11:ℤ) ∣ 1296),hh] at hv
  omega

def Exceptional : Prop :=
  ∃ α t Y : ℚ, (α=3 ∨ α=6) ∧ t≠0 ∧ (α=3 → t^4≠1) ∧
    Y^2=(α^2*t^4)^2-21*(α^2*t^4)+112

private theorem Pair.octic (h : Pair x y z a b) (hs : a+b=9*x^2+4*x*y+9*y^2)
    (α t : ℚ) (hα : α=3 ∨ α=6) (ht : t≠0) (he : α^2*t^4*(x:ℚ)^2=a) :
    Exceptional := by
  let R := α^2*t^4
  let S := (b:ℚ)/(y:ℚ)^2
  have hx : (x:ℚ) ≠ 0 := by exact_mod_cast h.x0
  have hy : (y:ℚ) ≠ 0 := by exact_mod_cast h.y0
  have hb : S*(y:ℚ)^2=b := div_mul_cancel₀ _ (pow_ne_zero 2 hy)
  have hp : (a:ℚ)*b=112*(x:ℚ)^2*y^2 := by exact_mod_cast h.prod
  have hs' : (a:ℚ)+b=9*(x:ℚ)^2+4*x*y+9*y^2 := by exact_mod_cast hs
  change R*(x:ℚ)^2=a at he
  have hq : R*S=112 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy))
    linear_combination S*(y:ℚ)^2*he+(a:ℚ)*hb+hp
  have hh : ((R-9)*x-2*y)^2=9*(y:ℚ)^2*(R+S-21) := by
    linear_combination (R-9)*(he+hb+hs') - (y:ℚ)^2*hq
  refine ⟨α,t,α*t^2*((R-9)*x-2*y)/(3*y),hα,ht,?_,?_⟩
  · intro h₁ h₂
    apply h.not_nine hs
    unfold R at he
    rw [h₁,h₂] at he
    norm_num at he
    exact_mod_cast he.symm
  · rw [div_pow,mul_pow,mul_pow,show α^2*(t^2)^2=R by unfold R; ring,hh]
    apply (div_eq_iff (by positivity)).mpr
    change _ = (R^2-21*R+112)*(3*(y:ℚ))^2
    linear_combination 9*(y:ℚ)^2*hq

private theorem Pair.solve (h : Pair x y z a b) (hs : a+b=9*x^2+4*x*y+9*y^2)
    (ha : Fine a x) : Exceptional := by
  obtain ⟨α,t,hα,ht,he|he⟩ := h.scale ha
  · exact h.octic hs α t hα ht he
  · exact h.swap.octic (by linear_combination hs) α t hα ht he

theorem descent {x y z : ℤ} (hp : PrimitiveRep x y z)
    (hf : Quartic 5 x y z=0) (hx : x≠0) (hy : x+y≠0) : Exceptional := by
  have he := family x y z hf
  have h := pair hy hx (primitive hp he) he
  have hs : A (x+y) x z + B (x+y) x z = 9*(x+y)^2+4*(x+y)*x+9*x^2 := by
    unfold A B
    ring
  rcases select h rfl rfl he with h1|h2
  · exact h.solve hs h1
  · exact h.swap.solve (by linear_combination hs) h2

end FctCubeSeven.C6

/-!
Dyadic separation on the sixth quartic of Poonen, Schaefer and Stoll.
On the first elliptic cover all repeated halves are controlled by
comparing the valuations at the two places above two.
-/
namespace FctCubeSeven.C6.Dyadic

open Padic

theorem intLiteral (n : ℕ) [Nat.AtLeastTwo n] :
    ((ofNat(n) : ℤ_[2]) : ℚ_[2]) = ofNat(n) := rfl

theorem vtwo : (2 : ℚ_[2]).valuation = 1 := by
  simp

theorem vneg (x : ℚ_[2]) : (-x).valuation = x.valuation := by
  have h := congrArg (fun r : ℚ_[2] => r.valuation) (neg_sq x)
  rw [valuation_pow,valuation_pow] at h
  norm_num at h
  omega

theorem add_lt {x y : ℚ_[2]} (hx : x ≠ 0) (_hy : y ≠ 0)
    (h : x.valuation < y.valuation) : x+y ≠ 0 ∧ (x+y).valuation = x.valuation := by
  have hm : x+y ≠ 0 := by
    intro hz
    rw [eq_neg_of_add_eq_zero_left hz,vneg] at h
    exact lt_irrefl _ h
  have hs := le_valuation_add hm
  have hr : x+y+ -y ≠ 0 := by simpa using hx
  have ht := le_valuation_add hr
  rw [vneg,add_neg_cancel_right] at ht
  exact ⟨hm,by omega⟩

theorem add_ne {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.valuation ≠ y.valuation) :
    x+y ≠ 0 ∧ (x+y).valuation = min x.valuation y.valuation := by
  rcases lt_or_gt_of_ne h with he|he
  · rw [min_eq_left he.le]
    exact add_lt hx hy he
  · rw [min_eq_right he.le,add_comm x y]
    exact add_lt hy hx he

theorem odd (u : ℤ_[2]) :
    1+2*(u:ℚ_[2]) ≠ 0 ∧ (1+2*(u:ℚ_[2])).valuation = 0 := by
  by_cases hu : u=0
  · simp [hu]
  have h := PadicInt.coe_ne_zero.mpr hu
  have hm := add_lt (by norm_num : (1:ℚ_[2]) ≠ 0)
    (mul_ne_zero (by norm_num : (2:ℚ_[2]) ≠ 0) h) (by
      rw [valuation_one,valuation_mul (by norm_num) h,vtwo]
      have hh := PadicInt.valuation_coe_nonneg (x:=u)
      omega)
  rwa [valuation_one] at hm

theorem leading (n : ℕ) (u : ℤ_[2]) :
    (2:ℚ_[2])^n*(1+2*(u:ℚ_[2])) ≠ 0 ∧
      ((2:ℚ_[2])^n*(1+2*(u:ℚ_[2]))).valuation = n := by
  have hn : (2:ℚ_[2])^n ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨hu,hv⟩ := odd u
  exact ⟨mul_ne_zero hn hu,by rw [valuation_mul hn hu,valuation_pow,vtwo,hv,mul_one,add_zero]⟩

theorem vthree : (3 : ℚ_[2]).valuation=0 := by
  convert (odd 1).2 using 2
  push_cast
  ring

theorem vfour : (4 : ℚ_[2]).valuation=2 := by
  rw [show (4:ℚ_[2])=2^2 by norm_num,valuation_pow,vtwo]
  norm_num

theorem v36 : (36 : ℚ_[2]).valuation=2 := by
  rw [show (36:ℚ_[2])=4*3^2 by norm_num,valuation_mul (by norm_num) (by norm_num),
    vfour,valuation_pow,vthree,mul_zero,add_zero]

theorem square_one {x : ℚ_[2]} (hx : x≠0) (hv : x.valuation=0) :
    ∃ c : ℤ_[2], x^2=1+8*(c:ℚ_[2]) := by
  have hh : ‖x‖=1 := by rw [norm_eq_zpow_neg_valuation hx,hv,neg_zero,zpow_zero]
  let u := PadicInt.mkUnits hh
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow (p:=2) 3
  have hu : f (u:ℤ_[2]) * f (↑(u⁻¹) : ℤ_[2]) = 1 := by
    rw [←map_mul,Units.mul_inv,map_one]
  have ht : f (u:ℤ_[2])^2=1 :=
    (show ∀ a b : ZMod 8, a*b=1 → a^2=1 by decide +kernel) _ _ hu
  have hm : (u:ℤ_[2])^2-1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,map_pow,map_one,ht,sub_self]
  unfold f at hm
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hm
  obtain ⟨c,hc⟩ := hm
  have hq := congrArg (fun r : ℤ_[2] => (r:ℚ_[2])) hc
  push_cast at hq
  change x^2-1=2^3*(c:ℚ_[2]) at hq
  exact ⟨c,by linear_combination hq⟩

theorem even_branch {x X s : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (hs : s ≠ 0) (h : s.valuation=0)
    (hd : 4*x*(x^2-36*s)*X=(x^2+36*s)^2) (hu : x.valuation ≠ 1) :
    X.valuation = 2 * min (2*x.valuation) 2 -
      (2+x.valuation+min (2*x.valuation) 2) := by
  have hv : (x^2).valuation=2*x.valuation := by rw [valuation_pow]; norm_num
  have hn : (36*s).valuation=2 := by rw [valuation_mul (by norm_num) hs,v36,h,add_zero]
  have hm := mul_ne_zero (by norm_num : (36:ℚ_[2]) ≠ 0) hs
  have hc : (x^2).valuation ≠ (36*s).valuation := by omega
  have hq := add_ne (pow_ne_zero 2 hx) hm hc
  have hr := add_ne (pow_ne_zero 2 hx) (neg_ne_zero.mpr hm) (by rw [vneg]; exact hc)
  rw [← sub_eq_add_neg,vneg] at hr
  have he := congrArg (fun r : ℚ_[2] => r.valuation) hd
  have hf := mul_ne_zero (by norm_num : (4:ℚ_[2]) ≠ 0) hx
  rw [valuation_mul (mul_ne_zero hf hr.1) hX,valuation_mul hf hr.1,hr.2,
    valuation_mul (by norm_num) hx,vfour,valuation_pow (x^2+36*s),hq.2,hv,hn] at he
  norm_num at he
  omega

theorem odd_branch {x X s : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (hd : 4*x*(x^2-36*s)*X=(x^2+36*s)^2)
    (hu : x.valuation = 1) (w : ℤ_[2]) (hs : s=11+32*(w:ℚ_[2])) :
    X.valuation=2 := by
  have ht : (x/2).valuation=0 := by
    rw [div_eq_mul_inv,valuation_mul hx (by norm_num),valuation_inv,vtwo,hu]
    norm_num
  obtain ⟨c,hc⟩ := square_one (div_ne_zero hx (by norm_num)) ht
  have ha : x^2-36*s = 2^3*(1+2*((-25+2*c-72*w:ℤ_[2]):ℚ_[2])) := by
    push_cast [intLiteral]
    rw [hs]
    linear_combination 4*hc
  have hb : x^2+36*s = 2^4*(1+2*((12+c+36*w:ℤ_[2]):ℚ_[2])) := by
    push_cast [intLiteral]
    rw [hs]
    linear_combination 4*hc
  have hh := leading 3 (-25+2*c-72*w)
  have hk := leading 4 (12+c+36*w)
  rw [←ha] at hh
  rw [←hb] at hk
  have he := congrArg (fun r : ℚ_[2] => r.valuation) hd
  have hf := mul_ne_zero (by norm_num : (4:ℚ_[2]) ≠ 0) hx
  rw [valuation_mul (mul_ne_zero hf hh.1) hX,valuation_mul hf hh.1,hh.2,
    valuation_mul (by norm_num) hx,vfour,hu,valuation_pow,hk.2] at he
  norm_num at he
  omega

theorem step {x X s : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (hd : 4*x*(x^2-36*s)*X=(x^2+36*s)^2)
    (hs : s ≠ 0) (h : s.valuation=0) (hu : x.valuation ≠ 1) :
    X.valuation ≤ -2 ∧
      (x.valuation ≤ 0 → X.valuation=x.valuation-2) := by
  have he := even_branch hx hX hs h hd hu
  omega


private theorem distinct {x X c : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (hc : c ≠ 0) (he : X*(4*x*(x^2-c))=(x^2+c)^2)
    (hn : 2*x.valuation ≠ c.valuation) :
    X.valuation = min (2*x.valuation) c.valuation - (2+x.valuation) := by
  have hv : (x^2).valuation=2*x.valuation := by rw [valuation_pow]; norm_num
  have hm : (x^2).valuation ≠ c.valuation := by omega
  have hp := add_ne (pow_ne_zero 2 hx) hc hm
  have hq := add_ne (pow_ne_zero 2 hx) (neg_ne_zero.mpr hc) (by rw [vneg]; exact hm)
  rw [←sub_eq_add_neg,vneg] at hq
  have ht := congrArg (fun r : ℚ_[2] => r.valuation) he
  have hf := mul_ne_zero (by norm_num : (4:ℚ_[2]) ≠ 0) hx
  rw [valuation_mul hX (mul_ne_zero hf hq.1),valuation_mul hf hq.1,hq.2,
    valuation_mul (by norm_num) hx,vfour,valuation_pow (x^2+c),hp.2,hv] at ht
  norm_num at ht
  omega

theorem deep3 (x X b : ℚ_[2])
    (h6 : ∃ u : ℤ_[2], b=6+16*(u:ℚ_[2]) ∨ b= -5+16*(u:ℚ_[2]))
    (hx : x≠0) (hX : X≠0) (he : X*(4*x*(x^2-9*(10+b)))=(x^2+9*(10+b))^2)
    (hu : x.valuation<0) : X.valuation = x.valuation-2 := by
  by_cases hc : 9*(10+b)=0
  · rw [hc,sub_zero,add_zero] at he
    have ht := congrArg (fun r : ℚ_[2] => r.valuation) he
    have hf := mul_ne_zero (by norm_num : (4:ℚ_[2]) ≠ 0) hx
    rw [valuation_mul hX (mul_ne_zero hf (pow_ne_zero 2 hx)),
      valuation_mul hf (pow_ne_zero 2 hx),valuation_mul (by norm_num) hx,vfour,
      valuation_pow,valuation_pow,valuation_pow] at ht
    norm_num at ht
    omega
  have hm : 0 ≤ (9*(10+b)).valuation := by
    obtain ⟨u,h|h⟩ := h6
    · rw [h]
      simpa only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_neg,intLiteral] using
        (PadicInt.valuation_coe_nonneg (x:=(9*(10+(6+16*u)):ℤ_[2])))
    · rw [h]
      simpa only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_neg,intLiteral] using
        (PadicInt.valuation_coe_nonneg (x:=(9*(10+(-5+16*u)):ℤ_[2])))
  rw [distinct hx hX hc he (by omega)]
  omega

private theorem six_local {x X u : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (c : ℤ_[2]) (hc : u=16*(3+4*(c:ℚ_[2])))
    (he : X*(4*x*(x^2-9*u))=(x^2+9*u)^2)
    (hs : IsSquare (x*(x^2-9*u))) : X.valuation ≤ -2 := by
  have hv := leading 4 (13+18*c)
  have ha : 9*u=2^4*(1+2*((13+18*c:ℤ_[2]):ℚ_[2])) := by
    rw [hc]
    push_cast [intLiteral]
    ring
  rw [←ha] at hv
  by_cases hu : x.valuation=2
  · have ht : (x/4).valuation=0 := by
      rw [div_eq_mul_inv,valuation_mul hx (by norm_num),valuation_inv,vfour,hu]
      norm_num
    obtain ⟨d,hd⟩ := square_one (div_ne_zero hx (by norm_num)) ht
    have hh : x^2-9*u = 2^5*(1+2*((-7+2*d-9*c:ℤ_[2]):ℚ_[2])) := by
      push_cast [intLiteral]
      rw [hc]
      linear_combination 16*hd
    have hm := leading 5 (-7+2*d-9*c)
    rw [←hh] at hm
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
    have hq := congrArg (fun r : ℚ_[2] => r.valuation) hy
    rw [valuation_mul hx hm.1,hu,hm.2,valuation_pow] at hq
    norm_num at hq
    omega
  have heq : (9*u).valuation=4 := by simpa using hv.2
  rw [distinct hx hX hv.1 he (by omega)]
  have hm : x.valuation % 2=0 := by
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
    have hq := add_ne (pow_ne_zero 2 hx) (neg_ne_zero.mpr hv.1) (by
      rw [vneg,valuation_pow,heq]
      norm_num
      omega)
    rw [←sub_eq_add_neg,vneg] at hq
    have hr := congrArg (fun r : ℚ_[2] => r.valuation) hy
    rw [valuation_mul hx hq.1,hq.2,heq,valuation_pow,valuation_pow] at hr
    norm_num at hr
    omega
  omega

private theorem five_local {x X u : ℚ_[2]} (hx : x≠0) (hX : X≠0)
    (c : ℤ_[2]) (hc : u=5+16*(c:ℚ_[2]))
    (he : X*(4*x*(x^2-9*u))=(x^2+9*u)^2) : X.valuation ≤ -2 := by
  have hv := odd (22+72*c)
  have ha : 9*u=1+2*((22+72*c:ℤ_[2]):ℚ_[2]) := by
    rw [hc]
    push_cast [intLiteral]
    ring
  rw [←ha] at hv
  by_cases hu : x.valuation=0
  · obtain ⟨d,hd⟩ := square_one hx hu
    have hh : x^2-9*u = 2^2*(1+2*((-6+d-18*c:ℤ_[2]):ℚ_[2])) := by
      push_cast [intLiteral]
      rw [hc,hd]
      ring
    have hj : x^2+9*u = 2^1*(1+2*((11+2*d+36*c:ℤ_[2]):ℚ_[2])) := by
      push_cast [intLiteral]
      rw [hc,hd]
      ring
    have hm := leading 2 (-6+d-18*c)
    have hn := leading 1 (11+2*d+36*c)
    rw [←hh] at hm
    rw [←hj] at hn
    have ht := congrArg (fun r : ℚ_[2] => r.valuation) he
    have hf := mul_ne_zero (by norm_num : (4:ℚ_[2]) ≠ 0) hx
    rw [valuation_mul hX (mul_ne_zero hf hm.1),valuation_mul hf hm.1,hm.2,
      valuation_mul (by norm_num) hx,vfour,valuation_pow,hn.2,hu] at ht
    norm_num at ht
    omega
  have hv' := hv.2
  rw [distinct hx hX hv.1 he (by omega)]
  omega

theorem step3 (x X b : ℚ_[2]) (hb : b^2-b+2=0)
    (h6 : ∃ u : ℤ_[2], b=6+16*(u:ℚ_[2]) ∨ b= -5+16*(u:ℚ_[2]))
    (hx : x≠0) (hX : X≠0) (he : X*(4*x*(x^2-9*(10+b)))=(x^2+9*(10+b))^2)
    (hs : IsSquare (x*(x^2-9*(10+b)))) : X.valuation ≤ -2 := by
  obtain ⟨u,h|h⟩ := h6
  · refine six_local hx hX (4*u^2+3*u) ?_ he hs
    rw [h] at hb ⊢
    push_cast [intLiteral]
    linear_combination -hb
  · refine five_local hx hX u ?_ he
    rw [h]
    ring

end FctCubeSeven.C6.Dyadic

/-!
The six branch of the sixth quartic, following the curves of
Poonen, Schaefer and Stoll. Repeated halving forces an inequality
between two valuations in the opposite direction to that forced by
rationality. No generators of the elliptic group are required.
-/
namespace FctCubeSeven.C6

open FctCubeSeven.C6.Dyadic Padic

variable {L : Type} [Field L]

private structure SquarePoint (s X : L) : Prop where
  nz : X ≠ 0
  sq : IsSquare X
  eqn : ∃ Y : L, Y^2=X^3-36*s*X

private def Dup (s p X : L) : Prop :=
  4*p*(p^2-36*s)*X=(p^2+36*s)^2

private def Leaves (s β p : L) : Prop :=
  ∃ z : L, z≠0 ∧ (p= -3*β*z^2 ∨ p=3*β*s*z^2)

private theorem dup_pair {p r d s X : L} (h : p*r = -36*s)
    (he : X*4*(p+r)=(p-r)^2) (hs : p+r=d^2) :
    (d*p)^2=p^3-36*s*p ∧ Dup s p X := by
  have h1 : p^2-36*s=p*(p+r) := by linear_combination -h
  have h2 : p^2+36*s=p*(p-r) := by linear_combination h
  constructor
  · linear_combination -p^2*hs + p*h
  · unfold Dup
    rw [h1,h2]
    linear_combination p^2*he

private theorem halves [CharZero L] {s X : L} (hs : s≠0) (point : SquarePoint s X)
    (dual : Kummer.Dual 0 (-36*s)) :
    ∃ p r d : L, p*r= -36*s ∧ X*4*(p+r)=(p-r)^2 ∧ p+r=d^2 := by
  obtain ⟨Y,hY⟩ := point.eqn
  obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp point.sq
  have h0 : q ≠ 0 := fun h => point.nz (by rw [hq,h]; ring)
  rw [hq] at hY
  let a := 2*q^2+2*Y/q
  let b := 2*q^2-2*Y/q
  have hm : a*b=144*s := by
    unfold a b
    field_simp
    linear_combination -4*hY
  have ha : a≠0 := left_ne_zero_of_mul
    (show a*b≠0 by rw [hm]; exact mul_ne_zero (by norm_num) hs)
  have hab : a+b=4*q^2 := by unfold a b; ring
  have hs' : (2*q*a)^2=a*(a^2-2*0*a+(0^2-4*(-36*s))) := by
    linear_combination -a^2*hab+a*hm
  have hd : IsSquare a ∨ IsSquare b := by
    rcases dual a (2*q*a) ha hs' with h|h
    · exact Or.inl h
    obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp h
    right
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨t/a,?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ ha)).mpr
    linear_combination a*hm+ht
  obtain ⟨d,hd⟩ : ∃ d : L, d^4+144*s=4*q^2*d^2 := by
    rcases hd with h|h
    · obtain ⟨d,hd⟩ := (isSquare_iff_exists_sq _).mp h
      rw [hd] at hm hab
      exact ⟨d,by linear_combination d^2*hab-hm⟩
    · obtain ⟨d,hd⟩ := (isSquare_iff_exists_sq _).mp h
      rw [hd] at hm hab
      exact ⟨d,by linear_combination d^2*hab-hm⟩
  refine ⟨d^2/2+q*d,d^2/2-q*d,d,?_,?_,?_⟩
  · linear_combination hd/4
  · rw [hq]
    ring
  · ring

private theorem predecessor [CharZero L] {s β X : L}
    (hs : s≠0) (point : SquarePoint s X)
    (dual : Kummer.Dual 0 (-36*s))
    (cls : ∀ p y : L, p≠0 → y^2=p^3-36*s*p →
      ∃ z : L, p=z^2 ∨ p= -s*z^2 ∨ p= -3*β*z^2 ∨ p=3*β*s*z^2) :
    ∃ p : L, p ≠ 0 ∧ Dup s p X ∧ (SquarePoint s p ∨ Leaves s β p) := by
  obtain ⟨p,r,d,hm,he,hd⟩ := halves hs point dual
  have hn : p*r ≠ 0 := by rw [hm]; exact mul_ne_zero (by norm_num) hs
  have hp := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  obtain ⟨hy,hp'⟩ := dup_pair hm he hd
  obtain ⟨z,h|h|h|h⟩ := cls p (d*p) hp hy
  · exact ⟨p,hp,hp',Or.inl ⟨hp,(isSquare_iff_exists_sq _).mpr ⟨z,h⟩,d*p,hy⟩⟩
  · have hz : z≠0 := fun h0 => hp (by rw [h,h0]; ring)
    have hr' : r=(6/z)^2 := by
      rw [div_pow]
      apply (eq_div_iff (pow_ne_zero _ hz)).mpr
      apply mul_left_cancel₀ hs
      linear_combination -hm+r*h
    have hu : X*4*(r+p)=(r-p)^2 := by linear_combination he
    obtain ⟨hy',ht⟩ := dup_pair (by rw [mul_comm,hm] : r*p= -36*s) hu
      (by rw [add_comm,hd] : r+p=d^2)
    exact ⟨r,hr,ht,Or.inl ⟨hr,(isSquare_iff_exists_sq _).mpr ⟨6/z,hr'⟩,d*r,hy'⟩⟩
  · exact ⟨p,hp,hp',Or.inr ⟨z,fun h0 => hp (by rw [h,h0];ring),Or.inl h⟩⟩
  · exact ⟨p,hp,hp',Or.inr ⟨z,fun h0 => hp (by rw [h,h0];ring),Or.inr h⟩⟩

private theorem Dup.app {p X s : L} (hd : Dup s p X) (f : L →+* ℚ_[2]) :
    4*f p*((f p)^2-36*f s)*f X=((f p)^2+36*f s)^2 := by
  unfold Dup at hd
  simpa only [map_mul,map_add,map_pow,map_sub,map_ofNat] using congrArg f hd

private theorem even_sq {p : L} (hp : IsSquare p) (f : L →+* ℚ_[2]) :
    (f p).valuation % 2=0 := by
  obtain ⟨t,rfl⟩ := (isSquare_iff_exists_sq _).mp hp
  rw [map_pow,valuation_pow]
  norm_num

private theorem parity {s β p : L} (f : L →+* ℚ_[2]) (hs : f s ≠ 0)
    (hv : (f s).valuation=0) (hb : f β ≠ 0) (hp : Leaves s β p) :
    (f p).valuation % 2=(f β).valuation % 2 := by
  obtain ⟨z,hz,h|h⟩ := hp
  · have hz' := (map_ne_zero_iff f f.injective).mpr hz
    rw [h,map_mul,map_mul,map_neg,map_ofNat,map_pow,
      valuation_mul (mul_ne_zero (by norm_num) hb) (pow_ne_zero _ hz'),
      valuation_mul (by norm_num) hb,vneg,vthree,valuation_pow]
    norm_num
  · have hz' := (map_ne_zero_iff f f.injective).mpr hz
    rw [h,map_mul,map_mul,map_mul,map_ofNat,map_pow,
      valuation_mul (mul_ne_zero (mul_ne_zero (by norm_num) hb) hs) (pow_ne_zero _ hz'),
      valuation_mul (mul_ne_zero (by norm_num) hb) hs,valuation_mul (by norm_num) hb,
      hv,vthree,valuation_pow]
    norm_num

private structure TwoPlaces (s β : L) (f g : L →+* ℚ_[2]) : Prop where
  fs : f s ≠ 0
  gs : g s ≠ 0
  fb : f β ≠ 0
  gb : g β ≠ 0
  fs0 : (f s).valuation=0
  gs0 : (g s).valuation=0
  fb1 : (f β).valuation=1
  gb0 : (g β).valuation=0
  lift : ∃ u : ℤ_[2], f s=11+32*(u:ℚ_[2])

private theorem places {s β : L} {f g : L →+* ℚ_[2]}
    (hs : s=2*β-1) (u : ℤ_[2]) (hf : f β=6+16*(u:ℚ_[2])) (hg : f β+g β=1) :
    TwoPlaces s β f g := by
  have hm : f s=11+32*(u:ℚ_[2]) := by rw [hs,map_sub,map_mul,map_ofNat,map_one,hf];ring
  have ha : f s = 1+2*((5+16*u:ℤ_[2]):ℚ_[2]) := by rw [hm];push_cast [intLiteral];ring
  have hb : g s= -f s := by
    rw [hs,map_sub,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,map_one,map_one]
    linear_combination 2*hg
  have hc : f β=2^1*(1+2*((1+4*u:ℤ_[2]):ℚ_[2])) := by rw [hf];push_cast [intLiteral];ring
  have hd : g β=1+2*((-3-8*u:ℤ_[2]):ℚ_[2]) := by
    push_cast [intLiteral]
    linear_combination hg-hf
  have h₁ := odd (5+16*u)
  have h₂ := leading 1 (1+4*u)
  have h₃ := odd (-3-8*u)
  rw [←ha] at h₁
  rw [←hc] at h₂
  rw [←hd] at h₃
  exact ⟨h₁.1,by rw [hb];exact neg_ne_zero.mpr h₁.1,h₂.1,h₃.1,h₁.2,
    by rw [hb,vneg];exact h₁.2,by simpa using h₂.2,h₃.2,u,hm⟩

variable {s β X : L} {f g : L →+* ℚ_[2]}

private def Back (s β : L) : Prop :=
  ∀ X : L, SquarePoint s X →
    ∃ p : L, p ≠ 0 ∧ Dup s p X ∧ (SquarePoint s p ∨ Leaves s β p)

private theorem second {p : L} (pl : TwoPlaces s β f g)
    (h : SquarePoint s p ∨ Leaves s β p) : (g p).valuation ≠ 1 := by
  rcases h with h|h
  · have := even_sq h.sq g
    omega
  · have hm := parity g pl.gs pl.gs0 pl.gb h
    rw [pl.gb0] at hm
    omega

private theorem level (pl : TwoPlaces s β f g) (bk : Back s β) (pt : SquarePoint s X) :
    (g X).valuation ≤ -2 ∧ (f X).valuation ≤ 2 := by
  obtain ⟨p,hp,hd,he⟩ := bk X pt
  have hf := (map_ne_zero_iff f f.injective).mpr hp
  have hg := (map_ne_zero_iff g g.injective).mpr hp
  have hx := (map_ne_zero_iff f f.injective).mpr pt.nz
  have hy := (map_ne_zero_iff g g.injective).mpr pt.nz
  refine ⟨(step hg hy (hd.app g) pl.gs pl.gs0 (second pl he)).1,?_⟩
  by_cases h : (f p).valuation=1
  · obtain ⟨u,hu⟩ := pl.lift
    exact (odd_branch hf hx (hd.app f) h u hu).le
  · have := (step hf hx (hd.app f) pl.fs pl.fs0 h).1
    omega

private theorem descent_bound (pl : TwoPlaces s β f g) (bk : Back s β)
    (pt : SquarePoint s X) : (g X).valuation ≤ (f X).valuation := by
  generalize hn : (-(g X).valuation).toNat=n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    obtain ⟨p,hp,hd,he⟩ := bk X pt
    have hf := (map_ne_zero_iff f f.injective).mpr hp
    have hg := (map_ne_zero_iff g g.injective).mpr hp
    have hx := (map_ne_zero_iff f f.injective).mpr pt.nz
    have hy := (map_ne_zero_iff g g.injective).mpr pt.nz
    obtain ⟨hg1,hg2⟩ := step hg hy (hd.app g) pl.gs pl.gs0 (second pl he)
    by_cases h : (f p).valuation=1
    · obtain ⟨u,hu⟩ := pl.lift
      rw [odd_branch hf hx (hd.app f) h u hu]
      omega
    have ht := even_branch hf hx pl.fs pl.fs0 (hd.app f) h
    rcases he with he|he
    · obtain ⟨hg3,hf3⟩ := level pl bk he
      have hs := hg2 (by omega)
      have hi := ih (-(g p).valuation).toNat (by omega) (X:=p) he rfl
      omega
    · have hp' := parity f pl.fs pl.fs0 pl.fb he
      rw [pl.fb1] at hp'
      have hx' := even_sq pt.sq f
      omega


theorem norm_witness (L : Type) [Field L] [CharZero L] [Algebra Order7 L]
    (α t Y : ℚ) (hα : α=3 ∨ α=6) (ht : t≠0)
    (hY : Y^2=(α^2*t^4)^2-21*(α^2*t^4)+112) :
    ∃ γ : L, γ^2=(α:L)^2*t^4-(10+algebraMap Order7 L QuadraticAlgebra.omega) := by
  obtain ⟨a,b,ha,hb⟩ := norm_square α t Y hα ht hY
  have hu := congrArg (fun q : ℚ => (q:L)) ha
  have hv := congrArg (fun q : ℚ => (q:L)) hb
  push_cast at hu hv
  let s := algebraMap Order7 L s7
  have hs : s^2= -7 := by
    have h : s7^2= -7 := by decide +kernel
    simpa only [map_pow,map_neg,map_ofNat] using congrArg (algebraMap Order7 L) h
  have hm : s=2*algebraMap Order7 L QuadraticAlgebra.omega-1 := by
    unfold s s7
    rw [map_sub,map_mul,map_ofNat,map_one]
  refine ⟨(a:L)+b*s,?_⟩
  linear_combination hu+s*hv+(b:L)^2*hs-hm/2

private theorem nonrational [CharZero L] (pl : TwoPlaces s β f g) (bk : Back s β)
    (t : ℚ) (ht : t≠0) (pt : SquarePoint s (((t:L)/β)^2)) : False := by
  have he := descent_bound pl bk pt
  have h : (t:ℚ_[2])≠0 := by exact_mod_cast ht
  rw [map_pow,map_pow,map_div₀,map_div₀,map_ratCast,map_ratCast,valuation_pow,
    valuation_pow,div_eq_mul_inv,div_eq_mul_inv,
    valuation_mul h (inv_ne_zero pl.gb),valuation_mul h (inv_ne_zero pl.fb),
    valuation_inv,valuation_inv,pl.fb1,pl.gb0] at he
  norm_num at he

private theorem exclude_six (L : Type) [Field L] [CharZero L]
    [Algebra Order7 L] [IsFractionRing Order7 L] (t Y : ℚ) (ht : t≠0)
    (he : Y^2=(6^2*t^4)^2-21*(6^2*t^4)+112) : False := by
  let β := algebraMap Order7 L QuadraticAlgebra.omega
  let s := algebraMap Order7 L s7
  have hb : β≠0 := beta_nonzero L
  have hs : s=2*β-1 := by unfold s β s7; rw [map_sub,map_mul,map_ofNat,map_one]
  obtain ⟨f,g,⟨u,hu⟩,hfg⟩ := embeddings (L:=L)
  have pl := places hs u hu hfg
  have hn : s≠0 := fun h => pl.fs (by rw [h,map_zero])
  have bk : Back s β := fun _ pt => predecessor hn pt (dual_six L) (fun _ _ => six)
  obtain ⟨γ,hγ⟩ := norm_witness L 6 t Y (Or.inr rfl) ht he
  rw [beta_power] at hγ
  push_cast at hγ
  change γ^2=6^2*(t:L)^4-s*β^4 at hγ
  apply nonrational pl bk (6*t) (by positivity)
  push_cast
  have ht' : (t:L)≠0 := by exact_mod_cast ht
  refine ⟨pow_ne_zero 2 (div_ne_zero (mul_ne_zero (by norm_num) ht') hb),
    (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩,36*(t:L)*γ/β^3,?_⟩
  rw [div_pow,mul_pow,hγ]
  field_simp
  ring

theorem no_six (t Y : ℚ) (ht : t≠0)
    (he : Y^2=(6^2*t^4)^2-21*(6^2*t^4)+112) : False := by
  let _ : IsDomain Order7 := domain
  exact exclude_six (FractionRing Order7) t Y ht he

end FctCubeSeven.C6

/-!
The three branch on the sixth Poonen, Schaefer and Stoll curve.
The first descent has just the two torsion classes. The new
generator is detected on the dual curve instead.
-/
namespace FctCubeSeven.C6

open WeierstrassCurve WeierstrassCurve.Affine

private theorem nonsingular {L : Type} [Field L] [CharZero L] {x y B : L}
    (hx : x≠0) (he : y^2=x^3+B*x) : (Kummer.curve 0 0 B).Nonsingular x y := by
  rw [nonsingular_iff,Kummer.equation]
  refine ⟨by linear_combination he,?_⟩
  dsimp only [Kummer.curve]
  by_cases hy : y=0
  · left
    intro hz
    rw [hy] at he
    apply pow_ne_zero 3 hx
    linear_combination (he-x*hz)/2
  · right
    intro h
    apply hy
    linear_combination h/2

theorem three_digits (L : Type) [Field L] [CharZero L] [DecidableEq L]
    [Algebra Order7 L] [IsFractionRing Order7 L]
    (β : L) (hβ : β=algebraMap Order7 L QuadraticAlgebra.omega)
    (x y : L) (hx : x≠0) (hsq : IsSquare x) (he : y^2=x^3+(-9*(10+β))*x) :
    let B := -9*(10+β)
    ∃ q : (Kummer.curve 0 0 B).Nonsingular ((3:L)^2) (9*(1-β)),
      ∃ p : (Kummer.curve 0 0 B).Nonsingular x y,
        Binary.Digits (Point.some _ _ q) ∧
        (Binary.Deep 1 (Point.some _ _ p) ∨ Binary.Deep 1 (Point.some _ _ p-Point.some _ _ q)) := by
  let B := -9*(10+β)
  have hb : β^2-β+2=0 := by
    have h : (QuadraticAlgebra.omega:Order7)^2-QuadraticAlgebra.omega+2=0 := by decide +kernel
    rw [hβ]
    simpa only [map_add,map_sub,map_pow,map_ofNat,map_zero] using congrArg (algebraMap Order7 L) h
  have bn : ¬ IsSquare B := by unfold B; rw [hβ]; exact nonsquare_three L
  have bn' : B≠0 := fun h => bn (h.symm ▸ IsSquare.zero)
  have hd : (3:L) ≠ 0 := by norm_num
  have hc : Kummer.Classes 0 0 B 1 := by
    intro u v hu hv
    have ht : v^2=u^3+B*u := by linear_combination hv
    unfold B at ht ⊢
    rw [hβ] at ht ⊢
    exact (classes_three L u v hu ht).imp_right Or.inl
  have ht : Kummer.Classes 0 0 (-4*B) (2*3^2+2*(9*(1-β))/3) := by
    rw [show -4*B=36*(10+β) by unfold B; ring,
      show (2:L)*3^2+2*(9*(1-β))/3=24-6*β by ring,hβ]
    exact dual_three L
  have q : (Kummer.curve 0 0 B).Nonsingular ((3:L)^2) (9*(1-β)) := by
    apply nonsingular (pow_ne_zero 2 hd)
    unfold B
    linear_combination 81*hb
  have p : (Kummer.curve 0 0 B).Nonsingular x y := nonsingular hx he
  exact ⟨q,p,Kummer.two_stage_digits bn' bn q hd hc ht,
    Kummer.two_stage_start bn' bn q hd ht p hx hsq⟩

theorem three_point (L : Type) [Field L] [CharZero L] [Algebra Order7 L]
    (t Y : ℚ) (ht : t≠0) (he : Y^2=(3^2*t^4)^2-21*(3^2*t^4)+112) :
    let x := (3*(t:L))^2
    x≠0 ∧ IsSquare x ∧ ∃ y : L,
      y^2=x^3+(-9*(10+algebraMap Order7 L QuadraticAlgebra.omega))*x := by
  obtain ⟨γ,hγ⟩ := norm_witness L 3 t Y (Or.inl rfl) ht he
  push_cast at hγ
  have ht' : (t:L) ≠ 0 := by exact_mod_cast ht
  refine ⟨pow_ne_zero _ (mul_ne_zero (by norm_num) ht'),
    (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩,9*(t:L)*γ,?_⟩
  linear_combination 81*(t:L)^2*hγ

end FctCubeSeven.C6
