import Conjectures.Goldbach.FctCube7.KummerGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Padics.PadicIntegers
import Conjectures.Goldbach.FctCube7.C6Algebra

/-!
The near-infinity chart of a short quartic twist. This is an exact
chord and tangent calculation on the elliptic curves obtained from
the sixth quartic of Poonen, Schaefer and Stoll. The two Vieta
identities also handle coincidence of the first two roots.
-/
namespace FctCubeSeven.C6.Formal

open WeierstrassCurve WeierstrassCurve.Affine

variable {K k : Type} [Field K] [Field k]

abbrev W (B : K) := Kummer.curve 0 0 B

private theorem slope_laws [DecidableEq K] {B x y u v : K}
    (p : (W B).Nonsingular x y) (q : (W B).Nonsingular u v)
    (hxy : ¬ (x=u ∧ y=(W B).negY u v)) :
    let m := (W B).slope x u y v
    m*(x-u)=y-v ∧ x^2+x*u+u^2+B=m*(y+v) := by
  by_cases hx : x=u
  · have hy : y ≠ (W B).negY u v := fun h => hxy ⟨hx,h⟩
    have hyv := Y_eq_of_Y_ne p.1 q.1 hx hy
    subst u
    subst v
    have hn := sub_ne_zero.mpr hy
    dsimp only
    rw [slope_of_Y_ne rfl hy]
    constructor
    · ring
    · dsimp only [W,Kummer.curve,negY] at hn ⊢
      rw [show y+y=y-(-y-2*0*x-0) by ring,div_mul_cancel₀ _ hn]
      ring
  · dsimp only
    rw [slope_of_X_ne hx]
    refine ⟨div_mul_cancel₀ _ (sub_ne_zero.mpr hx),?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hx)]
    have ha := Kummer.equation.mp p.1
    have hb := Kummer.equation.mp q.1
    linear_combination hb-ha

set_option maxHeartbeats 1600000 in
private theorem secant (B x u m h : k)
    (h1 : (m*x+h)^2=x*(x^2+B))
    (h2 : x^2+x*u+u^2+B=m*((m*x+h)+(m*u+h)))
    (hy : m*x+h ≠ 0) (hv : m*u+h ≠ 0)
    (α γ : k)
    (hd : 1-B*(-x/(m*x+h))*(-1/(m*x+h)+ -1/(m*u+h)) ≠ 0)
    (ha : (1-B*(-x/(m*x+h))*(-1/(m*x+h)+ -1/(m*u+h)))*α =
      (-x/(m*x+h))^2+(-x/(m*x+h))*(-u/(m*u+h))+(-u/(m*u+h))^2+B*(-1/(m*u+h))^2)
    (hg : γ= -1/(m*x+h)-α*(-x/(m*x+h))) (he : 1+B*α^2 ≠ 0) :
    let t := m^2-x-u
    let r := m*t+h
    r ≠ 0 ∧ t/r= -x/(m*x+h)+ -u/(m*u+h)+2*B*α*γ/(1+B*α^2) ∧ 1/r=α*(t/r)-γ := by
  let t := m^2-x-u
  let r := m*t+h
  have h3 : x*u*t=h^2 := by
    unfold t
    linear_combination -h1-x*h2
  have hm : m+h*α=0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero,mul_add,mul_left_comm _ h,ha]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hv))
    rw [mul_zero]
    calc
      _ = m*((m*x+h)^2*(m*u+h)^2-B*x*((m*u+h)^2+(m*x+h)*(m*u+h)))+
          h*(x^2*(m*u+h)^2+x*u*(m*x+h)*(m*u+h)+u^2*(m*x+h)^2+B*(m*x+h)^2) := by
        clear h1
        field_simp; ring
      _ = 0 := by
        unfold t at h3
        linear_combination (h^3-3*h*m^2*x*u-m^3*x^2*u-m^3*x*u^2)*h2 -
          m*(3*h^2+3*h*m*x+3*h*m*u+m^2*x^2+m^2*x*u+m^2*u^2)*h3
  have hc : h*γ= -1 := by
    rw [hg]
    field_simp
    linear_combination x*hm
  have hh : h ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact (neg_ne_zero.mpr one_ne_zero) hc.symm
  have hk : m*γ = α := by linear_combination γ*hm-α*hc
  have hprod : (m*x+h)*(m*u+h)*r=h^3*(1+B*α^2) := by
    calc
      _ = h*(h^2+B*m^2) := by
        unfold r t
        unfold t at h3
        linear_combination m^3*h3-m^2*h*h2
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hm]; ring
  have hr : r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hprod
    exact (mul_ne_zero (pow_ne_zero 3 hh) he) hprod.symm
  have hsum : t*(m*x+h)*(m*u+h)+x*(m*u+h)*r+u*(m*x+h)*r=2*B*m*h := by
    unfold r t
    unfold t at h3
    linear_combination 3*m^2*h3-2*m*h*h2
  have hz : t/r+x/(m*x+h)+u/(m*u+h)=2*B*α*γ/(1+B*α^2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hy hv) hr)
    conv => rhs; rw [hprod]
    calc
      _ = t*(m*x+h)*(m*u+h)+x*(m*u+h)*r+u*(m*x+h)*r := by field_simp
      _ = 2*B*m*h := hsum
      _ = _ := by
        rw [mul_assoc (h^3),mul_div_cancel₀ _ he]
        linear_combination 2*B*h*hm-2*B*h^2*α*hc
  refine ⟨hr,?_,?_⟩
  · change t/r=_
    linear_combination hz
  · change 1/r=α*(t/r)-γ
    field_simp
    unfold r
    linear_combination t*hk+hc

theorem chord [DecidableEq K] (f : K →+* k) {B x y u v : K}
    (p : (W B).Nonsingular x y) (q : (W B).Nonsingular u v)
    (hxy : ¬ (x=u ∧ y=(W B).negY u v)) (hy : f y ≠ 0) (hv : f v ≠ 0)
    (α γ : k)
    (hd : 1-f B*(-f x/f y)*(-1/f y+ -1/f v) ≠ 0)
    (ha : (1-f B*(-f x/f y)*(-1/f y+ -1/f v))*α =
      (-f x/f y)^2+(-f x/f y)*(-f u/f v)+(-f u/f v)^2+f B*(-1/f v)^2)
    (hg : γ= -1/f y-α*(-f x/f y)) (he : 1+f B*α^2 ≠ 0) :
    let m := (W B).slope x u y v
    let X := (W B).addX x u m
    let Y := (W B).addY x u y m
    f Y ≠ 0 ∧ -f X/f Y= -f x/f y+ -f u/f v+2*f B*α*γ/(1+f B*α^2) ∧
      -1/f Y=α*(-f X/f Y)-γ := by
  let M := (W B).slope x u y v
  let m := f M
  let h := f y-m*f x
  obtain ⟨hm,hm'⟩ := slope_laws p q hxy
  have hm1 : m*(f x-f u)=f y-f v := by simpa only [map_mul,map_sub] using congrArg f hm
  have hm2 : f x^2+f x*f u+f u^2+f B=m*(f y+f v) := by
    simpa only [map_add,map_mul,map_pow] using congrArg f hm'
  have hy' : f y=m*f x+h := by unfold h; ring
  have hv' : f v=m*f u+h := by unfold h; linear_combination hm1
  have hp : f y^2=f x*(f x^2+f B) := by
    simpa only [map_pow,map_add,map_mul,map_zero,zero_mul,add_zero] using
      congrArg f (Kummer.equation.mp p.1)
  let t := m^2-f x-f u
  have hx3 : f ((W B).addX x u M) = t := by
    simp [addX,W,Kummer.curve,t,m]
  have hy3 : f ((W B).addY x u y M) = -(m*t+h) := by
    rw [addY,negAddY,negY,map_sub,map_sub,map_neg,map_mul,map_add,map_mul,map_sub,hx3]
    simp only [W,Kummer.curve,map_zero,map_mul,m,h]
    ring
  rw [hy',hv'] at hd ha hm2
  rw [hy'] at hy hg hp
  rw [hv'] at hv
  have hn := secant (f B) (f x) (f u) m h hp hm2 hy hv α γ hd ha hg he
  dsimp only
  rw [hx3,hy3,hy',hv']
  simpa only [neg_ne_zero,neg_div_neg_eq] using hn

noncomputable def z {B : K} (f : K →+* ℚ_[2]) : (W B).Point → ℚ_[2]
  | .zero => 0
  | .some x y _ => -f x / f y

end FctCubeSeven.C6.Formal

/-!
Integral formal parameters and control of their first nonlinear term
for the sixth Poonen, Schaefer and Stoll curve. A chord of depth n
differs from addition on the scaled parameter by a multiple of
two times the fourth power of the scale.
-/
namespace FctCubeSeven.C6.Formal

open WeierstrassCurve WeierstrassCurve.Affine

private theorem literal (n : ℕ) [Nat.AtLeastTwo n] :
    ((ofNat(n) : ℤ_[2]) : ℚ_[2]) = ofNat(n) := rfl

theorem odd_unit (a : ℤ_[2]) : IsUnit (1+2*a) := by
  by_contra h
  have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hi := dvd_sub hd (dvd_mul_right (2:ℤ_[2]) a)
  rw [add_sub_cancel_right] at hi
  have hn := (PadicInt.norm_lt_one_iff_dvd (1:ℤ_[2])).mpr hi
  simp at hn

private theorem small_unit (t a : ℤ_[2]) (ht : (2:ℤ_[2]) ∣ t) : IsUnit (1+t^4*a) := by
  obtain ⟨r,hr⟩ := ht
  rw [hr,show (2*r)^4*a=2*(8*r^4*a) by ring]
  exact odd_unit _

private theorem parameters (t b x y u v : ℤ_[2]) (ht : (2:ℤ_[2]) ∣ t) :
    ∃ A C E : ℤ_[2],
      let T := (t:ℚ_[2])
      let B := (b:ℚ_[2])
      let z₁ := T*x
      let z₂ := T*y
      let w₁ := T^3*u
      let w₂ := T^3*v
      let a := T^2*A
      let c := T^3*C
      let d := 1-B*z₁*(w₁+w₂)
      d ≠ 0 ∧ d*a=z₁^2+z₁*z₂+z₂^2+B*w₂^2 ∧ c=w₁-a*z₁ ∧
        1+B*a^2 ≠ 0 ∧ 2*B*a*c/(1+B*a^2)=2*T^5*E := by
  let d := 1+t^4*(-(b*x*(u+v)))
  have hd : IsUnit d := small_unit t _ ht
  obtain ⟨A,ha⟩ := (hd.dvd : d ∣ x^2+x*y+y^2+t^4*(b*v^2))
  let C := u-A*x
  let e := 1+t^4*(b*A^2)
  have he : IsUnit e := small_unit t _ ht
  obtain ⟨E,he'⟩ := (he.dvd : e ∣ b*A*C)
  have hd' := PadicInt.coe_ne_zero.mpr hd.ne_zero
  have hn' := PadicInt.coe_ne_zero.mpr he.ne_zero
  have ha' := congrArg (fun x : ℤ_[2] => (x:ℚ_[2])) ha
  have hh := congrArg (fun x : ℤ_[2] => (x:ℚ_[2])) he'
  unfold d at hd' ha'
  unfold e at hn' hh
  push_cast [literal] at hd' hn' ha' hh
  have hn : 1+(b:ℚ_[2])*((t:ℚ_[2])^2*A)^2 ≠ 0 := by
    convert hn' using 1
    ring
  refine ⟨A,C,E,?_,?_,?_,hn,?_⟩
  · convert hd' using 1
    ring
  · linear_combination -(t:ℚ_[2])^2*ha'
  · dsimp only [C]
    push_cast [literal]
    ring
  · rw [div_eq_iff hn]
    linear_combination 2*(t:ℚ_[2])^5*hh

variable {K : Type} [Field K] {B : K}

def Param (f : K →+* ℚ_[2]) (n : ℕ) : (W B).Point → ℤ_[2] → Prop
  | .zero,u => u=0
  | .some x y _,u => f y ≠ 0 ∧ -f x/f y=(2:ℚ_[2])^n*u ∧
    ∃ v : ℤ_[2], -1/f y=((2:ℚ_[2])^n)^3*v

variable {f : K →+* ℚ_[2]} {n : ℕ} {P Q : (W B).Point} {u v : ℤ_[2]}

theorem Param.out (hp : Param f n P u) : z f P = (2:ℚ_[2])^n*u := by
  cases P with
  | zero => change u=0 at hp; simp [z,hp]
  | some x y p => exact hp.2.1

theorem Param.unique (hp : Param f n P u) (hq : Param f n P v) : u=v :=
  PadicInt.coe_inj.mp (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℚ_[2])≠0))
    (hp.out.symm.trans hq.out))

private theorem depth (n : ℕ) (hn : 1≤n) : (2:ℤ_[2]) ∣ 2^n :=
  dvd_pow_self 2 (by omega)

theorem Param.add [DecidableEq K] (hn : 1≤n) (b : ℤ_[2]) (hb : f B=(b:ℚ_[2]))
    (hp : Param f n P u) (hq : Param f n Q v) :
    ∃ e : ℤ_[2], Param f n (P+Q) (u+v+2*(2^n)^4*e) := by
  cases P with
  | zero =>
    change u=0 at hp
    exact ⟨0,by simpa [← Point.zero_def,hp] using hq⟩
  | some x y p =>
    cases Q with
    | zero =>
      change v=0 at hq
      exact ⟨0,by simpa [← Point.zero_def,hq] using hp⟩
    | some r s q =>
      obtain ⟨hy,hx,a,ha⟩ := hp
      obtain ⟨hs,hr,c,hc⟩ := hq
      by_cases h : x=r ∧ y=(W B).negY r s
      · rw [Point.add_of_Y_eq h.1 h.2]
        refine ⟨0,?_⟩
        change u+v+2*(2^n)^4*0=0
        rw [mul_zero,add_zero]
        have hfy : f y = -f s := by simp [h.2,negY,W,Kummer.curve]
        rw [h.1,hfy,neg_div_neg_eq] at hx
        apply PadicInt.coe_inj.mp
        rw [PadicInt.coe_add,PadicInt.coe_zero]
        apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℚ_[2]) ≠ 0))
        rw [mul_add,← hx,← hr,neg_div,add_neg_cancel,mul_zero]
      let t : ℤ_[2] := 2^n
      obtain ⟨A,C,E,hd,hA,hC,he,hE⟩ := parameters t b u v a c (depth n hn)
      dsimp only [t] at hd hA hC he hE
      push_cast [literal] at hd hA hC he hE
      rw [←hb,←hx,←ha,←hc] at hd
      rw [←hb,←hx,←hr,←ha,←hc] at hA
      rw [←hx,←ha] at hC
      rw [←hb] at he hE
      obtain ⟨hY,hZ,hW⟩ := chord f p q h hy hs _ _ hd hA hC he
      rw [Point.add_some h]
      rw [hx,hr,hE] at hZ
      let l := u+v+2*(2^n)^4*E
      refine ⟨E,hY,?_,A*l-C,?_⟩
      · push_cast [literal]
        linear_combination hZ
      · rw [hW,hZ]
        unfold l
        push_cast [literal]
        ring

theorem Param.smul [DecidableEq K] (hn : 1≤n) (b : ℤ_[2]) (hb : f B=(b:ℚ_[2]))
    (hp : Param f n P u) (i : ℕ) :
    ∃ e : ℤ_[2], Param f n (i • P) (i*u+2*(2^n)^4*e) := by
  induction i with
  | zero =>
    refine ⟨0,?_⟩
    rw [zero_smul]
    change ((0:ℕ):ℤ_[2])*u+2*(2^n)^4*0=0
    ring
  | succ i ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨d,hd⟩ := Param.add hn b hb he hp
    refine ⟨e+d,?_⟩
    rw [succ_nsmul,show ((i.succ:ℕ):ℤ_[2])*u+2*(2^n)^4*(e+d)=
      i*u+2*(2^n)^4*e+u+2*(2^n)^4*d by push_cast [literal]; ring]
    exact hd

theorem Param.twice [DecidableEq K] (hn : 1≤n) (b : ℤ_[2]) (hb : f B=(b:ℚ_[2]))
    (hp : Param f n P u) (hq : Param f (n+1) ((2:ℕ) • P) v) :
    ∃ e : ℤ_[2], v=u+(2^n)^4*e := by
  obtain ⟨e,he⟩ := Param.add hn b hb hp hp
  refine ⟨e,?_⟩
  have h := hq.out
  rw [two_smul,he.out,pow_succ] at h
  apply PadicInt.coe_inj.mp
  push_cast [literal] at h ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num : (2:ℚ_[2])≠0)) (by norm_num : (2:ℚ_[2])≠0))
  linear_combination -h

end FctCubeSeven.C6.Formal

/-!
The marked point on the three branch of the sixth curve in
Poonen, Schaefer and Stoll. Two exact tangent computations
supply the starting residues for the formal logarithm.
-/
namespace FctCubeSeven.C6.Formal

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

private theorem twice {B x y : K} (q : (W B).Nonsingular x y) (hy : y≠0)
    (m X Y : K) (hm : m*2*y=3*x^2+B) (hx : m^2-2*x=X) (hY : m*(x-X)-y=Y) :
    ∃ p : (W B).Nonsingular X Y, (2:ℕ) • Point.some _ _ q = Point.some _ _ p := by
  have hn : y ≠ (W B).negY x y := by
    intro h
    dsimp only [W,Kummer.curve,negY] at h
    apply hy
    linear_combination h/2
  have hq := nonsingular_add q q (fun h => hn h.2)
  have hs : (W B).slope x x y y=m := by
    rw [slope_of_Y_ne rfl hn]
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    dsimp only [W,Kummer.curve,negY]
    linear_combination -hm
  have hx' : (W B).addX x x ((W B).slope x x y y)=X := by
    rw [hs]
    dsimp only [W,Kummer.curve,addX]
    linear_combination hx
  have hy' : (W B).addY x x y ((W B).slope x x y y)=Y := by
    rw [addY,negY,negAddY,hx',hs]
    dsimp only [W,Kummer.curve]
    linear_combination hY
  refine ⟨by rw [←hx',←hy']; exact hq,?_⟩
  rw [two_smul,Point.add_self_of_Y_ne hn,Point.some.injEq]
  exact ⟨hx',hy'⟩

omit [CharZero K] [DecidableEq K] in
private theorem linear_ne (β : K) (hb : β^2-β+2=0) (a b : K) (h : a^2+a*b+2*b^2 ≠ 0) :
    a+b*β≠0 := by
  intro he
  apply h
  linear_combination (a+b*(1-β))*he+b^2*hb

private theorem lift_int (x : ℤ_[2]) (n : ℕ) (hn : Nat.Coprime 2 n) :
    ∃ a : ℤ_[2], (a:ℚ_[2])=x/(n:ℚ_[2]) := by
  have h := (Padic.norm_natCast_eq_one_iff (p:=2) (n:=n)).mpr hn
  refine ⟨⟨(x:ℚ_[2])/(n:ℚ_[2]),?_⟩,rfl⟩
  change ‖(x:ℚ_[2])/(n:ℚ_[2])‖≤1
  rw [norm_div,h,div_one]
  exact x.prop

set_option maxHeartbeats 1800000 in
theorem marker3 (f : K →+* ℚ_[2]) (β : K) (hb : β^2-β+2=0)
    (hf : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2]) ∨ f β= -5+16*(u:ℚ_[2]))
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β))) :
    let P := Point.some _ _ q
    ∃ u v : ℤ_[2],
      z f ((2:ℕ)•P)=2*(237+96*(f β-1)+256*(u:ℚ_[2])) ∧
      z f ((4:ℕ)•P)=4*(141+64*(f β-1)+256*(v:ℚ_[2])) := by
  have hn : 9*(1-β) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    rw [sub_eq_add_neg,← neg_one_mul]
    exact linear_ne β hb 1 (-1) (by norm_num)
  let x := (-199+80*β)/4
  let y := (1443+1232*β)/8
  obtain ⟨p,hp⟩ := twice q hn ((1+8*β)/2) x y
    (by linear_combination -72*hb) (by unfold x;linear_combination 16*hb)
    (by unfold x y;linear_combination -80*hb)
  have hy : y≠0 := div_ne_zero (linear_ne β hb 1443 1232 (by norm_num)) (by norm_num)
  let X := (-9991320483763639+3198607624085120*β)/760804897966864
  let Y := (569263379152270187323707+331482849024210619307968*β)/20985047172711435917888
  obtain ⟨p',hp'⟩ := twice p hy ((22818729-207619968*β)/27582692) X Y
    (by unfold x y; linear_combination -24261545136*hb/6895673)
    (by unfold x X;linear_combination 2694128194520064*hb/47550306122929)
    (by unfold x y X Y;linear_combination -38985483731958792673920*hb/327891362073616186217)
  have hY : Y≠0 := div_ne_zero
    (linear_ne β hb 569263379152270187323707 331482849024210619307968 (by norm_num))
    (by norm_num)
  have h1 : -x/y=2*(1755-1888*β)/36103 := by
    apply (div_eq_iff hy).mpr
    unfold x y
    linear_combination 581504*hb/36103
  have h2 : -X/Y=4*(106144754426677485-79199571877503424*β)/1639129708799793697 := by
    apply (div_eq_iff hY).mpr
    unfold X Y
    linear_combination 1640831232965786542428453738851901905152*hb/537456472833694218505167910369534874249
  obtain ⟨r,hr⟩ : ∃ r : ℤ_[2], f β=(r:ℚ_[2]) := by
    obtain ⟨u,h|h⟩ := hf
    · exact ⟨6+16*u,by push_cast [Dyadic.intLiteral];exact h⟩
    · exact ⟨-5+16*u,by push_cast [Dyadic.intLiteral];exact h⟩
  obtain ⟨u,hu⟩ := lift_int (-19878-13546*r) 36103 (by decide +kernel)
  obtain ⟨v,hv⟩ := lift_int (-492604854777958739-410091800527594922*r)
    1639129708799793697 (by decide +kernel)
  push_cast [Dyadic.intLiteral] at hu hv
  have hg := congrArg f h1
  have hg' := congrArg f h2
  simp only [map_div₀,map_neg,map_ofNat,map_mul,map_sub] at hg hg'
  dsimp only
  refine ⟨u,v,?_,?_⟩
  · rw [hp,z,hg,hr,hu]
    ring
  · rw [show (4:ℕ)=2*2 by decide,mul_smul,hp,hp',z,hg',hr,hv]
    ring


omit [CharZero K] in
private theorem addition_formula {B A x y X Y : K}
    (p : (W B).Nonsingular x y) (q : (W B).Nonsingular ((3:K)^2) A)
    (r : (W B).Nonsingular X Y) (he : Point.some _ _ p = Point.some _ _ q + Point.some _ _ r)
    (hh : (3:K)^2≠X) (hx : X≠0) (hy : Y≠0) :
    (x-9)*(1-9*X⁻¹)^2 = (B+243)*X⁻¹+(9*B-729)*(X⁻¹)^2+
      2*A*(1+B*(X⁻¹)^2)*(-X/Y) := by
  rw [Point.add_of_X_ne hh,Point.some.injEq] at he
  have hab := he.1
  rw [addX_of_X_ne hh,eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hh))] at hab
  dsimp only [W,Kummer.curve] at hab
  have hq := Kummer.equation.mp q.1
  have hr := Kummer.equation.mp r.1
  have hc : (x-9)*(X-9)^2 = (B+243)*X+(9*B-729)-2*A*Y := by
    linear_combination hab+hq+hr
  field_simp
  linear_combination Y*hc-2*A*hr

private noncomputable def den (k v : ℤ_[2]) := (1-9*(4*k)^2*v)^2

private noncomputable def num (k d v a : ℤ_[2]) :=
  let B := -9*(10+d)
  2*k*((B+243)*v+(9*B-729)*(4*k)^2*v^2)+
    9*(1-d)*(1+B*((4*k)^2*v)^2)*(1+2*a)

omit [CharZero K] [DecidableEq K] in
private theorem scaled (β x X Y : K) (f : K →+* ℚ_[2]) (k d v a : ℤ_[2])
    (hd : f β=(d:ℚ_[2]))
    (hv : (f X)⁻¹=(4*(k:ℚ_[2]))^2*v)
    (ha : -f X/f Y=4*(k:ℚ_[2])*(1+2*(a:ℚ_[2])))
    (he : (x-9)*(1-9*X⁻¹)^2 = (-9*(10+β)+243)*X⁻¹+(9*(-9*(10+β))-729)*(X⁻¹)^2+
      2*(9*(1-β))*(1+(-9*(10+β))*(X⁻¹)^2)*(-X/Y)) :
    (f x-9)*(den k v:ℚ_[2]) = 8*(k:ℚ_[2])*(num k d v a:ℚ_[2]) := by
  have hh := congrArg f he
  simp only [map_add,map_sub,map_mul,map_pow,map_div₀,map_inv₀,map_neg,map_one,map_ofNat,
    hd,hv,ha] at hh
  unfold den num
  push_cast [Dyadic.intLiteral]
  linear_combination hh

private theorem opposite (k v w a b s : ℤ_[2])
    (h : num k (6+16*s) v a * den k w = num k (-5-16*s) w b * den k v) : False := by
  let f := PadicInt.toZMod (p:=2)
  have h0 := congrArg f h
  have h2 : (2:ZMod 2) = 0 := by decide +kernel
  have h4 : (4:ZMod 2) = 0 := by decide +kernel
  have h5 : (5:ZMod 2) = 1 := by decide +kernel
  have h6 : (6:ZMod 2) = 0 := by decide +kernel
  have h9 : (9:ZMod 2) = 1 := by decide +kernel
  have h16 : (16:ZMod 2) = 0 := by decide +kernel
  simp [num,den,map_ofNat,h2,h4,h5,h6,h9,h16] at h0

set_option maxHeartbeats 1600000 in
omit [CharZero K] in
theorem forbid_add (f g : K →+* ℚ_[2]) (β : K)
    (hf : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2])) (hg : f β+g β=1)
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β))) {x y : K}
    (p : (W (-9*(10+β))).Nonsingular x y) (hfg : f x=g x) {X Y : K}
    (r : (W (-9*(10+β))).Nonsingular X Y)
    (he : Point.some _ _ p=Point.some _ _ q+Point.some _ _ r)
    (n : ℕ) (hn : 2≤n) (hx : f X ≠ 0) (hv : (f X).valuation<0)
    (v w a b : ℤ_[2])
    (h1 : (f X)⁻¹=((2:ℚ_[2])^n)^2*v)
    (h2 : (g X)⁻¹=((2:ℚ_[2])^n)^2*w)
    (h3 : -f X/f Y=(2:ℚ_[2])^n*(1+2*(a:ℚ_[2])))
    (h4 : -g X/g Y=(2:ℚ_[2])^n*(1+2*(b:ℚ_[2]))) : False := by
  have hh : (3:K)^2≠X := by
    intro h
    rw [← h,map_pow,map_ofNat,Padic.valuation_pow,Dyadic.vthree,mul_zero] at hv
    exact lt_irrefl _ hv
  have hy : Y≠0 := by
    intro h
    rw [h,map_zero,div_zero] at h3
    exact (Dyadic.leading n a).1 h3.symm
  have ht := addition_formula p q r he hh (fun h => hx (by rw [h,map_zero])) hy
  let k : ℤ_[2] := 2^(n-2)
  have hk : (2:ℚ_[2])^n=4*(k:ℚ_[2]) := by
    unfold k
    push_cast [Dyadic.intLiteral]
    rw [show (4:ℚ_[2])=2^2 by norm_num,←pow_add,Nat.add_sub_of_le hn]
  have hk' : (k:ℚ_[2])≠0 := right_ne_zero_of_mul
    (show 4*(k:ℚ_[2])≠0 from hk ▸ pow_ne_zero _ (by norm_num))
  rw [hk] at h1 h2 h3 h4
  obtain ⟨s,hs⟩ := hf
  have hf' := scaled β x X Y f k (6+16*s) v a (by push_cast [Dyadic.intLiteral]; exact hs) h1 h3 ht
  have hg' := scaled β x X Y g k (-5-16*s) w b (by push_cast [Dyadic.intLiteral];linear_combination hg-hs) h2 h4 ht
  rw [hfg] at hf'
  apply opposite k v w a b s
  apply PadicInt.coe_inj.mp
  push_cast [Dyadic.intLiteral]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8:ℚ_[2])≠0) hk')
  rw [←mul_assoc,←hf',←mul_assoc (8*(k:ℚ_[2])),←hg']
  ring

end FctCubeSeven.C6.Formal

/-!
Depth in each of the two completions at two on the three-cover
of the sixth curve of Poonen, Schaefer and Stoll. This proves
separation without invoking a finite generation theorem.
-/
namespace FctCubeSeven.C6.Formal

open WeierstrassCurve WeierstrassCurve.Affine Padic

variable {K : Type} [Field K]

structure Place (f : K →+* ℚ_[2]) (β : K) : Prop where
  root : β^2-β+2=0
  ns : ¬ IsSquare (-9*(10+β))
  res : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2]) ∨ f β= -5+16*(u:ℚ_[2])

variable {f : K →+* ℚ_[2]} {β : K}

theorem Place.integral (h : Place f β) : ∃ b : ℤ_[2], f β=(b:ℚ_[2]) := by
  obtain ⟨u,h|h⟩ := h.res
  · exact ⟨6+16*u,by push_cast [Dyadic.intLiteral]; exact h⟩
  · exact ⟨-5+16*u,by push_cast [Dyadic.intLiteral]; exact h⟩

theorem Place.coeff (h : Place f β) : ∃ b : ℤ_[2], f (-9*(10+β))=(b:ℚ_[2]) := by
  obtain ⟨b,hb⟩ := h.integral
  exact ⟨-9*(10+b),by rw [map_mul,map_neg,map_ofNat,map_add,map_ofNat,hb]; push_cast [Dyadic.intLiteral]; rfl⟩

private def Pole (f : K →+* ℚ_[2]) {B : K} (n : ℕ) : (W B).Point → Prop
  | .zero => True
  | .some x _ _ => f x≠0 ∧ (f x).valuation ≤ -2*(n:ℤ)

variable [CharZero K] [DecidableEq K]

private theorem Place.pole (h : Place f β) (n : ℕ) (hn : 1≤n)
    (R : (W (-9*(10+β))).Point) :
    Pole f n ((2^n:ℕ) • R) := by
  let B := -9*(10+β)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_smul]
    generalize (2^n:ℕ) • R = Q at ih ⊢
    cases Q with
    | zero => rw [← Point.zero_def,smul_zero]; trivial
    | some x y p =>
      rw [two_smul]
      by_cases ht : y=(W B).negY x y
      · rw [Point.add_self_of_Y_eq ht]
        trivial
      have hy : y ≠ 0 := by
        intro hy
        apply ht
        simp [hy,negY,W,Kummer.curve]
      have hy2 : y^2=x*(x^2+B) := by
        simpa only [zero_mul,add_zero] using Kummer.equation.mp p.1
      have hx : x ≠ 0 := by
        intro hx
        exact pow_ne_zero 2 hy (by rw [hy2,hx,zero_mul])
      let X := (W B).addX x x ((W B).slope x x y y)
      have hd : X*(4*x*(x^2+B))=(x^2-B)^2 := by
        unfold X
        rw [addX_self_of_Y_ne p.1 ht]
        dsimp only [W,Kummer.curve,b₂,b₄,b₆,b₈]
        have hn' : 4*x*(x^2+B) ≠ 0 := by
          rw [mul_assoc,←hy2]
          exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
        rw [eq_comm,← div_eq_iff hn']
        unfold B
        congr 1 <;> ring
      have hX : X ≠ 0 := by
        intro hz
        rw [hz,zero_mul,eq_comm,sq_eq_zero_iff,sub_eq_zero] at hd
        exact h.ns ((isSquare_iff_exists_sq _).mpr ⟨x,hd.symm⟩)
      have hu : f X*(4*f x*(f x^2-9*(10+f β)))=(f x^2+9*(10+f β))^2 := by
        simpa only [B,map_mul,map_pow,map_ofNat,map_add,map_neg,map_sub,neg_mul,
          sub_eq_add_neg,neg_neg] using congrArg f hd
      have hf := (map_ne_zero_iff f f.injective).mpr hx
      have hF := (map_ne_zero_iff f f.injective).mpr hX
      rw [Point.add_self_of_Y_ne ht]
      refine ⟨hF,?_⟩
      change (f X).valuation ≤ -2*((n.succ:ℕ):ℤ)
      by_cases hn0 : n=0
      · have hb : f β^2-f β+2=0 := by
          simpa only [map_pow,map_add,map_sub,map_zero,map_ofNat] using congrArg f h.root
        have hs : IsSquare (f x*(f x^2-9*(10+f β))) := by
          refine (isSquare_iff_exists_sq _).mpr ⟨f y,?_⟩
          simpa only [B,map_mul,map_pow,map_ofNat,map_add,map_neg,neg_mul,
            sub_eq_add_neg] using (congrArg f hy2).symm
        simpa [hn0] using Dyadic.step3 (f x) (f X) (f β) hb h.res hf hF hu hs
      · have hl : (f x).valuation ≤ -2*(n:ℤ) := (ih (by omega)).2
        rw [Dyadic.deep3 (f x) (f X) (f β) h.res hf hF hu (by omega)]
        omega

theorem Place.separated (h : Place f β) : Binary.Separated (W (-9*(10+β))).Point := by
  intro Q hd
  cases Q with
  | zero => rfl
  | some x y p =>
    let n := (-(f x).valuation).toNat+1
    obtain ⟨R,hr⟩ := hd n
    have ha := h.pole n (by unfold n; omega) R
    rw [←hr] at ha
    have hb : (f x).valuation ≤ -2*(n:ℤ) := ha.2
    unfold n at hb
    omega

omit [CharZero K] [DecidableEq K] in
private theorem factor (x : ℚ_[2]) (n : ℕ) (hx : x≠0) (hv : (n:ℤ) ≤ x.valuation) :
    ∃ u : ℤ_[2], x=(2:ℚ_[2])^n*u := by
  have h2 : (2:ℚ_[2])^n ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨⟨x/2^n,(norm_le_one_iff_val_nonneg _).mpr ?_⟩,?_⟩
  · rw [div_eq_mul_inv,valuation_mul hx (inv_ne_zero h2),valuation_inv,valuation_pow,
      Dyadic.vtwo,mul_one]
    omega
  · change x=(2:ℚ_[2])^n*(x/2^n)
    rw [mul_div_cancel₀ _ h2]

omit [CharZero K] [DecidableEq K] in
private theorem Place.y_val (h : Place f β)
    {x y : K} (p : (W (-9*(10+β))).Nonsingular x y)
    (hx : f x≠0) (hv : (f x).valuation<0) :
    f y≠0 ∧ 2*(f y).valuation=3*(f x).valuation := by
  obtain ⟨b,hb⟩ := h.coeff
  have hB : f (-9*(10+β)) ≠ 0 := by
    exact (map_ne_zero_iff f f.injective).mpr (fun hz => h.ns (hz.symm ▸ IsSquare.zero))
  have he : f y^2=f x*(f x^2+f (-9*(10+β))) := by
    simpa only [map_pow,map_mul,map_add,map_zero,zero_mul,add_zero] using
      congrArg f (Kummer.equation.mp p.1)
  have hBv : 0 ≤ (f (-9*(10+β))).valuation := by rw [hb]; exact PadicInt.valuation_coe_nonneg
  have ha := Dyadic.add_lt (pow_ne_zero 2 hx) hB (by rw [valuation_pow,Nat.cast_ofNat]; omega)
  have hy : f y ≠ 0 := by
    intro hy
    rw [hy,zero_pow (by decide)] at he
    exact mul_ne_zero hx ha.1 he.symm
  have ht := congrArg (fun t : ℚ_[2] => t.valuation) he
  rw [valuation_pow,valuation_mul hx ha.1,ha.2,valuation_pow] at ht
  norm_num at ht
  exact ⟨hy,by omega⟩

theorem Place.param (h : Place f β) (n : ℕ) (hn : 1≤n)
    (R : (W (-9*(10+β))).Point) : ∃ u : ℤ_[2], Param f n ((2^n:ℕ) • R) u := by
  have hq := h.pole n hn R
  generalize (2^n:ℕ) • R = Q at hq ⊢
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y p =>
    obtain ⟨hx,hv⟩ := hq
    obtain ⟨hy,ht⟩ := h.y_val p hx (by omega)
    obtain ⟨u,hu⟩ := factor (-f x/f y) n (div_ne_zero (neg_ne_zero.mpr hx) hy) (by
      rw [div_eq_mul_inv,valuation_mul (neg_ne_zero.mpr hx) (inv_ne_zero hy),
        valuation_inv,Dyadic.vneg]
      omega)
    obtain ⟨v,hv⟩ := factor (-1/f y) (n*3) (div_ne_zero (by norm_num) hy) (by
      rw [div_eq_mul_inv,valuation_mul (by norm_num) (inv_ne_zero hy),valuation_inv,
        Dyadic.vneg,valuation_one]
      omega)
    rw [pow_mul] at hv
    exact ⟨u,hy,hu,v,hv⟩

theorem Place.finite (h : Place f β) {x y : K} (p : (W (-9*(10+β))).Nonsingular x y)
    (n : ℕ) (hn : 1≤n) (R : (W (-9*(10+β))).Point)
    (he : Point.some _ _ p=(2^n:ℕ) • R) :
    f x ≠ 0 ∧ (f x).valuation < 0 ∧ ∃ v : ℤ_[2], (f x)⁻¹=((2:ℚ_[2])^n)^2*v := by
  have hq := h.pole n hn R
  rw [←he] at hq
  obtain ⟨hx,hv⟩ := hq
  obtain ⟨v,hv2⟩ := factor (f x)⁻¹ (n*2) (inv_ne_zero hx)
    (by rw [valuation_inv]; omega)
  rw [pow_mul] at hv2
  exact ⟨hx,by omega,v,hv2⟩

end FctCubeSeven.C6.Formal

/-!
Scaled local parameters on the three-cover of the sixth
Poonen, Schaefer and Stoll curve. Comparison in the two
completions at two detects nonrational coordinates for
every first nonzero binary digit at a positive depth.
-/
namespace FctCubeSeven.C6.Formal

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  {f : K →+* ℚ_[2]} {β : K}

private noncomputable def stepSize (n : ℕ) : ℤ_[2] := if n=1 then 16 else 128
private noncomputable def seed (n : ℕ) (b : ℤ_[2]) : ℤ_[2] := if n=1 then 13 else 77+64*b

private theorem divisors (n : ℕ) (hn : 1≤n) :
    stepSize n ∣ (2^n)^4 ∧ stepSize n ∣ 256 := by
  by_cases h : n=1
  · rw [h]
    exact ⟨⟨1,by norm_num [stepSize]⟩,⟨16,by norm_num [stepSize]⟩⟩
  simp only [stepSize,h,ite_false]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 2≤n)
  refine ⟨⟨2*((2:ℤ_[2])^r)^4,?_⟩,⟨2,by norm_num⟩⟩
  rw [hr,pow_add]
  ring

private theorem Place.start (h : Place f β) (b : ℤ_[2]) (hb : f β=(b:ℚ_[2]))
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β)))
    (n : ℕ) (hn : 1≤n) :
    ∃ e : ℤ_[2], Param f n ((2^n:ℕ) • Point.some _ _ q) (seed n b+stepSize n*e) := by
  let P := Point.some _ _ q
  obtain ⟨c,hc⟩ := h.coeff
  obtain ⟨u,v,hu,hv⟩ := marker3 f β h.root h.res q
  rw [hb] at hu hv
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨w,hw⟩ := h.param (n+1) hn P
    by_cases h1 : n=0
    · subst n
      refine ⟨14+6*(b-1)+16*u,?_⟩
      have he := hw.out
      change z f ((2:ℕ) • P) = (2:ℚ_[2])^1*w at he
      rw [hu] at he
      have ht : w=seed 1 b+stepSize 1*(14+6*(b-1)+16*u) := by
        apply PadicInt.coe_inj.mp
        simp only [seed,stepSize,ite_true]
        push_cast [Dyadic.intLiteral]
        linear_combination -he/2
      rwa [ht] at hw
    by_cases h2 : n=1
    · subst n
      refine ⟨2*v,?_⟩
      have he := hw.out
      change z f ((4:ℕ) • P) = (2:ℚ_[2])^2*w at he
      rw [hv] at he
      have ht : w=seed 2 b+stepSize 2*(2*v) := by
        apply PadicInt.coe_inj.mp
        norm_num [seed,stepSize,Dyadic.intLiteral]
        linear_combination -he/4
      rwa [ht] at hw
    obtain ⟨e,he⟩ := ih (by omega)
    have hwd := hw
    rw [pow_succ',mul_smul] at hwd
    obtain ⟨a,ha⟩ := Param.twice (by omega) c hc he hwd
    obtain ⟨d,hd⟩ := (divisors n (by omega)).1
    refine ⟨e+d*a,?_⟩
    have ht : w=seed (n+1) b+stepSize (n+1)*(e+d*a) := by
      rw [ha,hd]
      simp only [seed,stepSize,h2,show n+1≠1 by omega,ite_false]
      ring
    rwa [ht] at hw

private theorem Place.scaled (h : Place f β) (b : ℤ_[2]) (hb : f β=(b:ℚ_[2]))
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β)))
    (n : ℕ) (hn : 1≤n) (i : ℕ) (S : (W (-9*(10+β))).Point) :
    ∃ e : ℤ_[2], Param f n ((2^n:ℕ) • (i • Point.some _ _ q + (256:ℕ) • S))
      (i * seed n b+stepSize n*e) := by
  obtain ⟨c,hc⟩ := h.coeff
  obtain ⟨w,hw⟩ := h.start b hb q n hn
  obtain ⟨v,hv⟩ := h.param n hn S
  obtain ⟨a,ha⟩ := Param.smul hn c hc hw i
  obtain ⟨d,hd⟩ := Param.smul hn c hc hv 256
  obtain ⟨e,he⟩ := Param.add hn c hc ha hd
  obtain ⟨⟨l,hl⟩,⟨m,hm⟩⟩ := divisors n hn
  refine ⟨i*w+2*l*(a+d+e)+m*v,?_⟩
  rw [smul_add,smul_comm (2^n:ℕ) i,smul_comm (2^n:ℕ) (256:ℕ)]
  convert he using 1
  push_cast [Dyadic.intLiteral]
  rw [hl,hm]
  ring

private theorem Place.odd_param (h : Place f β)
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β)))
    (n : ℕ) (hn : 2≤n) (i : ℕ) (hi : Odd i) (S : (W (-9*(10+β))).Point) :
    ∃ a : ℤ_[2], Param f n ((2^n:ℕ) • (i • Point.some _ _ q + (256:ℕ) • S))
      (1+2*a) := by
  obtain ⟨b,hb⟩ := h.integral
  obtain ⟨e,he⟩ := h.scaled b hb q n (by omega) i S
  obtain ⟨j,hj⟩ := hi
  refine ⟨j*(77+64*b)+38+32*b+64*e,?_⟩
  convert he using 1
  simp only [seed,stepSize,show n≠1 by omega,ite_false,hj]
  push_cast [Dyadic.intLiteral]
  ring

set_option maxHeartbeats 800000 in
private theorem avoid_one (i : ℕ) (hi : Odd i) (t v a b : ℤ_[2])
    (h1 : v=(1+16*(-9*(10+(6+16*t)))*v^2)*(i*13+16*a)^2)
    (h2 : v=(1+16*(-9*(10+(-5-16*t)))*v^2)*(i*13+16*b)^2) : False := by
  let x := (i:ℤ_[2])*13+16*a
  let y := (i:ℤ_[2])*13+16*b
  have hz : (a-b)*(x+y)+v^2*((-9*(10+(6+16*t)))*x^2-(-9*(10+(-5-16*t)))*y^2)=0 := by
    apply mul_left_cancel₀ (by norm_num : (16:ℤ_[2])≠0)
    unfold x y
    linear_combination h2-h1
  let φ : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod
  have hi1 : φ (i:ℤ_[2])=1 := by
    obtain ⟨j,rfl⟩ := hi
    push_cast [Dyadic.intLiteral]
    simp [map_ofNat,show (2:ZMod 2)=0 by decide]
  have hv := congrArg φ h1
  have hw := congrArg φ hz
  unfold x y at hw
  simp only [map_mul,map_ofNat,map_add,map_one,map_zero,map_pow,map_sub,map_neg,hi1] at hv hw
  exact (show ∀ V T A B : ZMod 2,
    V=(1+16*(-9*(10+(6+16*T)))*V^2)*(1*13+16*A)^2 →
    (A-B)*(1*13+16*A+(1*13+16*B))+V^2*((-9*(10+(6+16*T)))*(1*13+16*A)^2-
      (-9*(10+(-5-16*T)))*(1*13+16*B)^2)=0 → False by decide +kernel) (φ v) (φ t) (φ a) (φ b) hv hw

set_option maxHeartbeats 800000 in
private theorem avoid_later (i : ℕ) (hi : Odd i) (r v a b F G : ℤ_[2])
    (h1 : v=(1+(4*r)^4*F*v^2)*(i*77+128*a)^2)
    (h2 : v=(1+(4*r)^4*G*v^2)*(i*141+128*b)^2) : False := by
  let x := (i:ℤ_[2])*77+128*a
  let y := (i:ℤ_[2])*141+128*b
  have hz : (-(i:ℤ_[2])+2*(a-b))*(109*i+64*(a+b))+
      2*r^4*v^2*(F*x^2-G*y^2)=0 := by
    apply mul_left_cancel₀ (by norm_num : (128:ℤ_[2])≠0)
    unfold x y
    linear_combination h2-h1
  let φ : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod
  have hi1 : φ (i:ℤ_[2])=1 := by
    obtain ⟨j,rfl⟩ := hi
    push_cast [Dyadic.intLiteral]
    simp [map_ofNat,show (2:ZMod 2)=0 by decide]
  have hw := congrArg φ hz
  simp only [map_mul,map_ofNat,map_add,map_zero,map_pow,map_sub,map_neg,hi1,
    show (2:ZMod 2)=0 by decide,show (109:ZMod 2)=1 by decide,show (64:ZMod 2)=0 by decide,
    zero_mul,add_zero,mul_one] at hw
  exact neg_ne_zero.mpr one_ne_zero hw

omit [CharZero K] [DecidableEq K] in
private theorem scaled_identity {B x y : K} (p : (W B).Nonsingular x y)
    {n : ℕ} {u v b : ℤ_[2]} (hp : Param f n (Point.some _ _ p) u)
    (hx : f x ≠ 0) (hv : (f x)⁻¹=((2:ℚ_[2])^n)^2*v) (hb : f B=(b:ℚ_[2])) :
    v=(1+((2:ℤ_[2])^n)^4*b*v^2)*u^2 := by
  obtain ⟨hy,hz,_⟩ := hp
  have hc : f y^2=f x*(f x^2+f B) := by
    simpa only [map_pow,map_mul,map_add,map_zero,zero_mul,add_zero] using
      congrArg f (Kummer.equation.mp p.1)
  have he : (f x)⁻¹=(1+f B*((f x)⁻¹)^2)*(-f x/f y)^2 := by
    field_simp
    linear_combination hc
  rw [hv,hz,hb] at he
  apply PadicInt.coe_inj.mp
  push_cast [Dyadic.intLiteral]
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero n (by norm_num : (2:ℚ_[2]) ≠ 0)))
  linear_combination he

private theorem near_zero (f g : K →+* ℚ_[2]) (β : K) (h : Place f β) (k : Place g β)
    (hf : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2])) (hg : f β+g β=1)
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β))) {x y : K}
    (p : (W (-9*(10+β))).Nonsingular x y) (hfg : f x=g x) :
    Binary.Avoid (Point.some _ _ q) 0 (Point.some _ _ p) 1 := by
  intro n hn i _ hi S he
  rw [zero_add] at he
  obtain ⟨t,ht⟩ := hf
  have bf : f β=((6+16*t:ℤ_[2]):ℚ_[2]) := by push_cast [Dyadic.intLiteral]; exact ht
  have bg : g β=((-5-16*t:ℤ_[2]):ℚ_[2]) := by push_cast [Dyadic.intLiteral]; linear_combination hg-ht
  obtain ⟨a,ha⟩ := h.scaled _ bf q n hn i S
  obtain ⟨b,hb⟩ := k.scaled _ bg q n hn i S
  rw [←he] at ha hb
  obtain ⟨hx,_,v,hv⟩ := h.finite p n hn _ he
  have c1 : f (-9*(10+β))=((-9*(10+(6+16*t)):ℤ_[2]):ℚ_[2]) := by
    rw [map_mul,map_neg,map_ofNat,map_add,map_ofNat,bf]
    push_cast [Dyadic.intLiteral]
    rfl
  have c2 : g (-9*(10+β))=((-9*(10+(-5-16*t)):ℤ_[2]):ℚ_[2]) := by
    rw [map_mul,map_neg,map_ofNat,map_add,map_ofNat,bg]
    push_cast [Dyadic.intLiteral]
    rfl
  have h1 := scaled_identity p ha hx hv c1
  rw [hfg] at hx hv
  have h2 := scaled_identity p hb hx hv c2
  by_cases heq : n=1
  · subst n
    apply avoid_one i hi t v a b
    · simpa only [seed,stepSize,ite_true,pow_one,show (2:ℤ_[2])^4=16 by norm_num] using h1
    · simpa only [seed,stepSize,ite_true,pow_one,show (2:ℤ_[2])^4=16 by norm_num] using h2
  have br : (2:ℤ_[2])^n=4*2^(n-2) := by
    rw [show (4:ℤ_[2])=2^2 by norm_num,←pow_add,Nat.add_sub_of_le (by omega : 2≤n)]
  simp only [seed,stepSize,heq,ite_false,br] at h1 h2
  apply avoid_later i hi (2^(n-2)) v (a+i*(3+8*t)) (b-i*(3+8*t))
    (-9*(10+(6+16*t))) (-9*(10+(-5-16*t)))
  · rw [show (i:ℤ_[2])*77+128*(a+i*(3+8*t))=i*(77+64*(6+16*t))+128*a by ring]
    exact h1
  · rw [show (i:ℤ_[2])*141+128*(b-i*(3+8*t))=i*(77+64*(-5-16*t))+128*b by ring]
    exact h2

private theorem near_mark (f g : K →+* ℚ_[2]) (β : K) (h : Place f β) (k : Place g β)
    (hf : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2])) (hg : f β+g β=1)
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β))) {x y : K}
    (p : (W (-9*(10+β))).Nonsingular x y) (hfg : f x=g x) :
    Binary.Avoid (Point.some _ _ q) (Point.some _ _ q) (Point.some _ _ p) 2 := by
  intro n hn i _ hi S he
  obtain ⟨a,ha⟩ := h.odd_param q n hn i hi S
  obtain ⟨b,hb⟩ := k.odd_param q n hn i hi S
  generalize hd : (2^n:ℕ) • (i • Point.some _ _ q + (256:ℕ) • S) = D at he ha hb
  cases D with
  | zero =>
    change 1+2*a=0 at ha
    exact (odd_unit a).ne_zero ha
  | some X Y r =>
    obtain ⟨hx,hv,v,h1⟩ := h.finite r n (by omega) _ hd.symm
    obtain ⟨_,_,w,h2⟩ := k.finite r n (by omega) _ hd.symm
    apply forbid_add f g β hf hg q p hfg r he n hn hx hv v w a b h1 h2
    · have ht := ha.2.1
      push_cast [Dyadic.intLiteral] at ht
      exact ht
    · have ht := hb.2.1
      push_cast [Dyadic.intLiteral] at ht
      exact ht

private theorem binary_split {G : Type} [AddCommGroup G] {P Q : G} (hd : Binary.Digits P)
    (h : Binary.Deep 1 (Q-P)) : Binary.Deep 2 (Q-P) ∨ Binary.Deep 2 (-Q-P) := by
  obtain ⟨S,hS⟩ := h
  rw [pow_one] at hS
  obtain ⟨T,hT,i,hi,R,hr⟩ := hd S
  rw [hr,smul_add,smul_add,hT,zero_add] at hS
  rcases (by omega : i=0 ∨ i=1) with hi|hi
  · rw [hi,zero_smul,smul_zero,zero_add,←mul_smul] at hS
    exact Or.inl ⟨R,hS⟩
  · rw [hi,one_smul] at hS
    right
    refine ⟨-P-R,?_⟩
    rw [sub_eq_iff_eq_add.mp hS]
    norm_num
    abel

theorem finish (f g : K →+* ℚ_[2]) (β : K) (hb : β^2-β+2=0) (bn : ¬ IsSquare (-9*(10+β)))
    (hf : ∃ u : ℤ_[2], f β=6+16*(u:ℚ_[2])) (hg : f β+g β=1)
    (q : (W (-9*(10+β))).Nonsingular ((3:K)^2) (9*(1-β))) {x y : K}
    (p : (W (-9*(10+β))).Nonsingular x y) (hfg : f x=g x)
    (hd : Binary.Digits (Point.some _ _ q))
    (h0 : Binary.Deep 1 (Point.some _ _ p) ∨
      Binary.Deep 1 (Point.some _ _ p - Point.some _ _ q)) : x=9 := by
  have h : Place f β := ⟨hb,bn,by obtain ⟨u,hu⟩ := hf; exact ⟨u,Or.inl hu⟩⟩
  have k : Place g β := by
    obtain ⟨u,hu⟩ := hf
    refine ⟨hb,bn,-u,Or.inr ?_⟩
    push_cast [Dyadic.intLiteral]
    linear_combination hg-hu
  rcases h0 with hz|hm
  · have hq := Binary.isolate hd h.separated (by decide : 1≤1) (by simpa using hz)
      (near_zero f g β h k hf hg q p hfg)
    rw [Point.zero_def] at hq
    contradiction
  rcases binary_split hd hm with hr|hr
  · have hq := Binary.isolate hd h.separated (by decide : 1≤2) hr
      (near_mark f g β h k hf hg q p hfg)
    rw [Point.some.injEq] at hq
    exact hq.1.trans (by norm_num)
  · rw [Point.neg_some] at hr
    have hq := Binary.isolate hd h.separated (by decide : 1≤2) hr
      (near_mark f g β h k hf hg q _ hfg)
    rw [Point.some.injEq] at hq
    exact hq.1.trans (by norm_num)

end FctCubeSeven.C6.Formal

/-!
Rational points on the sixth quartic of Poonen, Schaefer and Stoll.
The last two octics are eliminated by dyadic separation on the two
elliptic curves over the quadratic field.
-/
namespace FctCubeSeven.C6

private theorem exclude_three (L : Type) [Field L] [CharZero L] [DecidableEq L]
    [Algebra Order7 L] [IsFractionRing Order7 L]
    (t Y : ℚ) (ht : t≠0) (ht' : t^4≠1)
    (he : Y^2=(3^2*t^4)^2-21*(3^2*t^4)+112) : False := by
  let β := algebraMap Order7 L QuadraticAlgebra.omega
  have hb : β^2-β+2=0 := by
    have h : (QuadraticAlgebra.omega:Order7)^2-QuadraticAlgebra.omega+2=0 := by decide +kernel
    simpa only [map_add,map_sub,map_pow,map_ofNat,map_zero] using congrArg (algebraMap Order7 L) h
  obtain ⟨f,g,hf,hg⟩ := embeddings (L:=L)
  obtain ⟨hx,hsq,y,hy⟩ := three_point L t Y ht he
  obtain ⟨q,p,hd,h0⟩ := three_digits L β rfl _ _ hx hsq hy
  have h : (3*(t:L))^2=9 := Formal.finish f g β hb (nonsquare_three L) hf hg q p
    (by rw [map_pow,map_pow,map_mul,map_mul,map_ofNat,map_ofNat,map_ratCast,map_ratCast]) hd h0
  have hh : (3*t)^2=9 := by exact_mod_cast h
  apply ht'
  linear_combination (t^2+1)*hh/9

theorem no_octic : ¬ Exceptional := by
  classical
  let _ : IsDomain Order7 := domain
  rintro ⟨α,t,Y,rfl|rfl,ht,hh,he⟩
  · exact exclude_three (FractionRing Order7) t Y ht (hh rfl) he
  · exact no_six t Y ht he

theorem complete {x y z : ℚ} (hn : x≠0 ∨ y≠0 ∨ z≠0) (hf : Quartic 5 x y z=0) :
    KnownPoint 5 x y z := by
  rcases sixth_fibres hn hf with h|h
  · exact h
  obtain ⟨u,v,w,_,hu,hv,hh⟩ := open_six.mpr h
  obtain ⟨a,b,c,d,_,ha,hb,_,hp,he,_⟩ := integral_twist (Or.inl hu) hh
  apply (no_octic (descent hp he ?_ ?_)).elim
  · intro h
    apply hu
    rw [ha,h]
    simp
  · intro h
    apply hv
    rw [ha,hb,←mul_add,←Int.cast_add,h]
    simp

end FctCubeSeven.C6
