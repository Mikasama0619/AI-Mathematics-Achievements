import Conjectures.Goldbach.FctCube7.ReductionArithmetic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.FctCube7.Pack0027
import Conjectures.Goldbach.FctCube7.KleinMore8
import Conjectures.Goldbach.FctCube7.Pack0029

section

/-!
The first jets of the cyclic cubic and the three tangents at two.
Multiplication by the complementary power of the uniformizer reduces
all divisibility checks to integer coefficient reductions modulo
eight or sixteen. The computation is over the octic algebra only.
-/
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic FctCubeSeven.C5.Octic.Row KleinTensor
variable {R : Type} [CommRing R]

def pi (t : R) := t^2+t+1
def eta (t : R) := t^7+5*t^6+8*t^5+20*t^4+8*t^3-37*t^2+17*t+62
def root (t u : R) := pi t^2*(t+pi t*u)

theorem ram {t : R} (h : Octic.Rel t) : pi t^4 = 2*eta t := by
  unfold Octic.Rel at h
  unfold pi eta
  linear_combination h

private def E : Row := ⟨1,1,1,0,0,0,0,0⟩

private def e (n : ℕ) : Row :=
  Nat.rec (scalar 1) (fun _ y => prod E y) n

private def base0 := prod point (e 2)
private def step0 := e 3

private def moved (x : Tri) : Tri :=
  ⟨ad x.a (ad (prod x.b base0) (prod x.c (prod base0 base0))),
    prod step0 (ad x.b (prod (scalar 2) (prod x.c base0))),
    prod x.c (prod step0 step0)⟩

private def shifted : Tri :=
  let y := moved record5.A
  ⟨sub y.a (prod (prod base0 base0) base0),
   sub y.b (prod (scalar 3) (prod (prod base0 base0) step0)),
   sub y.c (prod (scalar 3) (prod (prod step0 step0) base0))⟩

private def times (a : Row) (x : Tri) : Tri :=
  ⟨prod a x.a,prod a x.b,prod a x.c⟩

private def diff (x y : Tri) : Tri := ⟨sub x.a y.a,sub x.b y.b,sub x.c y.c⟩

private def factor (n d : ℕ) := prod (scalar (2^n)) (e d)

private def check (n k : ℕ) (x : Row) :=
  exactEq (rem (prod (e (4-k)) x) (2^(n+1))) (scalar 0)

private def test (n d m : ℕ) (x y : Tri) :=
  let a := diff x (times (factor n d) y)
  check n (d+m) a.a && check n (d+m) a.b && check n (d+m) a.c

private theorem val_ad (t : R) (x y : Row) : value t (ad x y)=value t x+value t y := by
  simp only [ad,value,Int.cast_add]
  ring

private theorem val_e {t : R} (h : Octic.Rel t) (n : ℕ) : value t (e n)=pi t^n := by
  induction n with
  | zero => rw [show e 0=scalar 1 from rfl,value_scalar,Int.cast_one,pow_zero]
  | succ n ih =>
    have hE : value t E=pi t := by simp [value,E,pi];ring
    rw [show e (n+1)=prod E (e n) from rfl,value_prod h,hE,ih,pow_succ']

private theorem val_moved {t : R} (h : Octic.Rel t) (u : R) (x : Tri) :
    Tri.value t u (moved x)=Tri.value t (root t u) x := by
  simp only [moved,Tri.value,val_ad,value_prod h,base0,step0,val_e h,value_point,
    value_scalar,Int.cast_ofNat,root]
  ring

private theorem val_shift {t : R} (h : Octic.Rel t) (u : R) :
    Tri.value t u shifted=Tri.value t (root t u) record5.A-root t u^3+pi t^9*u^3 := by
  rw [← val_moved h]
  simp only [shifted,Tri.value,value_sub,value_prod h,base0,step0,val_e h,value_point,
    value_scalar,Int.cast_ofNat,root]
  ring

private theorem val_times {t : R} (h : Octic.Rel t) (u : R) (a : Row) (x : Tri) :
    Tri.value t u (times a x)=value t a*Tri.value t u x := by
  simp only [times,Tri.value,value_prod h]
  ring

private theorem val_plus (t u : R) (x y : Tri) :
    Tri.value t u (x.plus y) = Tri.value t u x + Tri.value t u y := by
  simp only [Tri.value,Tri.plus,val_ad]
  ring

private theorem val_diff (t u : R) (x y : Tri) :
    Tri.value t u (diff x y) = Tri.value t u x - Tri.value t u y := by
  simp only [Tri.value,diff,value_sub]
  ring

section
variable [IsDomain R] {t : R} (ht : Octic.Rel t) (hn : pi t≠0) (he : IsUnit (eta t))
include ht hn he

private theorem check_ok {n k : ℕ} {x : Row} (hk : k≤4) (h : check n k x=true) :
    (2:R)^n * pi t^k ∣ value t x := by
  have hw : (2:R)^(n+1) ∣ pi t^(4-k)*value t x := by
    have hh := value_quot t (2^(n+1)) (prod (e (4-k)) x)
    have ho : rem (prod (e (4-k)) x) (2^(n+1)) = scalar 0 := matched h
    rw [ho,value_scalar,Int.cast_zero,zero_add,Nat.cast_pow,Nat.cast_ofNat,
      value_prod ht,val_e ht] at hh
    exact ⟨_,hh⟩
  apply (mul_dvd_mul_iff_left (pow_ne_zero (4-k) hn)).mp
  apply dvd_trans _ hw
  rw [mul_left_comm,←pow_add,Nat.sub_add_cancel hk,ram ht,pow_succ]
  exact mul_dvd_mul_left _ (he.mul_right_dvd.mpr dvd_rfl)

private theorem test_ok {n d m : ℕ} {x y : Tri} (hk : d+m≤4)
    (h : test n d m x y=true) (u : R) :
    ∃ v : R, Tri.value t u x=2^n*pi t^d*v ∧ pi t^m∣v-Tri.value t u y := by
  let a := diff x (times (factor n d) y)
  have hc : check n (d+m) a.a=true ∧ check n (d+m) a.b=true ∧ check n (d+m) a.c=true := by
    simpa only [test,a,Bool.and_eq_true,and_assoc] using h
  have hdv : (2:R)^n*pi t^(d+m)∣Tri.value t u a :=
    dvd_add (dvd_add (check_ok ht hn he hk hc.1)
      (dvd_mul_of_dvd_left (check_ok ht hn he hk hc.2.1) _))
      (dvd_mul_of_dvd_left (check_ok ht hn he hk hc.2.2) _)
  rw [show a=diff x (times (factor n d) y) from rfl,val_diff,val_times ht,factor,
    value_prod ht,value_scalar,Int.cast_pow,Int.cast_ofNat,val_e ht,pow_add] at hdv
  obtain ⟨w,hw⟩ := hdv
  refine ⟨Tri.value t u y+pi t^m*w,?_,w,by ring⟩
  linear_combination hw

private theorem higher (x y : Row) (h : check 2 2 (sub x (prod (e 9) y))=true) :
    ∃ v : R, value t x=pi t^9*v ∧ pi t∣v-value t y := by
  have h' := check_ok ht hn he (by decide : 2 ≤ 4) h
  rw [value_sub,value_prod ht,val_e ht] at h'
  have hd : pi t^10∣(2:R)^2*pi t^2 := by
    rw [show pi t^10=(pi t^4)^2*pi t^2 by ring,ram ht,mul_pow]
    exact mul_dvd_mul_right ((he.pow 2).mul_right_dvd.mpr dvd_rfl) _
  obtain ⟨w,hw⟩ := hd.trans h'
  refine ⟨value t y+pi t*w,?_,w,by ring⟩
  linear_combination hw

theorem normalize_cubic :
    ∃ a b c : R, pi t∣a-t ∧ pi t∣b-1 ∧ pi t∣c-1 ∧
      ∀ u : R, u^3=a+b*u+c*u^2 → root t u^3=Tri.value t (root t u) record5.A := by
  obtain ⟨a,ha,da⟩ := higher ht hn he shifted.a point (by decide +kernel)
  obtain ⟨b,hb,db⟩ := higher ht hn he shifted.b (scalar 1) (by decide +kernel)
  obtain ⟨c,hc,dc⟩ := higher ht hn he shifted.c (scalar 1) (by decide +kernel)
  rw [value_point] at da
  rw [value_scalar,Int.cast_one] at db dc
  refine ⟨a,b,c,da,db,dc,fun u hu => ?_⟩
  have hv := val_shift ht u
  rw [Tri.value,ha,hb,hc,hu] at hv
  linear_combination hv
end

private def coeff : Fin 3 → Tri := ![record5.a,record5.b,record5.c]
private def row : Fin 3 → Form1 Tri := ![record5.u,record5.v,record5.w]
private def scalar1 := scalar 1
private def scalar0 := scalar 0
private def variable1 := ad scalar1 point
private def baseVector : Fin 3 → Row := ![scalar1,variable1,point]
private def sumVector : Fin 3 → Row := ![point,scalar1,variable1]
private def linear (a : Row) : Tri := ⟨a,a,scalar0⟩
private def xVector (i : Fin 3) : Tri :=
  ⟨ad point (prod E (![scalar0,point,variable1] i)), prod E (baseVector i), scalar0⟩
private def rowSum (i : Fin 3) := ((row i).m100.plus (row i).m010).plus (row i).m001

private theorem certificate : ∀ i : Fin 3,
    test 2 0 1 (moved (coeff i)) (linear (baseVector i))=true ∧
    test 3 2 2 (moved (row i).m100) (xVector i)=true ∧
    test 3 0 2 (moved (row i).m010) (Tri.base scalar1)=true ∧
    test 3 0 2 (moved (row i).m001) (Tri.base scalar1)=true ∧
    test 3 2 1 (moved (rowSum i)) (linear (sumVector i))=true := by
  decide +kernel

def bvec (t : R) : Fin 3 → R := ![1,1+t,t]
def svec (t : R) : Fin 3 → R := ![t,1,1+t]
def xvec (t u : R) (i : Fin 3) := t+pi t*(![0,t,1+t] i+bvec t i*u)

private theorem base_value (t : R) (i : Fin 3) :
    value t (baseVector i)=bvec t i ∧ value t (sumVector i)=svec t i ∧
    value t (![scalar0,point,variable1] i)=![0,t,1+t] i := by
  fin_cases i <;> simp [baseVector,bvec,sumVector,svec,scalar1,scalar0,variable1,
    val_ad,value_point,value_scalar]

private theorem x_value {t : R} (ht : Octic.Rel t) (u : R) (i : Fin 3) :
    Tri.value t u (xVector i) = xvec t u i := by
  have hE : value t E=pi t := by simp [value,E,pi];ring
  rw [xVector,Tri.value,val_ad,value_point,value_prod ht,hE,(base_value t i).2.2,
    value_prod ht,hE,(base_value t i).1,scalar0,value_scalar,Int.cast_zero,xvec]
  ring

private theorem linear_value (t u : R) (a : Row) :
    Tri.value t u (linear a)=(1+u)*value t a := by
  simp only [Tri.value,linear,scalar0,value_scalar,Int.cast_zero]
  ring

def abc (t r : R) : Fin 3 → R :=
  ![Tri.value t r record5.a,Tri.value t r record5.b,Tri.value t r record5.c]

structure Entries (t u : R) where
  a : Fin 3 → R
  x : Fin 3 → R
  y : Fin 3 → R
  z : Fin 3 → R
  s : Fin 3 → R
  ha : ∀ i, abc t (root t u) i=4*a i
  hx : ∀ i, record5.model t (root t u) i 0=8*pi t^2*x i
  hy : ∀ i, record5.model t (root t u) i 1=8*y i
  hz : ∀ i, record5.model t (root t u) i 2=8*z i
  hs : ∀ i, record5.model t (root t u) i 0+record5.model t (root t u) i 1+
    record5.model t (root t u) i 2=8*pi t^2*s i
  da : ∀ i, pi t∣a i-(1+u)*bvec t i
  dx : ∀ i, pi t^2∣x i-xvec t u i
  dy : ∀ i, pi t^2∣y i-1
  dz : ∀ i, pi t^2∣z i-1
  ds : ∀ i, pi t∣s i-(1+u)*svec t i

set_option maxHeartbeats 1100000 in
theorem normalized [IsDomain R] {t : R} (ht : Octic.Rel t) (hn : pi t≠0) (he : IsUnit (eta t))
    (u : R) : Nonempty (Entries t u) := by
  choose a ha da using fun i => test_ok ht hn he (by decide : 0+1≤4) (certificate i).1 u
  choose x hx dx using fun i => test_ok ht hn he (by decide : 2+2≤4) (certificate i).2.1 u
  choose y hy dy using fun i => test_ok ht hn he (by decide : 0+2≤4) (certificate i).2.2.1 u
  choose z hz dz using fun i => test_ok ht hn he (by decide : 0+2≤4) (certificate i).2.2.2.1 u
  choose s hs ds using fun i => test_ok ht hn he (by decide : 2+1≤4) (certificate i).2.2.2.2 u
  simp only [val_moved ht,pow_zero,mul_one,show (2:R)^2=4 by norm_num,
    show (2:R)^3=8 by norm_num] at ha hx hy hz hs
  simp only [x_value ht] at dx
  simp only [Tri.value_base,scalar1,value_scalar,Int.cast_one] at dy dz
  simp only [pow_one,linear_value,fun i => (base_value t i).1,
    fun i => (base_value t i).2.1] at da ds
  simp only [rowSum,val_plus] at hs
  refine ⟨a,x,y,z,s,?_,?_,?_,?_,?_,da,dx,dy,dz,ds⟩
  · intro i;fin_cases i
    · exact ha 0
    · exact ha 1
    · exact ha 2
  · intro i;fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
  · intro i;fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 2
  · intro i;fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
  · intro i;fin_cases i
    · exact hs 0
    · exact hs 1
    · exact hs 2

end FctCubeSeven.C5.First

/-!
Choose a cubic root, a seventh root of unity and the row scalings in
the valuation ring itself. Their residue values also determine the
first order differences of the normalized marks.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic KleinTensor IsLocalRing

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (V : ValuationSubring k)
    [CharP (ResidueField V) 2]

omit [CharZero k] [IsAlgClosed k] in
theorem residue_two : (2:ResidueField V)=0 := by simpa using CharP.cast_eq_zero (ResidueField V) 2

omit [CharZero k] [IsAlgClosed k] [CharP (ResidueField V) 2] in
theorem res_congr {t a b : V} (ht : residue V t=0) (hh : t∣a-b) :
    residue V a=residue V b := by
  have hd := map_dvd (residue V) hh
  rwa [map_sub,ht,zero_dvd_iff,sub_eq_zero] at hd

omit [CharZero k] [IsAlgClosed k] in
theorem res_pi {t : V} (ht : Octic.Rel t) : residue V (pi t)=0 := by
  have hs := congrArg (residue V) (ram ht)
  rw [map_pow,map_mul,map_ofNat,residue_two,zero_mul] at hs
  exact eq_zero_of_pow_eq_zero hs

omit [CharZero k] [IsAlgClosed k] [CharP (ResidueField V) 2] in
theorem res_square {t : V} (ht : residue V (pi t)=0) :
    residue V t^2+residue V t+1=0 := by simpa only [pi,map_add,map_pow,map_one] using ht

omit [CharZero k] [IsAlgClosed k] [CharP (ResidueField V) 2] in
theorem res_cube {t : V} (ht : residue V (pi t)=0) : residue V t^3=1 := by
  linear_combination (residue V t-1)*res_square V ht

omit [CharZero k] [IsAlgClosed k] [CharP (ResidueField V) 2] in
theorem res_nonzero {t : V} (ht : residue V (pi t)=0) : residue V t≠0 := by
  intro hh
  have he := res_cube V ht
  simp [hh] at he

omit [CharZero k] [IsAlgClosed k] in
theorem sum_eq {t : V} (ht : residue V (pi t)=0) : 1+residue V t=residue V t^2 := by
  linear_combination res_square V ht-(residue V t)^2*residue_two V

omit [CharZero k] [IsAlgClosed k] in
theorem eta_unit {t : V} (ht : residue V (pi t)=0) : IsUnit (eta t) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  have h : eta t=t+(t^5+4*t^4+3*t^3+13*t^2-8*t-42)*pi t + 2*(52+33*t) := by
    unfold eta pi
    ring
  rw [h,map_add,map_add,map_mul,ht,mul_zero,add_zero,map_mul,map_ofNat,residue_two,
    zero_mul,add_zero]
  exact res_nonzero V ht

omit [IsAlgClosed k] in
theorem pi_ne {t : V} (ht : Octic.Rel t) : pi t≠0 := by
  have hh := (eta_unit V (res_pi V ht)).ne_zero
  intro h
  have he := ram ht
  rw [h,zero_pow (by decide : (4:ℕ)≠0)] at he
  exact mul_ne_zero (by norm_num) hh he.symm

omit [CharZero k] [CharP (ResidueField V) 2] in
open Polynomial in
theorem cubic_root (a b c : V) : ∃ u : V, u^3=a+b*u+c*u^2 := by
  let f : V[X] := X^3-C c*X^2-C b*X-C a
  have hm : f.Monic := by dsimp [f];monicity!
  let ι := algebraMap V k
  have hd : (f.map ι).natDegree=3 := by
    rw [natDegree_map_eq_of_injective (show Function.Injective ι from IsFractionRing.injective V k)]
    dsimp [f]
    compute_degree!
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (f.map ι)
    (degree_ne_of_natDegree_ne (by rw [hd];decide))
  have h : aeval u f=0 := by rw [aeval_def,←eval_map]; exact hu
  have hi : IsIntegral V u := ⟨f,hm,h⟩
  obtain ⟨v,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  simp only [f,map_sub,map_mul,map_pow,aeval_X,aeval_C] at h
  refine ⟨v,IsFractionRing.injective V k ?_⟩
  rw [map_pow,map_add,map_add,map_mul,map_mul,map_pow]
  linear_combination h

structure Layer (t u : V) : Prop where
  rel : Octic.Rel t
  cubic : root t u^3=Tri.value t (root t u) record5.A
  red : residue V u^3+residue V u^2+residue V u+residue V t=0

theorem lift_cubic {t : V} (ht : Octic.Rel t) : ∃ u : V, Layer V t u := by
  have hp := res_pi V ht
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := normalize_cubic ht (pi_ne V ht) (eta_unit V hp)
  obtain ⟨u,hu⟩ := cubic_root V a b c
  refine ⟨u,ht,h u hu,?_⟩
  have hh := congrArg (residue V) hu
  rw [map_pow,map_add,map_add,map_mul,map_mul,map_pow,res_congr V hp ha,
    res_congr V hp hb,res_congr V hp hc,map_one] at hh
  linear_combination hh+(residue V u^2+residue V u+residue V t)*residue_two V

omit [CharZero k] [IsAlgClosed k] in
theorem Layer.unit {t u : V} (h : Layer V t u) : 1+residue V u≠0 := by
  intro hc
  have hv : residue V u=1 := by linear_combination hc-residue_two V
  have ht := h.red
  rw [hv] at ht
  have hh : residue V t=1 := by linear_combination ht-2*residue_two V
  have he := res_square V (res_pi V h.rel)
  rw [hh] at he
  exact one_ne_zero (show (1:ResidueField V)=0 by linear_combination he-residue_two V)

omit [CharZero k] [IsAlgClosed k] [CharP (ResidueField V) 2] in
private theorem integral_seven {x : k} (c : V) (h : x^7=(c:k)) :
    ∃ y : V, (y : k)=x := by
  have hi : IsIntegral V (x^7) := by
    rw [h]
    exact isIntegral_algebraMap
  exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<7) hi

omit [CharZero k] [IsAlgClosed k] in
private theorem seven_reduces {z : V} (hz : IsPrimitiveRoot z 7) :
    IsPrimitiveRoot (residue V z) 7 ∧
    (residue V z^3+residue V z+1=0 ∨ residue V z^3+residue V z^2+1=0) := by
  have he : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one (by decide : 1<7)))
    linear_combination hz.pow_eq_one
  have h := congrArg (residue V) he
  simp only [map_add,map_one,map_pow,map_zero] at h
  constructor
  · apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
    · apply (Polynomial.mem_nthRootsFinset (by decide : 0<7) _).mpr
      rw [←map_pow,hz.pow_eq_one,map_one]
    · intro h1
      rw [h1] at h
      exact one_ne_zero (show (1:ResidueField V)=0 by linear_combination h-3*residue_two V)
  · apply mul_eq_zero.mp
    linear_combination h+residue V z^3*residue_two V

theorem selected_seven : ∃ z : V, IsPrimitiveRoot (z:k) 7 ∧
    IsPrimitiveRoot (residue V z) 7 ∧ residue V z^3+residue V z+1=0 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 7
  obtain ⟨z,hz⟩ := integral_seven V 1 (x:=ζ) (by simpa using hζ.pow_eq_one)
  have hv : IsPrimitiveRoot z 7 :=
    IsPrimitiveRoot.of_map_of_injective
      (show IsPrimitiveRoot (algebraMap V k z) 7 by rw [ValuationSubring.algebraMap_apply,hz];exact hζ)
      (IsFractionRing.injective V k)
  obtain ⟨hr,h|h⟩ := seven_reduces V hv
  · exact ⟨z,hz.symm ▸ hζ,hr,h⟩
  have hi : IsPrimitiveRoot (z^6) 7 := hv.pow_of_coprime 6 (by decide)
  have h' : (residue V z)^6 * residue V z=1 := by rw [←pow_succ,hr.pow_eq_one]
  refine ⟨z^6, hi.map_of_injective (IsFractionRing.injective V k),
    (seven_reduces V hi).1,?_⟩
  rw [map_pow]
  let d := residue V z
  have hd : d ≠ 0 := hr.ne_zero (by decide)
  apply mul_right_cancel₀ (pow_ne_zero 3 hd)
  change ((d^6)^3+d^6+1)*d^3=0*d^3
  rw [add_mul,add_mul,←mul_pow,show d^6*d^3=(d^6*d)*d^2 by ring]
  rw [show d^6*d=1 from h']
  change d^3+d^2+1=0 at h
  linear_combination h

omit [CharZero k] [CharP (ResidueField V) 2] in
theorem choose_seventh {z : V} (hz : IsPrimitiveRoot (residue V z) 7) (hz' : z^7=1)
    (b : V) {d : ResidueField V} (hd : d≠0) (he : d^7=residue V b) :
    ∃ w : V, w^7=b ∧ residue V w=d := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (b:k) (by decide : 0<7)
  obtain ⟨y,hy⟩ := integral_seven V b hx
  have h : y^7=b := by
    apply IsFractionRing.injective V k
    rw [map_pow,ValuationSubring.algebraMap_apply,hy]
    exact hx
  have h' : (residue V y)^7=d^7 := by rw [←map_pow,h,he]
  have hn := pow_ne_zero 7 hd
  have hne : residue V y≠0 := by
    intro hu
    rw [hu,zero_pow (by decide : (7:ℕ)≠0)] at h'
    exact hn h'.symm
  obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one
    (show (d/residue V y)^7=1 by rw [div_pow,h',div_self hn])
  refine ⟨z^j*y,?_,?_⟩
  · rw [mul_pow,←pow_mul,mul_comm j, pow_mul,hz',one_pow,h,one_mul]
  · rw [map_mul,map_pow,hj,div_mul_cancel₀ _ hne]

end FctCubeSeven.C5.First

/-!
The congruences here are modulo the actual octic uniformizer, not
just modulo the maximal ideal of a larger valuation ring.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic KleinTensor IsLocalRing

variable {R : Type} [CommRing R]

def fraction (a b : R) (h : IsUnit b) : R := a*(↑h.unit⁻¹:R)

theorem fraction_mul (a b : R) (h : IsUnit b) : fraction a b h*b=a := by
  rw [fraction,mul_assoc]
  exact congrArg (a*·) (h.val_inv_mul) |>.trans (mul_one a)

theorem fraction_unit {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    IsUnit (fraction a b hb) := ha.mul (isUnit_iff_exists_inv.mpr ⟨b,hb.val_inv_mul⟩)

theorem cancel_unit {a b c : R} (hc : IsUnit c) (h : a*c=b*c) : a=b :=
  hc.mul_left_inj.mp h

theorem cancel_dvd {a b c : R} (hc : IsUnit c) (h : a∣b*c) : a∣b := hc.dvd_mul_right.mp h

abbrev Trunc (t : R) := R ⧸ Ideal.span ({pi t} : Set R)
def cut (t : R) : R →+* Trunc t := Ideal.Quotient.mk _

theorem cut_eq {t a b : R} : cut t a=cut t b ↔ pi t∣a-b := by
  rw [← sub_eq_zero, ← map_sub,cut,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem cut_pi (t : R) : cut t (pi t)=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

theorem cut_two {t : R} (ht : Octic.Rel t) (he : IsUnit (eta t)) :
    (2:Trunc t)=0 := by
  have h : pi t ∣ 2*eta t := by rw [←ram ht];exact dvd_pow_self _ (by decide : (4:ℕ)≠0)
  have h' : cut t (2:R)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (he.dvd_mul_right.mp h))
  rwa [map_ofNat] at h'

theorem cut_cube (t : R) : (cut t t)^3=1 := by
  have h := cut_pi t
  change cut t (t^2+t+1)=0 at h
  rw [map_add,map_add,map_pow,map_one] at h
  linear_combination (cut t t-1)*h

theorem cut_sum {t : R} (ht : Octic.Rel t) (he : IsUnit (eta t)) :
    1+cut t t=(cut t t)^2 := by
  have h := cut_pi t
  change cut t (t^2+t+1)=0 at h
  rw [map_add,map_add,map_pow,map_one] at h
  linear_combination h-(cut t t)^2*(cut_two ht he)

theorem cut_power (t : R) : (cut t t)^7=cut t t := by
  calc
    _ = ((cut t t)^3)^2*cut t t := by ring
    _ = _ := by rw [cut_cube];ring

variable {k : Type} [Field k] (V : ValuationSubring k)
  [CharP (ResidueField V) 2] {t u : V}

theorem Layer.etaUnit (h : Layer V t u) : IsUnit (eta t) := eta_unit V (res_pi V h.rel)

theorem Layer.coeff (h : Layer V t u) (e : Entries t u) :
    IsUnit (e.a 0) ∧ IsUnit (e.a 1) ∧ IsUnit (e.a 2) := by
  have h0 := res_pi V h.rel
  have ht := res_nonzero V h0
  have hu := h.unit V
  have he (i : Fin 3) : residue V (e.a i)=(1+residue V u)*residue V (bvec t i) := by
    rw [res_congr V h0 (e.da i),map_mul,map_add,map_one]
  simp only [←residue_ne_zero_iff_isUnit,he,bvec,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,map_add,map_one]
  rw [sum_eq V h0]
  exact ⟨mul_ne_zero hu one_ne_zero,mul_ne_zero hu (pow_ne_zero _ ht),mul_ne_zero hu ht⟩

theorem Layer.coeff_cut (h : Layer V t u) (e : Entries t u) :
    cut t (e.a 1)=cut t (e.a 0)*(cut t t)^2 ∧
      cut t (e.a 2)=cut t (e.a 0)*cut t t := by
  have ha := fun i => cut_eq.mpr (e.da i)
  rw [ha,ha,ha]
  change cut t ((1+u)*(1+t))=cut t ((1+u)*1)*(cut t t)^2 ∧
    cut t ((1+u)*t)=cut t ((1+u)*1)*cut t t
  simp only [mul_one,map_mul,map_add,map_one,cut_sum h.rel (h.etaUnit V),and_self]

def secant (x y : R) :=
  x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6

theorem promote {x y : V} (hy : IsUnit y) (hr : residue V x=residue V y)
    (ht : cut t (x^7)=cut t (y^7)) : cut t x=cut t y := by
  have hu : IsUnit (secant x y) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hv : residue V (secant x y)=(residue V y)^6 := by
      simp only [secant,map_add,map_mul,map_pow,hr]
      linear_combination 3*(residue V y)^6*residue_two V
    rw [hv]
    exact pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr hy)
  apply cut_eq.mpr
  apply hu.dvd_mul_right.mp
  rw [show (x-y)*secant x y=x^7-y^7 by unfold secant;ring]
  exact cut_eq.mp ht

structure Scale (t u : V) (e : Entries t u) where
  l : V
  b : V
  hl : IsUnit l
  hb : IsUnit b
  e1 : l^7*(e.a 0^2*e.a 2)=e.a 1^3
  e2 : b*(e.a 0*l^2)=e.a 1
  cl : cut t l=(cut t t)^2
  cb : cut t b=cut t t

theorem choose_scale [IsAlgClosed k] (h : Layer V t u) (e : Entries t u)
    (ζ : V) (hz : IsPrimitiveRoot (residue V ζ) 7) (hz' : ζ^7=1) :
    Nonempty (Scale V t u e) := by
  obtain ⟨ha,hb,hc⟩ := h.coeff V e
  obtain ⟨ha1,ha2⟩ := h.coeff_cut V e
  have ht : IsUnit t := (residue_ne_zero_iff_isUnit _).mp (res_nonzero V (res_pi V h.rel))
  have hu := (ha.pow 2).mul hc
  let d := fraction (e.a 1^3) (e.a 0^2*e.a 2) hu
  have hd : d*(e.a 0^2*e.a 2) = e.a 1^3 := fraction_mul _ _ _
  have he : cut t d = ((cut t t)^7)^2 := by
    apply cancel_unit (hu.map (cut t))
    rw [←map_mul,hd,map_pow,map_mul,map_pow,ha1,ha2]
    rw [cut_power]
    linear_combination (cut t (e.a 0))^3*(cut t t)^3*(cut_cube t)
  have he' : cut t d = cut t ((t^2)^7) := by
    rw [map_pow,map_pow,←pow_mul,mul_comm (2:ℕ),pow_mul]
    exact he
  have hn : (residue V (t^2))^7=residue V d := by
    rw [←map_pow]
    exact (res_congr V (res_pi V h.rel) (cut_eq.mp he')).symm
  obtain ⟨l,hl,h0⟩ := choose_seventh V hz hz' d
    ((residue_ne_zero_iff_isUnit _).mpr (ht.pow 2)) hn
  have hlu : IsUnit l := (residue_ne_zero_iff_isUnit _).mp
    (h0.trans_ne ((residue_ne_zero_iff_isUnit _).mpr (ht.pow 2)))
  have cl := promote V (t:=t) (ht.pow 2) h0 (by rw [hl,he'])
  rw [map_pow] at cl
  have hh := ha.mul (hlu.pow 2)
  let b := fraction (e.a 1) (e.a 0*l^2) hh
  have hh' : b*(e.a 0*l^2)=e.a 1 := fraction_mul _ _ _
  refine ⟨l,b,hlu,fraction_unit hb hh,by rw [hl,hd],hh',cl,?_⟩
  apply cancel_unit (hh.map (cut t))
  rw [←map_mul,hh',ha1,map_mul,map_pow,cl]
  linear_combination -(cut t (e.a 0))*(cut t t)^2*(cut_cube t)

end FctCubeSeven.C5.First

/-!
First order on the three axis marks. Working modulo the square
of the octic parameter distinguishes the first mark from the
remaining two even after passing to an algebraically closed field.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic KleinTensor IsLocalRing

structure Screen (R : Type) where
  y : R
  z : R

variable {R : Type} [CommRing R]

def Small (t : R) (q : Screen R) : Prop := cut t q.y=(cut t t)^2 ∧ cut t q.z=cut t t
def Big (t : R) (q : Screen R) : Prop := cut t q.y=cut t t ∧ cut t q.z=(cut t t)^2
def Diff (t d : R) (q r : Screen R) : Prop :=
  pi t^2∣q.y-r.y-pi t*d ∧ pi t^2∣q.z-r.z-pi t*d
def slope (t u : R) := t^2*(1+u)

private theorem low {t x y : R} (h : pi t^2∣x-y) : cut t x=cut t y :=
  cut_eq.mpr ((dvd_pow_self _ (by decide : 0<2).ne').trans h)

private theorem ratio_near {t a b c d l : R} (ha : IsUnit a) (hc : IsUnit c)
    (hd : pi t^2∣a-c) (he : pi t^2∣b-d) :
    pi t^2∣fraction (l*b) a ha-fraction (l*d) c hc := by
  apply cancel_dvd (ha.mul hc)
  let x := fraction (l*b) a ha
  let y := fraction (l*d) c hc
  have hx : x*a=l*b := fraction_mul _ _ _
  have hy : y*c=l*d := fraction_mul _ _ _
  have h : (x-y)*(a*c)=l*c*(b-d)-l*d*(a-c) := by
    linear_combination c*hx-a*hy
  rw [h]
  exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hd _)

private theorem flat {t a b l : R} (ha : IsUnit a)
    (h0 : pi t^2∣a-1) (h1 : pi t^2∣b-1) :
    pi t^2∣fraction (l*b) a ha-l := by
  apply cancel_dvd ha
  rw [sub_mul,fraction_mul,←mul_sub]
  exact dvd_mul_of_dvd_right (by simpa using dvd_sub h1 h0) _

private theorem jet {t a b l d r s : R} (ha : IsUnit a)
    (h0 : pi t^2∣a-(t+pi t*r)) (h1 : pi t^2∣b-(t+pi t*s))
    (hc : cut t (l*(r-s))=cut t (d*a)) :
    pi t^2∣l-fraction (l*b) a ha-pi t*d := by
  apply cancel_dvd ha
  have hh : pi t^2∣pi t*(l*(r-s)-d*a) :=
    by rw [pow_two];exact mul_dvd_mul_left _ (cut_eq.mp hc)
  have hg := dvd_mul_of_dvd_right (dvd_sub h0 h1) l
  rw [sub_mul,sub_mul,fraction_mul]
  convert dvd_add hg hh using 1
  ring

private theorem combine {t a b c d : R} (h : pi t^2∣a-b) (g : pi t^2∣b-c-pi t*d) :
    pi t^2∣a-c-pi t*d := by
  convert dvd_add h g using 1
  ring

variable {k : Type} [Field k] (V : ValuationSubring k) {t u : V} {e : Entries t u}

def Matches (q : Screen V) (X : Fin 3 → k) : Prop :=
  X 0≠0 ∧ X 1=(q.y:k)*X 0 ∧ X 2=(q.z:k)*X 0

def Scale.display (s : Scale V t u e) (v : Fin 3 → V) (h : IsUnit (v 0)) : Screen V :=
  ⟨fraction (s.l*v 1) (v 0) h, fraction (s.b*v 2) (v 0) h⟩

theorem Scale.compare (s : Scale V t u e) (v w : Fin 3 → V)
    (hv : IsUnit (v 0)) (hw : IsUnit (w 0)) (hh : ∀ i, pi t^2∣v i-w i) :
    Diff t 0 (s.display V v hv) (s.display V w hw) := by
  unfold Diff
  rw [mul_zero,sub_zero,sub_zero]
  exact ⟨ratio_near hv hw (hh 0) (hh 1),ratio_near hv hw (hh 0) (hh 2)⟩

theorem Scale.cut_display (s : Scale V t u e) (v : Fin 3 → V) (h : IsUnit (v 0))
    (x y : Trunc t) (ha : cut t (v 1)=x*cut t (v 0))
    (hb : cut t (v 2)=y*cut t (v 0)) :
    cut t (s.display V v h).y=(cut t t)^2*x ∧
    cut t (s.display V v h).z=cut t t*y := by
  constructor
  · apply cancel_unit (h.map (cut t))
    rw [←map_mul]
    unfold Scale.display
    dsimp only
    rw [fraction_mul,map_mul,s.cl,ha,mul_assoc]
  · apply cancel_unit (h.map (cut t))
    rw [←map_mul]
    unfold Scale.display
    dsimp only
    rw [fraction_mul,map_mul,s.cb,hb,mul_assoc]

theorem axis_x (e : Entries t u) (i : Fin 3) : cut t (e.x i)=cut t t := by
  rw [low (e.dx i),xvec,map_add,map_mul,cut_pi,zero_mul,add_zero]

theorem Scale.flat_axes (s : Scale V t u e) (v : Fin 3 → V)
    (hv : IsUnit (v 0)) (hh : ∀ i, pi t^2∣v i-1) :
    Small t (s.display V v hv) := by
  have he (i : Fin 3) : cut t (v i)=1 := by rw [low (hh i),map_one]
  simpa only [Small,mul_one] using s.cut_display V v hv 1 1
    (by rw [he,he,mul_one]) (by rw [he,he,mul_one])

variable [CharP (ResidueField V) 2]

theorem first_units (h : Layer V t u) (e : Entries t u) :
    IsUnit (e.x 0) ∧ IsUnit (e.y 0) ∧ IsUnit (e.z 0) ∧ IsUnit (e.s 0) := by
  have hl := res_pi V h.rel
  have h2 : residue V (pi t^2)=0 := by rw [map_pow,hl];ring
  have ht := res_nonzero V hl
  refine ⟨(residue_ne_zero_iff_isUnit _).mp ?_, (residue_ne_zero_iff_isUnit _).mp ?_,
    (residue_ne_zero_iff_isUnit _).mp ?_, (residue_ne_zero_iff_isUnit _).mp ?_⟩
  · rw [res_congr V hl (cut_eq.mp (axis_x V e 0))]
    exact ht
  · rw [res_congr V h2 (e.dy 0),map_one]
    exact one_ne_zero
  · rw [res_congr V h2 (e.dz 0),map_one]
    exact one_ne_zero
  · rw [res_congr V hl (e.ds 0),map_mul,map_add,map_one]
    exact mul_ne_zero (h.unit V) ht

theorem Scale.last_axis (s : Scale V t u e) (h : Layer V t u) (hs : IsUnit (e.s 0)) :
    Big t (s.display V e.s hs) := by
  have h0 : cut t (e.s 0)=cut t ((1+u)*t) := cut_eq.mpr (e.ds 0)
  have h1 : cut t (e.s 1)=cut t ((1+u)*1) := cut_eq.mpr (e.ds 1)
  have h2 : cut t (e.s 2)=cut t ((1+u)*(1+t)) := cut_eq.mpr (e.ds 2)
  have h3 := cut_cube t
  have ht := cut_sum h.rel (h.etaUnit V)
  have H := s.cut_display V e.s hs ((cut t t)^2) (cut t t)
    (by rw [h1,h0,mul_one,map_mul]; linear_combination -(cut t (1+u))*h3)
    (by rw [h2,h0,map_mul,map_mul,map_add,map_add,map_one,ht];ring)
  unfold Big
  rw [H.1,H.2]
  constructor
  · linear_combination cut t t*h3
  · ring

theorem Scale.first_difference (s : Scale V t u e) (h : Layer V t u)
    (hx : IsUnit (e.x 0)) (v : Fin 3 → V) (hv : IsUnit (v 0))
    (hh : ∀ i, pi t^2∣v i-1) :
    Diff t (slope t u) (s.display V v hv) (s.display V e.x hx) := by
  have h2 := cut_two h.rel (h.etaUnit V)
  have h1 : pi t^2∣e.x 0-(t+pi t*u) := by
    simpa [xvec,bvec] using e.dx 0
  have hl : pi t^2∣e.x 1-(t+pi t*(t+(1+t)*u)) := by
    simpa [xvec,bvec] using e.dx 1
  have hb : pi t^2∣e.x 2-(t+pi t*(1+t+t*u)) := by
    simpa [xvec,bvec] using e.dx 2
  constructor
  · apply combine (flat hv (hh 0) (hh 1) (l:=s.l))
    apply jet hx h1 hl
    simp only [slope,map_mul,map_sub,map_add,map_one,map_pow,s.cl,axis_x V]
    linear_combination -((cut t t)^3*(1+cut t u))*h2
  · apply combine (flat hv (hh 0) (hh 2) (l:=s.b))
    apply jet hx h1 hb
    simp only [slope,map_mul,map_sub,map_add,map_one,map_pow,s.cb,axis_x V]
    linear_combination -(cut t t)*(1+cut t u)*(cut_sum h.rel (h.etaUnit V)) +
      (cut t t*cut t u-(cut t t)^3*(1+cut t u))*h2

end FctCubeSeven.C5.First

/-!
Choose the diagonal factors of the marked Klein transformation
compatibly with the two successive integral jets.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic KleinTensor IsLocalRing Matrix FctCubeSeven.Octic.Flex

variable {k : Type} [Field k] (V : ValuationSubring k) {t u : V} {e : Entries t u}

def Scale.frame (s : Scale V t u e) (f : k) : Matrix (Fin 3) (Fin 3) k :=
  diagonal ![f,f*(s.l:k),f*(s.b:k)] * record5.model (t:k) ((root t u:V):k)

private theorem incl_tri (t r : V) (a : Tri) :
    ((Tri.value t r a:V):k)=Tri.value (t:k) (r:k) a := by
  change algebraMap V k (Tri.value t r a)=_
  simp only [Tri.value,Row.value_map,map_add,map_mul,map_pow,ValuationSubring.algebraMap_apply]

private theorem incl_model (t r : V) :
    (record5.model t r).map (algebraMap V k)=record5.model (t:k) (r:k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Entry.model,rows,line,incl_tri]

private theorem ratio {A B C l b : V} (ha : A≠0) (hl : l≠0)
    (h1 : l^7*(A^2*C)=B^3) (h2 : b*(A*l^2)=B) :
    b^3*A=C*l := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 6 hl))
  rw [←h2] at h1
  linear_combination -h1

variable [CharP (ResidueField V) 2]

theorem Scale.real [CharZero k] [IsAlgClosed k] (s : Scale V t u e)
    (h : Layer V t u) : ∃ f:k, f≠0 ∧ record5.Represents (t:k) (s.frame V f) := by
  let R := ((root t u:V):k)
  let d : k := record5.W
  have hd : d≠0 := Int.cast_ne_zero.mpr record5_ok.nz.1
  have ht : (t:k)^8=Row.value (t:k) record5.T := record5_root (h.rel.map (algebraMap V k))
  have hr : R^3=Tri.value (t:k) R record5.A := by
    simpa only [map_pow,incl_tri,ValuationSubring.algebraMap_apply] using
      congrArg (algebraMap V k) h.cubic
  let a := Tri.value (t:k) R record5.a
  let b := Tri.value (t:k) R record5.b
  let c := Tri.value (t:k) R record5.c
  let B := record5.model (t:k) R
  have hl : (record5.h:k)*(a*b*c*B.det^2*coords (B *ᵥ KleinTensor.embed record5.p)^2)=
      d^15*Row.value (t:k) record5.L := record5_ok.label ht hr
  have hk := mul_ne_zero (pow_ne_zero 15 hd) (record5_ok.label_ne ht)
  rw [←hl] at hk
  have h0 : a≠0 ∧ b≠0 ∧ c≠0 ∧ B.det≠0 := by
    refine ⟨fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_⟩ <;> simp [hx]
  obtain ⟨ha,hb,hc,hB⟩ := h0
  have hl0 : (s.l:k)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective V k)).mpr s.hl.ne_zero
  have e1 : (s.b:k)*(a*(s.l:k)^2)=b := by
    have H : s.b*(Tri.value t (root t u) record5.a*s.l^2)=Tri.value t (root t u) record5.b := by
      change s.b*(abc t (root t u) 0*s.l^2)=abc t (root t u) 1
      rw [e.ha,e.ha]
      linear_combination 4*s.e2
    simpa only [map_mul,map_pow,incl_tri,ValuationSubring.algebraMap_apply] using
      congrArg (algebraMap V k) H
  have e2 : (s.b:k)^3*a=c*(s.l:k) := by
    have H : s.b^3*Tri.value t (root t u) record5.a=Tri.value t (root t u) record5.c*s.l := by
      change s.b^3*abc t (root t u) 0=abc t (root t u) 2*s.l
      rw [e.ha,e.ha]
      linear_combination 4 * ratio V (h.coeff V e).1.ne_zero s.hl.ne_zero s.e1 s.e2
    simpa only [map_mul,map_pow,incl_tri,ValuationSubring.algebraMap_apply] using
      congrArg (algebraMap V k) H
  obtain ⟨f,hf⟩ := IsAlgClosed.exists_pow_nat_eq (a/d^5/(s.l:k)) (by decide : 0<(4:ℕ))
  have hf0 : f≠0 := fun hz => (div_ne_zero (div_ne_zero ha (pow_ne_zero _ hd)) hl0)
    (by rw [←hf,hz];norm_num)
  refine ⟨f,hf0,Entry.create record5_ok ht hr hB ha hb hc ?_ ?_ ?_⟩
  · change f^3*(f*(s.l:k))=a/d^5
    convert (eq_div_iff hl0).mp hf using 1
    ring
  · change (f*(s.l:k))^3*(f*(s.b:k))=b/d^5
    rw [mul_pow,show f^3*(s.l:k)^3*(f*(s.b:k))=f^4*(s.l:k)^3*(s.b:k) by ring,hf,←e1]
    field_simp
  · change (f*(s.b:k))^3*f=c/d^5
    rw [mul_pow,show f^3*(s.b:k)^3*f=f^4*(s.b:k)^3 by ring,hf]
    field_simp
    linear_combination e2

omit [CharP (ResidueField V) 2] in
theorem matches_frame (s : Scale V t u e) {f : k} (hf : f≠0)
    (v X : Fin 3 → V) (hv : IsUnit (v 0)) {d : V} (hd : d≠0)
    (h : ∀ i, (record5.model t (root t u) *ᵥ X) i=d*v i) :
    Matches V (s.display V v hv) (s.frame V f *ᵥ (fun i => (X i:k))) := by
  have h0 (i : Fin 3) :
      (record5.model (t:k) ((root t u:V):k) *ᵥ (fun j => (X j:k))) i=
        (d:k)*(v i:k) := by
    rw [←incl_model]
    simpa only [mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
      ValuationSubring.algebraMap_apply] using congrArg (algebraMap V k) (h i)
  have hv' : (v 0:k)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective V k)).mpr hv.ne_zero
  have hd' : (d:k)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective V k)).mpr hd
  have hr (x y : V) : ((fraction (x*y) (v 0) hv:V):k)*(v 0:k)=(x:k)*(y:k) := by
    simpa only [map_mul,ValuationSubring.algebraMap_apply] using
      congrArg (algebraMap V k) (fraction_mul (x*y) (v 0) hv)
  rw [Scale.frame,←mulVec_mulVec]
  unfold Matches
  simp only [mulVec_diagonal,h0]
  change f*((d:k)*(v 0:k))≠0 ∧ (f*(s.l:k))*((d:k)*(v 1:k))=
    ((fraction (s.l*v 1) (v 0) hv:V):k)*(f*((d:k)*(v 0:k))) ∧
    (f*(s.b:k))*((d:k)*(v 2:k))=((fraction (s.b*v 2) (v 0) hv:V):k)*(f*((d:k)*(v 0:k)))
  refine ⟨mul_ne_zero hf (mul_ne_zero hd' hv'),?_,?_⟩
  · linear_combination -(f*(d:k)) * hr s.l (v 1)
  · linear_combination -(f*(d:k)) * hr s.b (v 2)

theorem Scale.close [CharZero k] (s : Scale V t u e) (h : Layer V t u)
    {f : k} (hf : f≠0) (x y z b : V) (v : Fin 3 → V)
    (hb : (b=0 ∧ v=e.x) ∨ (b=1 ∧ v=e.s))
    (hx : (2:V)∣x-1) (hy : (2:V)∣y-b) (hz : (2:V)∣z-b) (hv : IsUnit (v 0)) :
    ∃ q : Screen V, Matches V q (s.frame V f *ᵥ ![(x:k),(y:k),(z:k)]) ∧
      Diff t 0 q (s.display V v hv) := by
  have hp : pi t^4 ∣ (2:V) := cancel_dvd (h.etaUnit V) (by rw [←ram h.rel])
  obtain ⟨a,ha⟩ := hp.trans hx
  obtain ⟨c,hc⟩ := hp.trans hy
  obtain ⟨d,hd⟩ := hp.trans hz
  let w := fun i => v i+pi t^2*(pi t^2*e.x i*a+e.y i*c+e.z i*d)
  have hw (i) : pi t^2∣w i-v i := by
    unfold w
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hw0 : IsUnit (w 0) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [res_congr V (res_pi V h.rel)
      ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans (hw 0))]
    exact (residue_ne_zero_iff_isUnit _).mpr hv
  refine ⟨s.display V w hw0,?_,s.compare V w v hw0 hv hw⟩
  have hp0 : 8*pi t^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (pi_ne V h.rel))
  have eq (i : Fin 3) :
      (record5.model t (root t u) *ᵥ ![x,y,z]) i=8*pi t^2*w i := by
    simp [mulVec,dotProduct,Fin.sum_univ_three,e.hx,e.hy,e.hz,w]
    rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hc,sub_eq_iff_eq_add.mp hd]
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · ring
    · have hs := e.hs i
      rw [e.hx,e.hy,e.hz] at hs
      linear_combination hs
  have M := matches_frame V s hf w ![x,y,z] hw0 hp0 eq
  rw [show (fun i => (![x,y,z] i:k))=![(x:k),(y:k),(z:k)] by
    funext i;fin_cases i <;> rfl] at M
  exact M

end FctCubeSeven.C5.First

/-!
The four marked axes of the fifth Klein twist, with the allowed
dyadic class of a primitive point compared to the matching axis.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open FctCubeSeven.C5.Octic KleinTensor IsLocalRing Matrix

variable {k : Type} [Field k] (V : ValuationSubring k)

theorem root_in_ring {t:k} (ht : Octic.Rel t) : ∃ x : V, (x:k)=t ∧ Octic.Rel x := by
  have hi : IsIntegral V t := ⟨poly V,monic V,(poly_root t).mpr ht⟩
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨x,hx,?_⟩
  unfold Octic.Rel
  apply IsFractionRing.injective V k
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,hx,map_zero]
  exact ht

structure Configuration (t : V) where
  u : V
  layer : Layer V t u
  ζ : V
  primitive : IsPrimitiveRoot (ζ:k) 7
  primResidue : IsPrimitiveRoot (residue V ζ) 7
  reduction : residue V ζ^3+residue V ζ+1=0
  N : Matrix (Fin 3) (Fin 3) k
  model : record5.Represents (t:k) N
  Q0 : Screen V
  Q1 : Screen V
  Q2 : Screen V
  Q3 : Screen V
  mat0 : Matches V Q0 (N *ᵥ ![1,0,0])
  mat1 : Matches V Q1 (N *ᵥ ![0,1,0])
  mat2 : Matches V Q2 (N *ᵥ ![0,0,1])
  mat3 : Matches V Q3 (N *ᵥ ![1,1,1])
  small0 : Small t Q0
  small1 : Small t Q1
  small2 : Small t Q2
  big : Big t Q3
  diff1 : Diff t (slope t u) Q1 Q0
  diff2 : Diff t (slope t u) Q2 Q0
  close : ∀ x y z : ℤ, (x:ZMod 2)=1 → (y:ZMod 2)=(z:ZMod 2) →
    ∃ q : Screen V, Matches V q (N *ᵥ ![(x:k),(y:k),(z:k)]) ∧
      Diff t 0 q (if (y:ZMod 2)=0 then Q0 else Q3)

private theorem parity (x : ℤ) (h : (x:ZMod 2)=0) : (2:V)∣(x:V) := by
  have hh : (2:ℤ)∣x := (CharP.intCast_eq_zero_iff (ZMod 2) 2 x).mp h
  simpa using map_dvd (Int.castRingHom V) hh

private theorem odd (x : ℤ) (h : (x:ZMod 2)=1) : (2:V)∣(x:V)-1 := by
  simpa using parity V (x-1) (by simp [h])

variable [CharP (ResidueField V) 2] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 1000000 in
theorem configuration (t : V) (ht : Octic.Rel t) : Nonempty (Configuration V t) := by
  obtain ⟨u,h⟩ := lift_cubic V ht
  have hp := pi_ne V ht
  obtain ⟨e⟩ := normalized ht hp (h.etaUnit V) u
  obtain ⟨ζ,hζ,hr,hz⟩ := selected_seven V
  have hz7 : ζ^7=1 := by
    apply IsFractionRing.injective V k
    rw [map_pow,map_one]
    exact hζ.pow_eq_one
  obtain ⟨s⟩ := choose_scale V h e ζ hr hz7
  obtain ⟨f,hf,hN⟩ := s.real V h
  obtain ⟨hx,hy,hz',hs⟩ := first_units V h e
  have hd : 8*pi t^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hp)
  refine ⟨u,h,ζ,hζ,hr,hz,_,hN,s.display V e.x hx,s.display V e.y hy,s.display V e.z hz',
    s.display V e.s hs,?_,?_,?_,?_,?_,s.flat_axes V _ hy e.dy,s.flat_axes V _ hz' e.dz,
    s.last_axis V h hs,s.first_difference V h hx _ hy e.dy,
    s.first_difference V h hx _ hz' e.dz,?_⟩
  · have hh := matches_frame V s hf e.x ![1,0,0] hx hd
      (fun j => by simp [mulVec,dotProduct,Fin.sum_univ_three,e.hx])
    rw [show (fun j => ((![1,0,0] j:V):k))=![1,0,0] by
      funext j; fin_cases j <;> simp] at hh
    exact hh
  · have hh := matches_frame V s hf e.y ![0,1,0] hy (by norm_num : (8:V)≠0)
      (fun j => by simp [mulVec,dotProduct,Fin.sum_univ_three,e.hy])
    rw [show (fun j => ((![0,1,0] j:V):k))=![0,1,0] by
      funext j; fin_cases j <;> simp] at hh
    exact hh
  · have hh := matches_frame V s hf e.z ![0,0,1] hz' (by norm_num : (8:V)≠0)
      (fun j => by simp [mulVec,dotProduct,Fin.sum_univ_three,e.hz])
    rw [show (fun j => ((![0,0,1] j:V):k))=![0,0,1] by
      funext j; fin_cases j <;> simp] at hh
    exact hh
  · have hh := matches_frame V s hf e.s ![1,1,1] hs hd
      (fun j => by simp [mulVec,dotProduct,Fin.sum_univ_three,e.hs])
    rw [show (fun j => ((![1,1,1] j:V):k))=![1,1,1] by
      funext j; fin_cases j <;> simp] at hh
    exact hh
  · simpa only [Small,mul_one] using s.cut_display V e.x hx 1 1
      (by rw [axis_x V,axis_x V,one_mul]) (by rw [axis_x V,axis_x V,one_mul])
  · intro x y z hX hY
    have ox := odd V x hX
    by_cases hb : (y:ZMod 2)=0
    · rw [ite_eq_left hb]
      have hu := s.close V h hf x y z 0 e.x (Or.inl ⟨rfl,rfl⟩) ox
        (by simpa using parity V y hb) (by simpa using parity V z (hY.symm.trans hb)) hx
      simpa only [←ValuationSubring.algebraMap_apply,map_intCast] using hu
    · rw [ite_eq_right hb]
      have hy1 : (y:ZMod 2)=1 :=
        (by decide : ∀ a:ZMod 2, a≠0 → a=1) _ hb
      have hu := s.close V h hf x y z 1 e.s (Or.inr ⟨rfl,rfl⟩) ox
        (odd V y hy1) (odd V z (hY.symm.trans hy1)) hs
      simpa only [←ValuationSubring.algebraMap_apply,map_intCast] using hu

end FctCubeSeven.C5.First

/-!
The diagonal action and the coordinates on the minimal quotient.
Cancelling the denominator in the valuation ring preserves the
first derivative even if the octic parameter is not a uniformizer
of the ambient field.
-/
noncomputable section
namespace FctCubeSeven.C5.First
open IsLocalRing

variable {R:Type} [CommRing R]

def lead (a y z:R) := a^6*y+a^3*y^2*z+a^5*z^2
def trail (a y z:R) := a^2*y^2+a*y*z^2+a^4*z
def topX (a y z:R) := y*z-lead a y z
def topY (a y z:R) := trail a y z-lead a y z
def errorX (a t x y z:R) :=
  y+z-a^6-a^3*(2*y*z+y^2)-2*a^5*z-x*(y+z)-a*(a+t)*y*z

def Coord (a:R) (q:Screen R) (x y:R) : Prop :=
  x*(q.y*q.z)=topX a q.y q.z ∧ y*(q.y*q.z)=topY a q.y q.z

private theorem small_num {a t:R} (h2:(2:R)=0) (ht:t^2+t+1=0) (ha:a^3+a+1=0) :
    topX a (t^2) t=t*(t^2*t) ∧ topY a (t^2) t=(t+1)*(t^2*t) ∧
    errorX a t t (t^2) t=0 := by
  unfold topX topY lead trail errorX
  refine ⟨?_,?_,?_⟩
  · linear_combination
      (-a^6 - a^5 - a^3*t^3 + a^3*t^2 - a^3 - t^2 + 2*t - 1)*ht +
      (a^3*t + a^3 + a^2*t + a^2 - a*t - a - t - 1)*ha +
      (a*t + a + 1)*h2
  · linear_combination
      (-a^6 - a^5 - a^3*t^3 + a^3*t^2 - a^3 + a^2*t^2 - a^2*t + a*t^2 - a*t - t^2 + 1)*ht +
      (a^3*t + a^3 + a^2*t + a^2 - a - t - 1)*ha +
      (a*t + a)*h2
  · linear_combination
      (-a^3*t^2 - a^3*t + 2*a^3 - a^2*t + a^2 - a*t^2 + a*t - t + 1)*ht +
      (-a^3 - 2*a^2*t + a + t - 1)*ha +
      (a^2*t - a^2 - a*t)*h2

private theorem big_num {a t:R} (h2:(2:R)=0) (ht:t^2+t+1=0) (ha:a^3+a+1=0) :
    topX a t (t^2)=(t+1)*(t*t^2) ∧ topY a t (t^2)=t*(t*t^2) := by
  unfold topX topY lead trail
  constructor
  · linear_combination
      (-a^5*t^2 + a^5*t - a^3*t^2 + a^3*t - t^2 + t)*ht +
      (-a^3*t - a^2*t + a*t + t)*ha +
      (-a*t - t)*h2
  · linear_combination
      (-a^5*t^2 + a^5*t + a^4 - a^3*t^2 + a^3*t + a^2 + a*t^3 - a*t^2 + a - t^2 + t)*ht +
      (-a^3*t - a^2*t - a + t)*ha +
      (-a*t - t)*h2

private theorem shift_num {a t x y z n d:R} (h2:n^2=0)
    (he : n*errorX a t x y z=0) (h : x*(y*z)=topX a y z) :
    topX a (y+n*d) (z+n*d)=(x+n*(d*a*(a+t)))*((y+n*d)*(z+n*d)) := by
  unfold errorX at he
  unfold topX lead at h ⊢
  linear_combination -h + d*he +
    (-a^5*d^2 - a^3*d^3*n - 2*a^3*d^2*y - a^3*d^2*z - a^2*d^3*n - a^2*d^2*y - a^2*d^2*z - a*d^3*n*t - a*d^2*t*y - a*d^2*t*z - d^2*x + d^2)*h2

theorem small_coord {a t x y:R} {q:Screen R} (hs:Small t q) (h:Coord a q x y)
    (h2:(2:Trunc t)=0) (ha:cut t a^3+cut t a+1=0) :
    cut t x=cut t t ∧ cut t y=cut t t+1 ∧ pi t∣errorX a t x q.y q.z := by
  have ht : cut t t^2+cut t t+1=0 := by
    simpa only [pi,map_add,map_pow,map_one] using cut_pi t
  obtain ⟨hx,hy,he⟩ := small_num h2 ht ha
  have hq : cut t t^2*cut t t=1 := by rw [←pow_succ,cut_cube]
  have hk := congrArg (cut t) h.1
  have hl := congrArg (cut t) h.2
  simp only [topX,topY,lead,trail,map_sub,map_add,map_mul,map_pow,hs.1,hs.2] at hk hl
  simp only [topX,topY,lead,trail] at hx hy
  rw [hx,hq,mul_one,mul_one] at hk
  rw [hy,hq,mul_one,mul_one] at hl
  refine ⟨hk,hl,?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change cut t (errorX a t x q.y q.z)=0
  simpa only [errorX,map_sub,map_add,map_mul,map_pow,map_ofNat,hs.1,hs.2,hk] using he

theorem big_coord {a t x y:R} {q:Screen R} (hs:Big t q) (h:Coord a q x y)
    (h2:(2:Trunc t)=0) (ha:cut t a^3+cut t a+1=0) :
    cut t x=cut t t+1 ∧ cut t y=cut t t := by
  have ht : cut t t^2+cut t t+1=0 := by
    simpa only [pi,map_add,map_pow,map_one] using cut_pi t
  obtain ⟨hx,hy⟩ := big_num h2 ht ha
  have hq : cut t t*cut t t^2=1 := by rw [←pow_succ',cut_cube]
  have hk := congrArg (cut t) h.1
  have hl := congrArg (cut t) h.2
  simp only [topX,topY,lead,trail,map_sub,map_add,map_mul,map_pow,hs.1,hs.2] at hk hl
  simp only [topX,topY,lead,trail] at hx hy
  rw [hx,hq,mul_one,mul_one] at hk
  rw [hy,hq,mul_one,mul_one] at hl
  exact ⟨hk,hl⟩

abbrev Jet (t:R) := R ⧸ Ideal.span ({pi t^2}:Set R)
def jetMap (t:R) : R →+* Jet t := Ideal.Quotient.mk _

theorem jet_eq {t x y:R} : jetMap t x=jetMap t y ↔ pi t^2∣x-y := by
  rw [jetMap,Ideal.Quotient.eq,Ideal.mem_span_singleton]

theorem jet_coord {a t x y b c d:R} {q r:Screen R} (hu:IsUnit (q.y*q.z))
    (hq:Coord a q x y) (hr:Coord a r b c) (h:Diff t d q r)
    (he:pi t∣errorX a t b r.y r.z) :
    pi t^2∣x-b-pi t*(d*a*(a+t)) := by
  let f := jetMap t
  have h2 : f (pi t)^2=0 := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hy : f q.y=f r.y+f (pi t)*f d := by
    rw [←map_mul,←map_add,show f=jetMap t from rfl,jet_eq,←sub_sub]
    exact h.1
  have hz : f q.z=f r.z+f (pi t)*f d := by
    rw [←map_mul,←map_add,show f=jetMap t from rfl,jet_eq,←sub_sub]
    exact h.2
  have H : f (pi t)*errorX (f a) (f t) (f b) (f r.y) (f r.z)=0 := by
    obtain ⟨w,hw⟩ := he
    have H' := congrArg f hw
    simp only [errorX,map_add,map_sub,map_mul,map_pow,map_ofNat] at H'
    unfold errorX
    rw [H',←mul_assoc,←pow_two,h2,zero_mul]
  have H1 := congrArg f hr.1
  have H2 := congrArg f hq.1
  simp only [topX,lead,map_sub,map_add,map_mul,map_pow] at H1 H2
  have ha := shift_num (d:=f d) h2 H H1
  rw [sub_sub,←jet_eq]
  apply cancel_unit (hu.map f)
  change f x * f (q.y*q.z) = f (b+pi t*(d*a*(a+t))) * f (q.y*q.z)
  simp only [map_mul,map_add,hy,hz] at H2 ⊢
  exact H2.trans ha


theorem near_coord {a t x y b c:R} {q r:Screen R} (hu:IsUnit (q.y*q.z))
    (hq:Coord a q x y) (hr:Coord a r b c) (h:Diff t 0 q r) :
    pi t^2∣x-b ∧ pi t^2∣y-c := by
  have hy : jetMap t q.y=jetMap t r.y := jet_eq.mpr (by simpa using h.1)
  have hz : jetMap t q.z=jetMap t r.z := jet_eq.mpr (by simpa using h.2)
  have h1 := congrArg (jetMap t) hq.1
  have h2 := congrArg (jetMap t) hq.2
  have h3 := congrArg (jetMap t) hr.1
  have h4 := congrArg (jetMap t) hr.2
  simp only [topX,topY,lead,trail,map_sub,map_add,map_mul,map_pow,hy,hz] at h1 h2 h3 h4
  constructor
  · apply jet_eq.mp
    apply cancel_unit (hu.map (jetMap t))
    rw [map_mul,hy,hz,h1,h3]
  · apply jet_eq.mp
    apply cancel_unit (hu.map (jetMap t))
    rw [map_mul,hy,hz,h2,h4]

variable {k:Type} [Field k] (V:ValuationSubring k) [CharP (ResidueField V) 2]
  {t:V} (g : Configuration V t)

omit [CharP (ResidueField V) 2] in
theorem Configuration.seven :
    g.ζ^7=1 := by
  apply IsFractionRing.injective V k
  rw [map_pow,map_one]
  exact g.primitive.pow_eq_one

theorem Configuration.cut_seven :
    cut t g.ζ^3+cut t g.ζ+1=0 := by
  have hq : g.ζ^6+g.ζ^5+g.ζ^4+g.ζ^3+g.ζ^2+g.ζ+1=0 := by
    have hu : g.ζ≠1 := fun h => g.primResidue.ne_one (by decide)
      (by rw [h,map_one])
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
    linear_combination g.seven V
  have h : IsUnit (g.ζ^3+g.ζ^2+1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp only [map_pow,map_add,map_one]
    intro hf
    have hh : residue V g.ζ*(residue V g.ζ-1)=0 := by
      linear_combination hf-g.reduction
    exact sub_ne_zero.mpr (g.primResidue.ne_one (by decide))
      ((mul_eq_zero.mp hh).resolve_left (g.primResidue.ne_zero (by decide)))
  have hd : pi t∣(2:V) := by
    apply cancel_dvd (g.layer.etaUnit V)
    rw [←ram g.layer.rel]
    exact dvd_pow_self _ (by decide : (4:ℕ)≠0)
  have hc : pi t∣g.ζ^3+g.ζ+1 := by
    apply cancel_dvd h
    rw [show (g.ζ^3+g.ζ+1)*(g.ζ^3+g.ζ^2+1)=2*g.ζ^3 by linear_combination hq]
    exact dvd_mul_of_dvd_left hd _
  have hh : cut t (g.ζ^3+g.ζ+1)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  rwa [map_add,map_add,map_one,map_pow] at hh

def Configuration.kappa := slope t g.u*g.ζ*(g.ζ+t)

theorem Configuration.kappa_unit : IsUnit (g.kappa V) := by
  have ht := res_pi V g.layer.rel
  have hn := res_nonzero V ht
  have hz := g.primResidue.ne_zero (by decide)
  have eq : residue V g.ζ+residue V t≠0 := by
    intro h
    have he : residue V g.ζ=residue V t := by
      linear_combination h-residue V t*residue_two V
    have hs := g.reduction
    rw [he,res_cube V ht] at hs
    exact hn (by linear_combination hs-residue_two V)
  apply (residue_ne_zero_iff_isUnit _).mp
  simp only [Configuration.kappa,slope,map_mul,map_pow,map_add,map_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (g.layer.unit V)) hz) eq

theorem pair_unit {q:Screen V} (ht:Octic.Rel t) (hs:Small t q ∨ Big t q) :
    IsUnit (q.y*q.z) := by
  have hp := res_pi V ht
  have hu : cut t (q.y*q.z)=1 := by
    rcases hs with h|h
    · rw [map_mul,h.1,h.2,←pow_succ,cut_cube]
    · rw [map_mul,h.1,h.2,←pow_succ',cut_cube]
  apply (residue_ne_zero_iff_isUnit _).mp
  have hh : cut t (q.y*q.z)=cut t 1 := hu.trans (map_one _).symm
  rw [res_congr V hp (cut_eq.mp hh),map_one]
  exact one_ne_zero

end FctCubeSeven.C5.First

end
end
end
end
end
end
end

section

/-! Paired global and dyadic models for C8. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C8Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record8.Represents t N
  localRep : record8.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record8.Linked 7 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record8.Linked 7 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c8_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 1))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C8Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record8.T := by
    rw [show record8.T=Smooth.original 1 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record8_registered.paired record8_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record8_registered)
    hN.unit record8.anchor (hN.above record8_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record8_registered)
      hL.unit record8.anchor (hL.above record8_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C8Pair.global_action (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record8_registered record8_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C8Pair.local_action (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record8_registered record8_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C8Pair.restrict [IsAlgClosure ℚ k] (m:C8Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record8.anchor
    (m.globalRep.above record8_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end

section

/-!
A relation involving four rational points and an origin.  The
coordinates used at all auxiliary primes are the same signed word
of points, so the resulting congruences concern the very same four
integers.
-/
namespace FctCubeSeven.C5.Realization
open Matrix NumberField FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

section
variable {K k L : Type} [Field K] [NumberField K]
    [Field k] [CharZero k] [IsAlgClosure ℚ k]
    [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    [IsUltrametricDist L] {θ : 𝓞 K} {ζ : k}

set_option maxHeartbeats 1600000 in
theorem rank_witness (hθ : Octic.Rel θ) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K))
    (hd : P.dim=8) (hz : IsPrimitiveRoot ζ 7) (φ : k →ₐ[ℚ] L) :
    ∃ (N : Pull.M k) (σ : (K →ₐ[ℚ] k) ≃ Idx), Geometry θ ζ N σ ∧
      ∃ s : ∀ g : Gal(k/ℚ), Motion ζ g (Passport.move N g),
        Finite ((globalGroup s) ⧸ (nsmulAddMonoidHom (α:=globalGroup s) 2).range) ∧
        Nat.card (ModN (globalGroup s) 2)≤8 := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  have hz' := hz.map_of_injective φ.injective
  obtain ⟨N,σ,τ,hg,hl,hc⟩ := simultaneous hθ P hp hd hz φ
  let s := fun g : Gal(k/ℚ) => Classical.choice (hg.has_motion hz g)
  let t := fun g : Gal(L/ℚ_[2]) => Classical.choice (hl.has_motion hz' (restrictionQ g))
  have hv : Above (N.map φ *ᵥ Pull.incl record5.anchor) (97336/81:L) := by
    rw [anchor_eq]
    exact hl.base
  have hor : ∀ i l, ∃ g, (t g).label i=l :=
    single_orbit (τ:=τ) (p:=fun g => (t g).label) hθ P hp hd
      (fun g => hl.local_action hz' g (t g))
  obtain ⟨hf,ha⟩ := KleinTangent.Deep.local_index hz' hl.base_ok.2 _ hv t hor
    (localGroup t) (fun _ => Iff.rfl)
  exact ⟨N,σ,hg,s,hg.control hl hc hz hθ P hp hd s t hf ha⟩

end

theorem primitive_relation {R : Prop}
    (o p A B C : V0)
    (hs : ∀ v : V0, v=o ∨ v=p ∨ v=A ∨ v=B ∨ v=C →
      Two.F (v 0) (v 1) (v 2)=0 ∧ v≠0)
    (use_relation : ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k],
      ∀ (ζ : k) (N : Pull.M k), IsPrimitiveRoot ζ 7 → Pull.Compatible 4 N 1 → N.det≠0 →
        Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k) →
        ∀ m x y z:ℤ, ¬(2∣m ∧ 2∣x ∧ 2∣y ∧ 2∣z) → ¬(7∣m ∧ 7∣x ∧ 7∣y ∧ 7∣z) →
          periods ζ (push (fun Q=>N *ᵥ Pull.incl Q) (marks o p A B C m x y z))=0 → R) : R := by
  apply Octic.with_field
  intro K _ _ θ hθ P hp hd
  apply with_dyadic
  intro k _ _ _ L _ _ _ _ _ ζ hz φ
  obtain ⟨N,σ,hg,s,hfin,h8⟩ := rank_witness hθ P hp hd hz φ
  obtain ⟨m,x,y,z,h₂,h₇,h⟩ := hg.primitive_marks hz hθ P hp s hfin h8 o p A B C hs
  refine use_relation ζ N hz hg.base_ok.1 hg.base_ok.2 ?_ m x y z h₂ h₇ h
  rw [anchor_eq]
  exact hg.base

end
end FctCubeSeven.C5.Realization

end
