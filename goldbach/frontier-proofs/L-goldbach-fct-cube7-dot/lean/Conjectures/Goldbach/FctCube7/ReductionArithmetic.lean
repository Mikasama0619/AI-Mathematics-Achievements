import Conjectures.Goldbach.FctCube7.C5Row
import Conjectures.Goldbach.FctCube7.ReductionDescent
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Conjectures.Goldbach.FctCube7.OcticKlein
import Conjectures.Goldbach.FctCube7.C5Global
import Conjectures.Goldbach.FctCube7.KleinPush
import Conjectures.Goldbach.FctCube7.KleinChartLimit

/-!
The octic and a cyclic cubic above it give a small coefficient
algebra for checking factorizations on Klein twists. No
irreducibility of the cubic extension is needed. All the identities
are first checked over integers, then transported to any chosen
embedding and any root of the cubic.
-/

namespace FctCubeSeven.KleinTensor

open C5.Octic

structure Ops (α : Type) where
  plus : α → α → α
  times : α → α → α
  negative : α → α
  scalar : ℤ → α
  check : α → α → Bool

variable {α k : Type} [CommRing k]

structure Sound (o : Ops α) (f : α → k) : Prop where
  plus : ∀ a b, f (o.plus a b)=f a+f b
  times : ∀ a b, f (o.times a b)=f a*f b
  negative : ∀ a, f (o.negative a)= -f a
  scalar : ∀ n, f (o.scalar n)=(n:k)
  check : ∀ {a b}, o.check a b=true → f a=f b

def ad (v w : Row) : Row :=
  ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e,v.f+w.f,v.g+w.g,v.h+w.h⟩

def flip (v : Row) : Row :=
  ⟨-v.a,-v.b,-v.c,-v.d,-v.e,-v.f,-v.g,-v.h⟩

def st (T : Row) (d : ℤ) (v w : Row) : Row :=
  ⟨d*v.a+T.a*w.h,d*v.b+w.a+T.b*w.h,d*v.c+w.b+T.c*w.h,d*v.d+w.c+T.d*w.h,
   d*v.e+w.d+T.e*w.h,d*v.f+w.e+T.f*w.h,d*v.g+w.f+T.g*w.h,d*v.h+w.g+T.h*w.h⟩

def pd (T v w : Row) : Row :=
  st T w.a v (st T w.b v (st T w.c v (st T w.d v
    (st T w.e v (st T w.f v (st T w.g v (st T w.h v (Row.scalar 0))))))))

def oct (T : Row) : Ops Row := ⟨ad,pd T,flip,Row.scalar,Row.exactEq⟩

theorem oct_sound {T : Row} {t : k} (ht : t^8=Row.value t T) :
    Sound (oct T) (Row.value t) := by
  have h (d : ℤ) (a b : Row) :
      Row.value t (st T d a b)=(d:k)*Row.value t a+t*Row.value t b := by
    simp only [st,Row.value,Int.cast_add,Int.cast_mul]
    unfold Row.value at ht
    linear_combination -(b.h:k)*ht
  constructor
  · intro a b; simp only [oct,ad,Row.value,Int.cast_add]; ring
  · intro a b
    simp only [oct,pd,h,Row.value_scalar,Int.cast_zero]
    unfold Row.value
    ring
  · intro a; simp only [oct,flip,Row.value,Int.cast_neg]; ring
  · exact Row.value_scalar t
  · intro a b he; exact congrArg _ (Row.matched he)

structure Tri where
  a : Row
  b : Row
  c : Row

namespace Tri

def base (v : Row) : Tri := ⟨v,Row.scalar 0,Row.scalar 0⟩
def value (t r : k) (v : Tri) : k :=
  Row.value t v.a+Row.value t v.b*r+Row.value t v.c*r^2

theorem value_base (t r : k) (v : Row) : value t r (base v)=Row.value t v := by
  simp only [value,base,Row.value_scalar,Int.cast_zero,zero_mul,add_zero]

def plus (v w : Tri) : Tri := ⟨ad v.a w.a,ad v.b w.b,ad v.c w.c⟩
def minus (v : Tri) : Tri := ⟨flip v.a,flip v.b,flip v.c⟩
def step (T : Row) (A : Tri) (d : Row) (v w : Tri) : Tri :=
  ⟨ad (pd T d v.a) (pd T A.a w.c),
   ad (ad (pd T d v.b) w.a) (pd T A.b w.c),
   ad (ad (pd T d v.c) w.b) (pd T A.c w.c)⟩

def prod (T : Row) (A v w : Tri) : Tri :=
  step T A w.a v (step T A w.b v ⟨pd T w.c v.a,pd T w.c v.b,pd T w.c v.c⟩)

def matchesRows (v w : Tri) :=
  Row.exactEq v.a w.a && Row.exactEq v.b w.b && Row.exactEq v.c w.c

def ops (T : Row) (A : Tri) : Ops Tri :=
  ⟨plus,prod T A,minus,fun n => base (Row.scalar n),matchesRows⟩

theorem sound {T : Row} {A : Tri} {t r : k}
    (ht : t^8=Row.value t T) (hr : r^3=value t r A) :
    Sound (ops T A) (value t r) := by
  have ha : ∀ u v, Row.value t (ad u v) = Row.value t u+Row.value t v := (oct_sound ht).plus
  have hm : ∀ u v, Row.value t (pd T u v) = Row.value t u*Row.value t v := (oct_sound ht).times
  have hn : ∀ u, Row.value t (flip u)= -Row.value t u := (oct_sound ht).negative
  have hs (d : Row) (v w : Tri) :
      value t r (step T A d v w)=Row.value t d*value t r v+r*value t r w := by
    simp only [step,value,ha,hm]
    unfold value at hr
    linear_combination -Row.value t w.c * hr
  constructor
  · intro a b; simp only [ops,plus,value,ha]; ring
  · intro a b
    simp only [ops,prod,hs]
    simp only [value,hm]
    ring
  · intro a; simp only [ops,minus,value,hn]; ring
  · intro n; simp only [ops,value_base,Row.value_scalar]
  · intro a b h
    obtain ⟨u,v,w⟩ := (show Row.exactEq a.a b.a=true ∧ Row.exactEq a.b b.b=true
        ∧ Row.exactEq a.c b.c=true by
      simpa only [ops,matchesRows,Bool.and_eq_true,and_assoc] using h)
    rw [value,value,Row.matched u,Row.matched v,Row.matched w]

open Polynomial in
theorem root {L : Type} [Field L] [IsAlgClosed L] (t : L) (A : Tri) :
    ∃ r:L, r^3=value t r A := by
  let f : L[X] := X^3-C (Row.value t A.c)*X^2-C (Row.value t A.b)*X-C (Row.value t A.a)
  have hd : f.natDegree=3 := by unfold f;compute_degree!
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root f (degree_ne_of_natDegree_ne (by rw [hd];decide))
  use r
  simp only [IsRoot,f,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hr
  unfold value
  linear_combination hr

end Tri

variable {β : Type} (o:Ops α) (f:α→k)

structure Form1 (α : Type) where
  m100 : α
  m010 : α
  m001 : α

namespace Form1

def val (v : Form1 α) (x y z : k) : k :=
  f v.m100*x+
  f v.m010*y+
  f v.m001*z

def map (e : α → β) (v : Form1 α) : Form1 β :=
  ⟨e v.m100,
   e v.m010,
   e v.m001⟩

theorem map_val (e : β → α) (v : Form1 β) (x y z : k) :
    val f (map e v) x y z=val (fun a => f (e a)) v x y z := rfl

end Form1

structure Form2 (α : Type) where
  m200 : α
  m110 : α
  m101 : α
  m020 : α
  m011 : α
  m002 : α

namespace Form2

def val (v : Form2 α) (x y z : k) : k :=
  f v.m200*x^2+
  f v.m110*x*y+
  f v.m101*x*z+
  f v.m020*y^2+
  f v.m011*y*z+
  f v.m002*z^2

def map (e : α → β) (v : Form2 α) : Form2 β :=
  ⟨e v.m200,
   e v.m110,
   e v.m101,
   e v.m020,
   e v.m011,
   e v.m002⟩

theorem map_val (e : β → α) (v : Form2 β) (x y z : k) :
    val f (map e v) x y z=val (fun a => f (e a)) v x y z := rfl

end Form2

structure Form3 (α : Type) where
  m300 : α
  m210 : α
  m201 : α
  m120 : α
  m111 : α
  m102 : α
  m030 : α
  m021 : α
  m012 : α
  m003 : α

namespace Form3

def val (v : Form3 α) (x y z : k) : k :=
  f v.m300*x^3+
  f v.m210*x^2*y+
  f v.m201*x^2*z+
  f v.m120*x*y^2+
  f v.m111*x*y*z+
  f v.m102*x*z^2+
  f v.m030*y^3+
  f v.m021*y^2*z+
  f v.m012*y*z^2+
  f v.m003*z^3

def map (e : α → β) (v : Form3 α) : Form3 β :=
  ⟨e v.m300,
   e v.m210,
   e v.m201,
   e v.m120,
   e v.m111,
   e v.m102,
   e v.m030,
   e v.m021,
   e v.m012,
   e v.m003⟩

theorem map_val (e : β → α) (v : Form3 β) (x y z : k) :
    val f (map e v) x y z=val (fun a => f (e a)) v x y z := rfl

def check (v w : Form3 α) : Bool :=
  o.check v.m300 w.m300 &&
  o.check v.m210 w.m210 &&
  o.check v.m201 w.m201 &&
  o.check v.m120 w.m120 &&
  o.check v.m111 w.m111 &&
  o.check v.m102 w.m102 &&
  o.check v.m030 w.m030 &&
  o.check v.m021 w.m021 &&
  o.check v.m012 w.m012 &&
  o.check v.m003 w.m003

theorem equal_val (h : Sound o f) {v w : Form3 α} (hh : check o v w=true) (x y z:k) :
    val f v x y z=val f w x y z := by
  simp only [check,Bool.and_eq_true,and_assoc] at hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hh
  simp only [val,h.check h0,h.check h1,h.check h2,h.check h3,h.check h4,h.check h5,h.check h6,h.check h7,h.check h8,h.check h9]

end Form3

structure Form4 (α : Type) where
  m400 : α
  m310 : α
  m301 : α
  m220 : α
  m211 : α
  m202 : α
  m130 : α
  m121 : α
  m112 : α
  m103 : α
  m040 : α
  m031 : α
  m022 : α
  m013 : α
  m004 : α

namespace Form4

def val (v : Form4 α) (x y z : k) : k :=
  f v.m400*x^4+
  f v.m310*x^3*y+
  f v.m301*x^3*z+
  f v.m220*x^2*y^2+
  f v.m211*x^2*y*z+
  f v.m202*x^2*z^2+
  f v.m130*x*y^3+
  f v.m121*x*y^2*z+
  f v.m112*x*y*z^2+
  f v.m103*x*z^3+
  f v.m040*y^4+
  f v.m031*y^3*z+
  f v.m022*y^2*z^2+
  f v.m013*y*z^3+
  f v.m004*z^4

def map (e : α → β) (v : Form4 α) : Form4 β :=
  ⟨e v.m400,
   e v.m310,
   e v.m301,
   e v.m220,
   e v.m211,
   e v.m202,
   e v.m130,
   e v.m121,
   e v.m112,
   e v.m103,
   e v.m040,
   e v.m031,
   e v.m022,
   e v.m013,
   e v.m004⟩

theorem map_val (e : β → α) (v : Form4 β) (x y z : k) :
    val f (map e v) x y z=val (fun a => f (e a)) v x y z := rfl

def plus (v w : Form4 α) : Form4 α :=
  ⟨o.plus v.m400 w.m400,
   o.plus v.m310 w.m310,
   o.plus v.m301 w.m301,
   o.plus v.m220 w.m220,
   o.plus v.m211 w.m211,
   o.plus v.m202 w.m202,
   o.plus v.m130 w.m130,
   o.plus v.m121 w.m121,
   o.plus v.m112 w.m112,
   o.plus v.m103 w.m103,
   o.plus v.m040 w.m040,
   o.plus v.m031 w.m031,
   o.plus v.m022 w.m022,
   o.plus v.m013 w.m013,
   o.plus v.m004 w.m004⟩

def scale (a : α) (v : Form4 α) : Form4 α :=
  ⟨o.times a v.m400,
   o.times a v.m310,
   o.times a v.m301,
   o.times a v.m220,
   o.times a v.m211,
   o.times a v.m202,
   o.times a v.m130,
   o.times a v.m121,
   o.times a v.m112,
   o.times a v.m103,
   o.times a v.m040,
   o.times a v.m031,
   o.times a v.m022,
   o.times a v.m013,
   o.times a v.m004⟩

theorem plus_val (h : Sound o f) (v w : Form4 α) (x y z : k) :
    val f (plus o v w) x y z=val f v x y z+val f w x y z := by
  simp only [val,plus,h.plus]
  ring

theorem scale_val (h : Sound o f) (a : α) (v : Form4 α) (x y z : k) :
    val f (scale o a v) x y z=f a*val f v x y z := by
  simp only [val,scale,h.times]
  ring

def check (v w : Form4 α) : Bool :=
  o.check v.m400 w.m400 &&
  o.check v.m310 w.m310 &&
  o.check v.m301 w.m301 &&
  o.check v.m220 w.m220 &&
  o.check v.m211 w.m211 &&
  o.check v.m202 w.m202 &&
  o.check v.m130 w.m130 &&
  o.check v.m121 w.m121 &&
  o.check v.m112 w.m112 &&
  o.check v.m103 w.m103 &&
  o.check v.m040 w.m040 &&
  o.check v.m031 w.m031 &&
  o.check v.m022 w.m022 &&
  o.check v.m013 w.m013 &&
  o.check v.m004 w.m004

theorem equal_val (h : Sound o f) {v w : Form4 α} (hh : check o v w=true) (x y z:k) :
    val f v x y z=val f w x y z := by
  simp only [check,Bool.and_eq_true,and_assoc] at hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := hh
  simp only [val,h.check h0,h.check h1,h.check h2,h.check h3,h.check h4,h.check h5,h.check h6,h.check h7,h.check h8,h.check h9,h.check h10,h.check h11,h.check h12,h.check h13,h.check h14]

end Form4

structure Form6 (α : Type) where
  m600 : α
  m510 : α
  m501 : α
  m420 : α
  m411 : α
  m402 : α
  m330 : α
  m321 : α
  m312 : α
  m303 : α
  m240 : α
  m231 : α
  m222 : α
  m213 : α
  m204 : α
  m150 : α
  m141 : α
  m132 : α
  m123 : α
  m114 : α
  m105 : α
  m060 : α
  m051 : α
  m042 : α
  m033 : α
  m024 : α
  m015 : α
  m006 : α

namespace Form6

def val (v : Form6 α) (x y z : k) : k :=
  f v.m600*x^6+
  f v.m510*x^5*y+
  f v.m501*x^5*z+
  f v.m420*x^4*y^2+
  f v.m411*x^4*y*z+
  f v.m402*x^4*z^2+
  f v.m330*x^3*y^3+
  f v.m321*x^3*y^2*z+
  f v.m312*x^3*y*z^2+
  f v.m303*x^3*z^3+
  f v.m240*x^2*y^4+
  f v.m231*x^2*y^3*z+
  f v.m222*x^2*y^2*z^2+
  f v.m213*x^2*y*z^3+
  f v.m204*x^2*z^4+
  f v.m150*x*y^5+
  f v.m141*x*y^4*z+
  f v.m132*x*y^3*z^2+
  f v.m123*x*y^2*z^3+
  f v.m114*x*y*z^4+
  f v.m105*x*z^5+
  f v.m060*y^6+
  f v.m051*y^5*z+
  f v.m042*y^4*z^2+
  f v.m033*y^3*z^3+
  f v.m024*y^2*z^4+
  f v.m015*y*z^5+
  f v.m006*z^6

def map (e : α → β) (v : Form6 α) : Form6 β :=
  ⟨e v.m600,
   e v.m510,
   e v.m501,
   e v.m420,
   e v.m411,
   e v.m402,
   e v.m330,
   e v.m321,
   e v.m312,
   e v.m303,
   e v.m240,
   e v.m231,
   e v.m222,
   e v.m213,
   e v.m204,
   e v.m150,
   e v.m141,
   e v.m132,
   e v.m123,
   e v.m114,
   e v.m105,
   e v.m060,
   e v.m051,
   e v.m042,
   e v.m033,
   e v.m024,
   e v.m015,
   e v.m006⟩

theorem map_val (e : β → α) (v : Form6 β) (x y z : k) :
    val f (map e v) x y z=val (fun a => f (e a)) v x y z := rfl

def plus (v w : Form6 α) : Form6 α :=
  ⟨o.plus v.m600 w.m600,
   o.plus v.m510 w.m510,
   o.plus v.m501 w.m501,
   o.plus v.m420 w.m420,
   o.plus v.m411 w.m411,
   o.plus v.m402 w.m402,
   o.plus v.m330 w.m330,
   o.plus v.m321 w.m321,
   o.plus v.m312 w.m312,
   o.plus v.m303 w.m303,
   o.plus v.m240 w.m240,
   o.plus v.m231 w.m231,
   o.plus v.m222 w.m222,
   o.plus v.m213 w.m213,
   o.plus v.m204 w.m204,
   o.plus v.m150 w.m150,
   o.plus v.m141 w.m141,
   o.plus v.m132 w.m132,
   o.plus v.m123 w.m123,
   o.plus v.m114 w.m114,
   o.plus v.m105 w.m105,
   o.plus v.m060 w.m060,
   o.plus v.m051 w.m051,
   o.plus v.m042 w.m042,
   o.plus v.m033 w.m033,
   o.plus v.m024 w.m024,
   o.plus v.m015 w.m015,
   o.plus v.m006 w.m006⟩

def scale (a : α) (v : Form6 α) : Form6 α :=
  ⟨o.times a v.m600,
   o.times a v.m510,
   o.times a v.m501,
   o.times a v.m420,
   o.times a v.m411,
   o.times a v.m402,
   o.times a v.m330,
   o.times a v.m321,
   o.times a v.m312,
   o.times a v.m303,
   o.times a v.m240,
   o.times a v.m231,
   o.times a v.m222,
   o.times a v.m213,
   o.times a v.m204,
   o.times a v.m150,
   o.times a v.m141,
   o.times a v.m132,
   o.times a v.m123,
   o.times a v.m114,
   o.times a v.m105,
   o.times a v.m060,
   o.times a v.m051,
   o.times a v.m042,
   o.times a v.m033,
   o.times a v.m024,
   o.times a v.m015,
   o.times a v.m006⟩

theorem plus_val (h : Sound o f) (v w : Form6 α) (x y z : k) :
    val f (plus o v w) x y z=val f v x y z+val f w x y z := by
  simp only [val,plus,h.plus]
  ring

theorem scale_val (h : Sound o f) (a : α) (v : Form6 α) (x y z : k) :
    val f (scale o a v) x y z=f a*val f v x y z := by
  simp only [val,scale,h.times]
  ring

def check (v w : Form6 α) : Bool :=
  o.check v.m600 w.m600 &&
  o.check v.m510 w.m510 &&
  o.check v.m501 w.m501 &&
  o.check v.m420 w.m420 &&
  o.check v.m411 w.m411 &&
  o.check v.m402 w.m402 &&
  o.check v.m330 w.m330 &&
  o.check v.m321 w.m321 &&
  o.check v.m312 w.m312 &&
  o.check v.m303 w.m303 &&
  o.check v.m240 w.m240 &&
  o.check v.m231 w.m231 &&
  o.check v.m222 w.m222 &&
  o.check v.m213 w.m213 &&
  o.check v.m204 w.m204 &&
  o.check v.m150 w.m150 &&
  o.check v.m141 w.m141 &&
  o.check v.m132 w.m132 &&
  o.check v.m123 w.m123 &&
  o.check v.m114 w.m114 &&
  o.check v.m105 w.m105 &&
  o.check v.m060 w.m060 &&
  o.check v.m051 w.m051 &&
  o.check v.m042 w.m042 &&
  o.check v.m033 w.m033 &&
  o.check v.m024 w.m024 &&
  o.check v.m015 w.m015 &&
  o.check v.m006 w.m006

theorem equal_val (h : Sound o f) {v w : Form6 α} (hh : check o v w=true) (x y z:k) :
    val f v x y z=val f w x y z := by
  simp only [check,Bool.and_eq_true,and_assoc] at hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩ := hh
  simp only [val,h.check h0,h.check h1,h.check h2,h.check h3,h.check h4,h.check h5,h.check h6,h.check h7,h.check h8,h.check h9,h.check h10,h.check h11,h.check h12,h.check h13,h.check h14,h.check h15,h.check h16,h.check h17,h.check h18,h.check h19,h.check h20,h.check h21,h.check h22,h.check h23,h.check h24,h.check h25,h.check h26,h.check h27]

end Form6

def product11 (v : Form1 α) (w : Form1 α) : Form2 α :=
  ⟨o.times v.m100 w.m100,
   o.plus (o.times v.m100 w.m010) (o.times v.m010 w.m100),
   o.plus (o.times v.m100 w.m001) (o.times v.m001 w.m100),
   o.times v.m010 w.m010,
   o.plus (o.times v.m010 w.m001) (o.times v.m001 w.m010),
   o.times v.m001 w.m001⟩

set_option maxHeartbeats 1400000 in
theorem product11_val (h : Sound o f) (v : Form1 α) (w : Form1 α) (x y z:k) :
    Form2.val f (product11 o v w) x y z=Form1.val f v x y z*Form1.val f w x y z := by
  simp only [product11,Form2.val,Form1.val,h.times,h.plus]
  ring

def product21 (v : Form2 α) (w : Form1 α) : Form3 α :=
  ⟨o.times v.m200 w.m100,
   o.plus (o.times v.m200 w.m010) (o.times v.m110 w.m100),
   o.plus (o.times v.m200 w.m001) (o.times v.m101 w.m100),
   o.plus (o.times v.m110 w.m010) (o.times v.m020 w.m100),
   o.plus (o.plus (o.times v.m110 w.m001) (o.times v.m101 w.m010)) (o.times v.m011 w.m100),
   o.plus (o.times v.m101 w.m001) (o.times v.m002 w.m100),
   o.times v.m020 w.m010,
   o.plus (o.times v.m020 w.m001) (o.times v.m011 w.m010),
   o.plus (o.times v.m011 w.m001) (o.times v.m002 w.m010),
   o.times v.m002 w.m001⟩

set_option maxHeartbeats 1400000 in
theorem product21_val (h : Sound o f) (v : Form2 α) (w : Form1 α) (x y z:k) :
    Form3.val f (product21 o v w) x y z=Form2.val f v x y z*Form1.val f w x y z := by
  simp only [product21,Form3.val,Form2.val,Form1.val,h.times,h.plus]
  ring

def product22 (v : Form2 α) (w : Form2 α) : Form4 α :=
  ⟨o.times v.m200 w.m200,
   o.plus (o.times v.m200 w.m110) (o.times v.m110 w.m200),
   o.plus (o.times v.m200 w.m101) (o.times v.m101 w.m200),
   o.plus (o.plus (o.times v.m200 w.m020) (o.times v.m110 w.m110)) (o.times v.m020 w.m200),
   o.plus (o.plus (o.plus (o.times v.m200 w.m011) (o.times v.m110 w.m101)) (o.times v.m101 w.m110)) (o.times v.m011 w.m200),
   o.plus (o.plus (o.times v.m200 w.m002) (o.times v.m101 w.m101)) (o.times v.m002 w.m200),
   o.plus (o.times v.m110 w.m020) (o.times v.m020 w.m110),
   o.plus (o.plus (o.plus (o.times v.m110 w.m011) (o.times v.m101 w.m020)) (o.times v.m020 w.m101)) (o.times v.m011 w.m110),
   o.plus (o.plus (o.plus (o.times v.m110 w.m002) (o.times v.m101 w.m011)) (o.times v.m011 w.m101)) (o.times v.m002 w.m110),
   o.plus (o.times v.m101 w.m002) (o.times v.m002 w.m101),
   o.times v.m020 w.m020,
   o.plus (o.times v.m020 w.m011) (o.times v.m011 w.m020),
   o.plus (o.plus (o.times v.m020 w.m002) (o.times v.m011 w.m011)) (o.times v.m002 w.m020),
   o.plus (o.times v.m011 w.m002) (o.times v.m002 w.m011),
   o.times v.m002 w.m002⟩

set_option maxHeartbeats 1400000 in
theorem product22_val (h : Sound o f) (v : Form2 α) (w : Form2 α) (x y z:k) :
    Form4.val f (product22 o v w) x y z=Form2.val f v x y z*Form2.val f w x y z := by
  simp only [product22,Form4.val,Form2.val,h.times,h.plus]
  ring

def product33 (v : Form3 α) (w : Form3 α) : Form6 α :=
  ⟨o.times v.m300 w.m300,
   o.plus (o.times v.m300 w.m210) (o.times v.m210 w.m300),
   o.plus (o.times v.m300 w.m201) (o.times v.m201 w.m300),
   o.plus (o.plus (o.times v.m300 w.m120) (o.times v.m210 w.m210)) (o.times v.m120 w.m300),
   o.plus (o.plus (o.plus (o.times v.m300 w.m111) (o.times v.m210 w.m201)) (o.times v.m201 w.m210)) (o.times v.m111 w.m300),
   o.plus (o.plus (o.times v.m300 w.m102) (o.times v.m201 w.m201)) (o.times v.m102 w.m300),
   o.plus (o.plus (o.plus (o.times v.m300 w.m030) (o.times v.m210 w.m120)) (o.times v.m120 w.m210)) (o.times v.m030 w.m300),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m300 w.m021) (o.times v.m210 w.m111)) (o.times v.m201 w.m120)) (o.times v.m120 w.m201)) (o.times v.m111 w.m210)) (o.times v.m021 w.m300),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m300 w.m012) (o.times v.m210 w.m102)) (o.times v.m201 w.m111)) (o.times v.m111 w.m201)) (o.times v.m102 w.m210)) (o.times v.m012 w.m300),
   o.plus (o.plus (o.plus (o.times v.m300 w.m003) (o.times v.m201 w.m102)) (o.times v.m102 w.m201)) (o.times v.m003 w.m300),
   o.plus (o.plus (o.times v.m210 w.m030) (o.times v.m120 w.m120)) (o.times v.m030 w.m210),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m210 w.m021) (o.times v.m201 w.m030)) (o.times v.m120 w.m111)) (o.times v.m111 w.m120)) (o.times v.m030 w.m201)) (o.times v.m021 w.m210),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m210 w.m012) (o.times v.m201 w.m021)) (o.times v.m120 w.m102)) (o.times v.m111 w.m111)) (o.times v.m102 w.m120)) (o.times v.m021 w.m201)) (o.times v.m012 w.m210),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m210 w.m003) (o.times v.m201 w.m012)) (o.times v.m111 w.m102)) (o.times v.m102 w.m111)) (o.times v.m012 w.m201)) (o.times v.m003 w.m210),
   o.plus (o.plus (o.times v.m201 w.m003) (o.times v.m102 w.m102)) (o.times v.m003 w.m201),
   o.plus (o.times v.m120 w.m030) (o.times v.m030 w.m120),
   o.plus (o.plus (o.plus (o.times v.m120 w.m021) (o.times v.m111 w.m030)) (o.times v.m030 w.m111)) (o.times v.m021 w.m120),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m120 w.m012) (o.times v.m111 w.m021)) (o.times v.m102 w.m030)) (o.times v.m030 w.m102)) (o.times v.m021 w.m111)) (o.times v.m012 w.m120),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m120 w.m003) (o.times v.m111 w.m012)) (o.times v.m102 w.m021)) (o.times v.m021 w.m102)) (o.times v.m012 w.m111)) (o.times v.m003 w.m120),
   o.plus (o.plus (o.plus (o.times v.m111 w.m003) (o.times v.m102 w.m012)) (o.times v.m012 w.m102)) (o.times v.m003 w.m111),
   o.plus (o.times v.m102 w.m003) (o.times v.m003 w.m102),
   o.times v.m030 w.m030,
   o.plus (o.times v.m030 w.m021) (o.times v.m021 w.m030),
   o.plus (o.plus (o.times v.m030 w.m012) (o.times v.m021 w.m021)) (o.times v.m012 w.m030),
   o.plus (o.plus (o.plus (o.times v.m030 w.m003) (o.times v.m021 w.m012)) (o.times v.m012 w.m021)) (o.times v.m003 w.m030),
   o.plus (o.plus (o.times v.m021 w.m003) (o.times v.m012 w.m012)) (o.times v.m003 w.m021),
   o.plus (o.times v.m012 w.m003) (o.times v.m003 w.m012),
   o.times v.m003 w.m003⟩

set_option maxHeartbeats 1400000 in
theorem product33_val (h : Sound o f) (v : Form3 α) (w : Form3 α) (x y z:k) :
    Form6.val f (product33 o v w) x y z=Form3.val f v x y z*Form3.val f w x y z := by
  simp only [product33,Form6.val,Form3.val,h.times,h.plus]
  ring

def product42 (v : Form4 α) (w : Form2 α) : Form6 α :=
  ⟨o.times v.m400 w.m200,
   o.plus (o.times v.m400 w.m110) (o.times v.m310 w.m200),
   o.plus (o.times v.m400 w.m101) (o.times v.m301 w.m200),
   o.plus (o.plus (o.times v.m400 w.m020) (o.times v.m310 w.m110)) (o.times v.m220 w.m200),
   o.plus (o.plus (o.plus (o.times v.m400 w.m011) (o.times v.m310 w.m101)) (o.times v.m301 w.m110)) (o.times v.m211 w.m200),
   o.plus (o.plus (o.times v.m400 w.m002) (o.times v.m301 w.m101)) (o.times v.m202 w.m200),
   o.plus (o.plus (o.times v.m310 w.m020) (o.times v.m220 w.m110)) (o.times v.m130 w.m200),
   o.plus (o.plus (o.plus (o.plus (o.times v.m310 w.m011) (o.times v.m301 w.m020)) (o.times v.m220 w.m101)) (o.times v.m211 w.m110)) (o.times v.m121 w.m200),
   o.plus (o.plus (o.plus (o.plus (o.times v.m310 w.m002) (o.times v.m301 w.m011)) (o.times v.m211 w.m101)) (o.times v.m202 w.m110)) (o.times v.m112 w.m200),
   o.plus (o.plus (o.times v.m301 w.m002) (o.times v.m202 w.m101)) (o.times v.m103 w.m200),
   o.plus (o.plus (o.times v.m220 w.m020) (o.times v.m130 w.m110)) (o.times v.m040 w.m200),
   o.plus (o.plus (o.plus (o.plus (o.times v.m220 w.m011) (o.times v.m211 w.m020)) (o.times v.m130 w.m101)) (o.times v.m121 w.m110)) (o.times v.m031 w.m200),
   o.plus (o.plus (o.plus (o.plus (o.plus (o.times v.m220 w.m002) (o.times v.m211 w.m011)) (o.times v.m202 w.m020)) (o.times v.m121 w.m101)) (o.times v.m112 w.m110)) (o.times v.m022 w.m200),
   o.plus (o.plus (o.plus (o.plus (o.times v.m211 w.m002) (o.times v.m202 w.m011)) (o.times v.m112 w.m101)) (o.times v.m103 w.m110)) (o.times v.m013 w.m200),
   o.plus (o.plus (o.times v.m202 w.m002) (o.times v.m103 w.m101)) (o.times v.m004 w.m200),
   o.plus (o.times v.m130 w.m020) (o.times v.m040 w.m110),
   o.plus (o.plus (o.plus (o.times v.m130 w.m011) (o.times v.m121 w.m020)) (o.times v.m040 w.m101)) (o.times v.m031 w.m110),
   o.plus (o.plus (o.plus (o.plus (o.times v.m130 w.m002) (o.times v.m121 w.m011)) (o.times v.m112 w.m020)) (o.times v.m031 w.m101)) (o.times v.m022 w.m110),
   o.plus (o.plus (o.plus (o.plus (o.times v.m121 w.m002) (o.times v.m112 w.m011)) (o.times v.m103 w.m020)) (o.times v.m022 w.m101)) (o.times v.m013 w.m110),
   o.plus (o.plus (o.plus (o.times v.m112 w.m002) (o.times v.m103 w.m011)) (o.times v.m013 w.m101)) (o.times v.m004 w.m110),
   o.plus (o.times v.m103 w.m002) (o.times v.m004 w.m101),
   o.times v.m040 w.m020,
   o.plus (o.times v.m040 w.m011) (o.times v.m031 w.m020),
   o.plus (o.plus (o.times v.m040 w.m002) (o.times v.m031 w.m011)) (o.times v.m022 w.m020),
   o.plus (o.plus (o.times v.m031 w.m002) (o.times v.m022 w.m011)) (o.times v.m013 w.m020),
   o.plus (o.plus (o.times v.m022 w.m002) (o.times v.m013 w.m011)) (o.times v.m004 w.m020),
   o.plus (o.times v.m013 w.m002) (o.times v.m004 w.m011),
   o.times v.m004 w.m002⟩

set_option maxHeartbeats 1400000 in
theorem product42_val (h : Sound o f) (v : Form4 α) (w : Form2 α) (x y z:k) :
    Form6.val f (product42 o v w) x y z=Form4.val f v x y z*Form2.val f w x y z := by
  simp only [product42,Form6.val,Form4.val,Form2.val,h.times,h.plus]
  ring

end FctCubeSeven.KleinTensor

/-!
Explicit normalization and primitive label checks for the octic
descent on the twists in Poonen, Schaefer and Stoll, section eleven.
The three rows are a cycle of tangents. The last check recovers
the original octic generator from the projective label, so this
is an eight-label construction, not just one distinguished cusp.
-/

namespace FctCubeSeven.KleinTensor

open C5.Octic Matrix

variable {α k : Type} [CommRing k] (o:Ops α) (f:α→k)

def line (v : Form1 α) : Fin 3 → k := ![f v.m100,f v.m010,f v.m001]

def rows (u v w : Form1 α) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of ![line f u,line f v,line f w]

def moment (u : Form1 α) (p : Form1 ℤ) : α :=
  o.plus (o.plus (o.times u.m100 (o.scalar p.m100)) (o.times u.m010 (o.scalar p.m010)))
    (o.times u.m001 (o.scalar p.m001))

def minors (a b c d : α) := o.plus (o.times a d) (o.negative (o.times b c))

def volume (u v w : Form1 α) :=
  o.plus (o.plus
    (o.times u.m100 (minors o v.m010 v.m001 w.m010 w.m001))
    (o.times u.m010 (minors o v.m001 v.m100 w.m001 w.m100)))
    (o.times u.m001 (minors o v.m100 v.m010 w.m100 w.m010))

def label (u v w : Form1 α) (a b c : α) (p : Form1 ℤ) :=
  let det := volume o u v w
  let t := o.times (o.times (moment o u p) (moment o v p)) (moment o w p)
  o.times (o.times (o.times (o.times a b) c) (o.times det det)) (o.times t t)

def twist (a : α) (u v : Form1 α) :=
  Form4.scale o a (product22 o (product11 o u u) (product11 o u v))

def embed (p : Form1 ℤ) : Fin 3 → k := ![(p.m100:k),(p.m010:k),(p.m001:k)]

def coords (v : Fin 3 → k) := v 0*v 1*v 2

theorem row_values (u v w : Form1 α) (X : Fin 3 → k) :
    rows f u v w *ᵥ X =
      ![Form1.val f u (X 0) (X 1) (X 2),Form1.val f v (X 0) (X 1) (X 2),
        Form1.val f w (X 0) (X 1) (X 2)] := by
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ,rows,line,Form1.val,add_assoc]

theorem label_val (h : Sound o f) (u v w : Form1 α) (a b c : α) (p : Form1 ℤ) :
    f (label o u v w a b c p) =
      f a*f b*f c*(rows f u v w).det^2*coords (rows f u v w *ᵥ embed p)^2 := by
  have hd : f (volume o u v w)=(rows f u v w).det := by
    simp [volume,minors,h.times,h.plus,h.negative,rows,line,Matrix.det_fin_three]
    ring
  rw [row_values]
  simp only [label,h.times,hd,coords,moment,h.plus,h.scalar,embed,Form1.val,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,pow_two]
  rfl

theorem twist_val (h : Sound o f) (a : α) (u v : Form1 α) (x y z : k) :
    Form4.val f (twist o a u v) x y z =
      f a * (Form1.val f u x y z)^3 * Form1.val f v x y z := by
  rw [twist,Form4.scale_val _ _ h,product22_val _ _ h,product11_val _ _ h,
    product11_val _ _ h]
  ring

def next (T t : Row) (a : ℤ) (w : Row) : Row := ad (Row.scalar a) (pd T t w)

def polyVal (T t v : Row) : Row :=
  next T t v.a (next T t v.b (next T t v.c (next T t v.d
    (next T t v.e (next T t v.f (next T t v.g (Row.scalar v.h)))))))

theorem poly_val {T : Row} {t:k} (ht : t^8=Row.value t T) (v w : Row) :
    Row.value t (polyVal T v w)=Row.value (Row.value t v) w := by
  have hs : ∀ a b, Row.value t (ad a b) = Row.value t a+Row.value t b := (oct_sound ht).plus
  have hm : ∀ a b, Row.value t (pd T a b) = Row.value t a*Row.value t b := (oct_sound ht).times
  simp only [polyVal,next,hs,hm,Row.value_scalar]
  generalize Row.value t v = x
  unfold Row.value
  ring

structure Entry where
  T : Row
  A : Tri
  W : ℤ
  u : Form1 Tri
  v : Form1 Tri
  w : Form1 Tri
  a : Tri
  b : Tri
  c : Tri
  F : Form4 ℤ
  S : Form3 Row
  N : Form3 Row
  d : Form3 ℤ
  q : Form2 Row
  p : Form1 ℤ
  h : ℤ
  L : Row
  j : ℤ
  J : Row
  l : ℤ
  I : Row

namespace Entry

def cyclic (e : Entry) : Bool :=
  let op := Tri.ops e.T e.A
  let p := twist op e.a e.u e.v
  let q := twist op e.b e.v e.w
  let r := twist op e.c e.w e.u
  Form4.check op (Form4.plus op (Form4.plus op p q) r)
    (Form4.scale op (op.scalar (e.W^5)) (Form4.map op.scalar e.F))

def triple (e : Entry) : Bool :=
  let op := Tri.ops e.T e.A
  Form3.check op (product21 op (product11 op e.u e.v) e.w) (Form3.map Tri.base e.S)

def quadratic (e : Entry) : Bool :=
  let op := oct e.T
  Form6.check op (Form6.scale op (op.scalar (e.W^3)) (product33 op e.N e.N))
    (Form6.plus op (product33 op (Form3.map op.scalar e.d) e.S)
      (product42 op (Form4.map op.scalar e.F) e.q))

def tagged (e : Entry) : Bool :=
  let op := Tri.ops e.T e.A
  op.check (op.times (op.scalar e.h) (label op e.u e.v e.w e.a e.b e.c e.p))
    (op.times (op.scalar (e.W^15)) (Tri.base e.L))

def inject (e : Entry) : Bool :=
  let op := oct e.T
  op.check (polyVal e.T e.L e.J) (op.times (op.scalar e.j) Row.point) &&
    op.check (op.times e.L e.I) (op.scalar e.l) &&
    decide (e.W≠0 ∧ e.j≠0 ∧ e.h≠0 ∧ e.l≠0)

structure Checked (e : Entry) : Prop where
  cyclic : e.cyclic=true
  triple : e.triple=true
  quadratic : e.quadratic=true
  tagged : e.tagged=true
  inject : e.inject=true

def form (e : Entry) (v : Fin 3 → k) := Form4.val (fun n:ℤ => (n:k)) e.F (v 0) (v 1) (v 2)

def cub (e : Entry) (t : k) (v : Fin 3 → k) := Form3.val (Row.value t) e.N (v 0) (v 1) (v 2)

def scale (e : Entry) (v : Fin 3 → k) := Form3.val (fun n:ℤ => (n:k)) e.d (v 0) (v 1) (v 2)

def model (e : Entry) (t r:k) := rows (Tri.value t r) e.u e.v e.w

variable {e : Entry} (h : e.Checked) {t r : k} (ht : t^8=Row.value t e.T)
  (hr : r^3=Tri.value t r e.A)

include h ht hr

theorem Checked.model (X : Fin 3 → k) :
    let M := e.model t r
    let Y := M *ᵥ X
    Tri.value t r e.a * Y 0^3 * Y 1 + Tri.value t r e.b * Y 1^3 * Y 2 +
      Tri.value t r e.c * Y 2^3 * Y 0=(e.W:k)^5*e.form X := by
  have ho := Tri.sound ht hr
  have h' := Form4.equal_val _ _ ho h.cyclic (X 0) (X 1) (X 2)
  simp only [Form4.plus_val _ _ ho,twist_val _ _ ho,Form4.scale_val _ _ ho,ho.scalar,
    Form4.map_val,Int.cast_pow] at h'
  simp only [Entry.model,row_values,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact h'

theorem Checked.touch (X : Fin 3 → k) (hx : e.form X=0) :
    (e.W:k)^3*(e.cub t X)^2=e.scale X*coords (e.model t r *ᵥ X) := by
  have ho := Tri.sound ht hr
  have hm := oct_sound ht
  have h' := Form6.equal_val _ _ hm h.quadratic (X 0) (X 1) (X 2)
  simp only [Form6.plus_val _ _ hm,Form6.scale_val _ _ hm,product33_val _ _ hm,
    product42_val _ _ hm,Form3.map_val,Form4.map_val,hm.scalar,Int.cast_pow] at h'
  have hs := Form3.equal_val _ _ ho h.triple (X 0) (X 1) (X 2)
  simp only [product21_val _ _ ho,product11_val _ _ ho,Form3.map_val,Tri.value_base] at hs
  rw [Entry.model,row_values]
  unfold form at hx
  rw [hx,zero_mul,add_zero,←hs] at h'
  rw [pow_two (e.cub t X)]
  exact h'

theorem Checked.label :
    (e.h:k) * (Tri.value t r e.a*Tri.value t r e.b*Tri.value t r e.c*
      (e.model t r).det^2*coords (e.model t r *ᵥ embed e.p)^2) =
      (e.W:k)^15*Row.value t e.L := by
  have ho := Tri.sound ht hr
  have h' := ho.check h.tagged
  simpa only [ho.times,ho.scalar,Int.cast_pow,label_val _ _ ho,Tri.value_base,Entry.model] using h'

omit hr in
theorem Checked.trace :
    Row.value (Row.value t e.L) e.J=(e.j:k)*t ∧ Row.value t e.L*Row.value t e.I=(e.l:k) := by
  have ho := oct_sound ht
  have hh := h.inject
  simp only [Entry.inject,Bool.and_eq_true] at hh
  constructor
  · simpa only [poly_val ht,ho.times,ho.scalar,Row.value_point] using ho.check hh.1.1
  · simpa only [ho.times,ho.scalar] using ho.check hh.1.2

omit ht hr in
theorem Checked.nz : e.W≠0 ∧ e.j≠0 ∧ e.h≠0 ∧ e.l≠0 := by
  have hh := h.inject
  simp only [Entry.inject,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.2

end Entry

end FctCubeSeven.KleinTensor

/-!
Scale the explicit cyclic factors to the standard Klein model.
Use the label of a fixed regular point to recover each conjugate
of the octic parameter and hence to identify its triangle.
-/

namespace FctCubeSeven.KleinTensor.Entry

open Matrix Octic Octic.Pull Octic.Flex C5.Octic

variable {k : Type} [Field k] {e : Entry} {t : k} {i : Fin 10} {N : M k}

structure Represents (e : Entry) (t : k) (N : M k) : Prop where
  unit : N.det≠0
  quartic : ∀ X : V k, Octic.Pull.F (N *ᵥ X)=e.form X
  label : (e.h:k)*(N.det^2*coords (N *ᵥ KleinTensor.embed e.p)^2)=Row.value t e.L
  touch : ∃ μ:k, μ≠0 ∧ ∀ X : V k, e.form X=0 →
    e.scale X*coords (N *ᵥ X)=μ*(e.cub t X)^2

private theorem solve_cycle [IsAlgClosed k] (x y z : k) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    ∃ u v w:k, u^3*v=x ∧ v^3*w=y ∧ w^3*u=z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z*x^9/y^3) (by decide : 0<(28:ℕ))
  have hu0 : u≠0 := by
    intro h0
    rw [h0,zero_pow (by decide : (28:ℕ)≠0)] at hu
    exact div_ne_zero (mul_ne_zero hz (pow_ne_zero 9 hx)) (pow_ne_zero 3 hy) hu.symm
  refine ⟨u,x/u^3,y*u^9/x^3,?_,?_,?_⟩
  · field_simp
  · field_simp
  · have h := (eq_div_iff (pow_ne_zero 3 hy)).mp hu
    field_simp
    linear_combination h

private theorem diag_vec (u v w : k) (N : M k) (X : V k) :
    (Matrix.diagonal ![u,v,w]*N) *ᵥ X = ![u*(N *ᵥ X) 0,v*(N *ᵥ X) 1,w*(N *ᵥ X) 2] := by
  rw [← mulVec_mulVec]
  funext i
  fin_cases i <;> simp [mulVec,Matrix.diagonal,dotProduct,Fin.sum_univ_three]

private theorem diag_prod (u v w : k) (N : M k) (X : V k) :
    coords ((Matrix.diagonal ![u,v,w]*N) *ᵥ X) = (u*v*w)*coords (N *ᵥ X) := by
  rw [diag_vec]
  simp [coords]
  ring

private theorem diag_det (u v w : k) (N : M k) :
    (Matrix.diagonal ![u,v,w]*N).det = (u*v*w)*N.det := by
  rw [det_mul,det_diagonal,Fin.prod_univ_three]
  rfl

variable [CharZero k]

theorem Checked.label_ne (h : e.Checked) (ht : t^8=Row.value t e.T) :
    Row.value t e.L≠0 := by
  have hd : (e.l:k)≠0 := Int.cast_ne_zero.mpr h.nz.2.2.2
  intro hx
  have hs := (h.trace ht).2
  rw [hx,zero_mul] at hs
  exact hd hs.symm

theorem Checked.identify {s:k} (h : e.Checked) (ht : t^8=Row.value t e.T)
    (hs : s^8=Row.value s e.T) (he : Row.value t e.L=Row.value s e.L) : t=s := by
  have hd : (e.j:k)≠0 := Int.cast_ne_zero.mpr h.nz.2.1
  apply mul_left_cancel₀ hd
  rw [← (h.trace ht).1,← (h.trace hs).1,he]

theorem Checked.rep [IsAlgClosed k] (h : e.Checked) (ht : t^8=Row.value t e.T) :
    ∃ N : M k, Represents e t N := by
  obtain ⟨r,hr⟩ := Tri.root t e.A
  let a := Tri.value t r e.a
  let b := Tri.value t r e.b
  let c := Tri.value t r e.c
  let B := e.model t r
  let d : k := e.W
  have hd : d≠0 := Int.cast_ne_zero.mpr h.nz.1
  have hl : (e.h:k)*(a*b*c*B.det^2*coords (B *ᵥ KleinTensor.embed e.p)^2)=d^15*Row.value t e.L :=
    h.label ht hr
  have hk := mul_ne_zero (pow_ne_zero 15 hd) (h.label_ne ht)
  rw [← hl] at hk
  have h0 : a≠0 ∧ b≠0 ∧ c≠0 ∧ B.det≠0 := by
    refine ⟨fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_⟩ <;> simp [hx]
  obtain ⟨ha,hb,hc,hdB⟩ := h0
  have hd5 := pow_ne_zero 5 hd
  obtain ⟨u,v,w,hu,hv,hw⟩ := solve_cycle (a/d^5) (b/d^5) (c/d^5)
    (div_ne_zero ha hd5) (div_ne_zero hb hd5) (div_ne_zero hc hd5)
  have ha' := (eq_div_iff hd5).mp hu
  have hb' := (eq_div_iff hd5).mp hv
  have hc' := (eq_div_iff hd5).mp hw
  have hq : (u*v*w)^4*d^15=a*b*c := by rw [←ha',←hb',←hc'];ring
  have hn : u*v*w≠0 := by
    intro hx
    rw [hx,zero_pow (by decide : (4:ℕ)≠0),zero_mul] at hq
    exact mul_ne_zero (mul_ne_zero ha hb) hc hq.symm
  refine ⟨Matrix.diagonal ![u,v,w]*B,?_,?_,?_,?_⟩
  · rw [diag_det]
    exact mul_ne_zero hn hdB
  · intro X
    have hF : a*(B *ᵥ X) 0^3*(B *ᵥ X) 1+b*(B *ᵥ X) 1^3*(B *ᵥ X) 2+
        c*(B *ᵥ X) 2^3*(B *ᵥ X) 0=d^5*e.form X := h.model ht hr X
    rw [diag_vec]
    apply mul_left_cancel₀ hd5
    rw [←hF,←ha',←hb',←hc']
    change d^5 * klein (u*(B *ᵥ X) 0) (v*(B *ᵥ X) 1) (w*(B *ᵥ X) 2) = _
    unfold klein
    ring
  · rw [diag_det,diag_prod]
    apply mul_left_cancel₀ (pow_ne_zero 15 hd)
    rw [←hl,←hq]
    ring
  · refine ⟨u*v*w*d^3,mul_ne_zero hn (pow_ne_zero 3 hd),?_⟩
    intro X hx
    rw [diag_prod]
    have hX : d^3*(e.cub t X)^2=e.scale X*coords (B *ᵥ X) := h.touch ht hr X hx
    linear_combination -(u*v*w)*hX

def anchor (e : Entry) : V ℚ := KleinTensor.embed e.p

def anchorJ (e : Entry) (i : Fin 10) : ℚ :=
  TwistJ i (e.anchor 0) (e.anchor 1) (e.anchor 2)

def anchorH (e : Entry) (i : Fin 10) : ℚ :=
  (twistJet i (e.anchor 0) (e.anchor 1) (e.anchor 2)).psi6

structure Registered (e : Entry) (i : Fin 10) : Prop where
  agrees : ∀ p : V ℚ, e.form p=fi i p
  on_curve : fi i e.anchor=0
  six : e.anchorH i≠0
  nonzero : e.anchorJ i≠0
  regular : e.anchorJ i≠1728

omit [CharZero k] in
theorem anchor_eq (e:Entry) : (incl e.anchor : V k) = KleinTensor.embed e.p := by
  funext j
  fin_cases j <;> simp [incl,anchor,KleinTensor.embed]

theorem form_eq (e:Entry) (x:V ℚ) : e.form (incl x : V k)=((e.form x : ℚ) : k) := by
  simp only [Entry.form,Form4.val,incl]
  push_cast
  rfl

theorem Represents.compatible (hN : Represents e t N) (he : Registered e i) :
    Compatible i N 1 := by
  intro x
  rw [one_mul,hN.quartic,form_eq,he.agrees]

theorem Represents.scale_h (hN : Represents e t N) (he : Registered e i) :
    (e.anchorH i : k)=N.det^2 * H (N *ᵥ incl e.anchor) := by
  simpa only [one_pow,one_mul,anchorH] using transform_six (hN.compatible he) e.anchor

theorem Represents.above (hN : Represents e t N) (he : Registered e i) :
    Above (N *ᵥ incl e.anchor) (e.anchorJ i : k) := by
  have hn : H (N *ᵥ incl e.anchor)≠0 := by
    intro hh
    have hm := hN.scale_h he
    rw [hh,mul_zero] at hm
    exact he.six (by exact_mod_cast hm)
  refine ⟨?_,hn,?_,?_,?_⟩
  · change Octic.Pull.F _=0
    rw [hN.quartic,form_eq,he.agrees,he.on_curve,Rat.cast_zero]
  · have h := twist_of_model i N 1 hN.unit one_ne_zero (hN.compatible he) e.anchor
    exact ((eq_div_iff (pow_ne_zero 7 hn)).mp h).symm
  · exact_mod_cast he.nonzero
  · exact_mod_cast he.regular

theorem Represents.anchor_value {ζ : k} (hN : Represents e t N) (he : Registered e i) :
    atLabel ζ (N *ᵥ incl e.anchor) none*(e.h:k)*(e.anchorH i:k) = 49*Row.value t e.L := by
  change 49*coords (N *ᵥ incl e.anchor)^2/H (N *ᵥ incl e.anchor)*(e.h:k)*(e.anchorH i:k)=_
  have hn : H (N *ᵥ incl e.anchor)≠0 := (hN.above he).six
  have hm := hN.label
  rw [←anchor_eq] at hm
  rw [hN.scale_h he,←hm]
  field_simp

end FctCubeSeven.KleinTensor.Entry

/-!
Fix the fourth root of an identity between rational functions
on the Klein quartic from one nonvanishing value. Everything is
homogeneous, so this argument does not require that two points
belong to a common affine chart. The prime ideal statement is an
Eisenstein argument with respect to the first coordinate.
-/

namespace FctCubeSeven.KleinLock

open MvPolynomial Octic
noncomputable section

variable {k : Type} [Field k]

private theorem prime_aux (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (x z : R) (hx : Prime x) (hz : Prime z) (hxz : ¬ x ∣ z) (hzx : ¬ z ∣ x) :
    Prime (Polynomial.C z*Polynomial.X^3+Polynomial.C (x^3)*Polynomial.X+
      Polynomial.C (x*z^3)) := by
  let g := Polynomial.C z*Polynomial.X^3+Polynomial.C (x^3)*Polynomial.X+
    Polynomial.C (x*z^3)
  have hz0 := hz.ne_zero
  have cf (n:ℕ) : g.coeff n =
      z*(if n=3 then 1 else 0)+x^3*(if 1=n then 1 else 0)+
        (if n=0 then x*z^3 else 0) := by
    simp only [g,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_C]
  have h3 : g.coeff 3=z := by rw [cf];norm_num
  have h1 : g.coeff 1=x^3 := by rw [cf];norm_num
  have h2 : g.coeff 2=0 := by rw [cf];norm_num
  have h0 : g.coeff 0=x*z^3 := by rw [cf];norm_num
  have hD : g.natDegree=3 := by
    apply le_antisymm
    · unfold g; compute_degree
    · exact Polynomial.le_natDegree_of_ne_zero (h3 ▸ hz0)
  have hp : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  change Prime g
  apply Irreducible.prime
  refine Polynomial.irreducible_of_eisenstein_criterion hp ?_ ?_ ?_ ?_ ?_
  · rwa [Polynomial.leadingCoeff,hD,h3,Ideal.mem_span_singleton]
  · intro n hn
    have hlt := Polynomial.coe_lt_degree.mp hn
    rw [hD] at hlt
    rw [Ideal.mem_span_singleton]
    interval_cases n
    · rw [h0];exact dvd_mul_right _ _
    · rw [h1];exact dvd_pow_self _ (by decide : (3:ℕ)≠0)
    · rw [h2];exact dvd_zero _
  · rw [←Polynomial.natDegree_pos_iff_degree_pos,hD]
    decide
  · rw [h0,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two,
      mul_dvd_mul_iff_left hx.ne_zero]
    exact fun hh => hxz (hx.dvd_of_dvd_pow hh)
  · intro d hd
    have he := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd
    have hdz := he 3
    have hdx := he 1
    rw [h3] at hdz
    rw [h1] at hdx
    exact (hz.irreducible.dvd_iff.mp hdz).resolve_right fun ha =>
      hzx (hz.dvd_of_dvd_pow (ha.dvd.trans hdx))

abbrev Ring (k : Type) [Field k] := MvPolynomial (Option Bool) k

def quad (k : Type) [Field k] : Ring k :=
  X (some true)*X none^3 + X (some false)^3*X none + X (some false)*X (some true)^3

theorem prime_quad (k : Type) [Field k] : Prime (quad k) := by
  rw [← MulEquiv.prime_iff (optionEquivLeft k Bool)]
  have hp := prime_aux (MvPolynomial Bool k) (X false) (X true) prime_X prime_X
    (by simp) (by simp)
  simpa only [quad,map_mul,map_add,map_pow,optionEquivLeft_X_none,optionEquivLeft_X_some] using hp

def point (v : Fin 3 → k) : Option Bool → k
  | some false => v 0
  | none => v 1
  | some true => v 2

def val (v : Fin 3 → k) : Ring k →ₐ[k] k := aeval (point v)

def Reg (f : (Fin 3 → k) → k) : Prop :=
  ∃ p : Ring k, ∀ v, val v p=f v

def On (v : Fin 3 → k) : Prop := klein (v 0) (v 1) (v 2)=0

theorem zero_iff (v : Fin 3 → k) : val v (quad k)=0 ↔ On v := by
  simp [val,quad,point,On,klein]
  ring_nf

theorem Reg.mul {f g : (Fin 3 → k) → k} (hf : Reg f) (hg : Reg g) :
    Reg (fun v => f v*g v) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun v => by rw [map_mul,hp,hq]⟩

variable [IsAlgClosed k]

theorem extension {b f : (Fin 3 → k) → k} (hb : Reg b) (hf : Reg f)
    {a : Fin 3 → k} (ha : On a) (hu : b a≠0)
    (h : ∀ v, On v → b v≠0 → f v=0) :
    ∀ v, On v → f v=0 := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨q,hq⟩ := hf
  let I : Ideal (Ring k) := Ideal.span {quad k}
  have hQ := prime_quad k
  have hI : I.IsPrime := (Ideal.span_singleton_prime hQ.ne_zero).mpr hQ
  have hi : quad k ∈ I := Ideal.mem_span_singleton.mpr dvd_rfl
  have he : ∀ v, On v → ∀ w ∈ I, val v w=0 := by
    intro v hv w hw
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hw
    rw [map_mul,(zero_iff v).mpr hv,zero_mul]
  have hg : p*q∈I := by
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
    intro u hu
    let v : Fin 3 → k := ![u (some false),u none,u (some true)]
    have eq : u=point v := by
      funext x
      cases x with
      | none => rfl
      | some b => cases b <;> rfl
    rw [eq] at hu ⊢
    have hv : On v := (zero_iff v).mp (hu _ hi)
    change val v (p*q)=0
    rw [map_mul,hp,hq]
    by_cases h0 : b v=0
    · rw [h0,zero_mul]
    · rw [h v hv h0,mul_zero]
  have hqI := (hI.mem_or_mem hg).resolve_left (fun hpI => hu ((hp a).symm.trans (he a ha p hpI)))
  intro v hv
  exact (hq v).symm.trans (he v hv q hqI)

variable [CharZero k]

theorem fourth {b f g : (Fin 3 → k) → k} (hb : Reg b) (hf : Reg f) (hg : Reg g)
    {a : Fin 3 → k} (ha : On a) (hu : b a≠0) (hn : f a≠0) (he : f a=g a)
    (h : ∀ v, On v → b v≠0 → f v^4=g v^4) :
    ∀ v, On v → f v=g v := by
  let d := fun v => (f v+g v)*(f v^2+g v^2)
  have hd : Reg d ∧ Reg (fun v => f v-g v) := by
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    refine ⟨⟨(p+q)*(p^2+q^2),?_⟩,⟨p-q,?_⟩⟩ <;> intro v <;>
      simp only [d,map_mul,map_add,map_pow,map_sub,hp,hq]
  have hn' : d a≠0 := by
    unfold d
    rw [←he,← two_mul,←two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hn) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn))
  have hs (v) (hv : On v) (ht : b v*d v≠0) : f v-g v=0 := by
    obtain ⟨hb',hd'⟩ := mul_ne_zero_iff.mp ht
    apply mul_left_cancel₀ hd'
    unfold d
    linear_combination h v hv hb'
  exact fun v hv => sub_eq_zero.mp (extension (hb.mul hd.1) hd.2 ha (mul_ne_zero hu hn') hs v hv)

end

end FctCubeSeven.KleinLock

/-!
For each embedding of the octic field this constructs a label
on the same Klein model, unique at the marked point, and a
fourth-power formula for its tangent cubic on the complete curve.
-/

namespace FctCubeSeven.KleinTensor.Entry

open Matrix Octic Octic.Pull Octic.Flex C5.Octic

variable {k : Type} [Field k] [CharZero k] {e : Entry} {i:Fin 10} {ζ t:k}
  {N : M k} {l:Idx}

structure Linked (e : Entry) (i:Fin 10) (ζ : k) (N : M k) (t : k) (l:Idx) : Prop where
  root : t^8=Row.value t e.T
  anchor : atLabel ζ (N *ᵥ incl e.anchor) l*(e.h:k)*(e.anchorH i:k)=49*Row.value t e.L
  nonzero : ∀ X : V k, e.form X=0 → H (N *ᵥ X)≠0 → atLabel ζ (N *ᵥ X) l≠0
  power : ∃ c:k, c≠0 ∧ ∀ X : V k, e.form X=0 → H (N *ᵥ X)≠0 →
    atLabel ζ (N *ᵥ X) l*H (N *ᵥ X)*(e.scale X)^2=c*(e.cub t X)^4

theorem Registered.link [IsAlgClosed k] (he : Registered e i) (hc : e.Checked)
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1)
    (ha : Above (N *ᵥ incl e.anchor) (e.anchorJ i:k))
    (ht : t^8=Row.value t e.T) : ∃ l:Idx, Linked e i ζ N t l := by
  obtain ⟨P,hP⟩ := hc.rep ht
  have hp := hP.above he
  obtain ⟨A,τ,a,_,hA,ha',hpa⟩ := KleinAlignment.transport hz hN (hP.compatible he)
    hP.unit e.anchor ha hp
  have hv (X:V k) : atLabel ζ (N *ᵥ X) (τ none)=atLabel ζ (P *ᵥ X) none := by
    rw [hpa,smul_mulVec,←mulVec_mulVec,label_scale_all _ _ _ _ ha',hA.perm]
  have hh (X:V k) : H (P *ᵥ X)=a^6*H (N *ᵥ X) := by
    rw [hpa,smul_mulVec,←mulVec_mulVec]
    simp only [H,Pi.smul_apply,smul_eq_mul,scale6,hA.six]
  have hn (X:V k) (hx:H (N *ᵥ X)≠0) : H (P *ᵥ X)≠0 := by
    rw [hh]
    exact mul_ne_zero (pow_ne_zero 6 ha') hx
  refine ⟨τ none,ht,?_,?_,?_⟩
  · rw [hv]
    exact hP.anchor_value he
  · intro X hX hx
    rw [hv]
    have hq : Octic.Pull.F (P *ᵥ X)=0 := (hP.quartic X).trans hX
    have hd : coords (P *ᵥ X)≠0 := no_zero _ _ _ hq (hn X hx)
    change 49*coords (P *ᵥ X)^2/H (P *ᵥ X)≠0
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) (hn X hx)
  · obtain ⟨μ,hμ,hm⟩ := hP.touch
    refine ⟨49*μ^2/a^6,div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hμ))
      (pow_ne_zero 6 ha'),?_⟩
    intro X hX hx
    rw [hv]
    change 49*coords (P *ᵥ X)^2/H (P *ᵥ X)*H (N *ᵥ X)*e.scale X^2=_
    rw [hh]
    field_simp
    have hs := congrArg (fun x:k => x^2) (hm X hX)
    linear_combination hs

theorem Linked.unique {s:k} (h : Linked e i ζ N t l) (h' : Linked e i ζ N s l)
    (hc : e.Checked) : t=s := by
  apply hc.identify h.root h'.root
  apply mul_left_cancel₀ (by norm_num : (49:k)≠0)
  rw [←h.anchor,←h'.anchor]

theorem Registered.links [IsAlgClosed k] (he : Registered e i) (hc : e.Checked)
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1)
    (ha : Above (N *ᵥ incl e.anchor) (e.anchorJ i:k))
    {S : Type} [Fintype S] (hs : Fintype.card S=8) (roots : S → k)
    (hr : ∀ s, roots s ^8=Row.value (roots s) e.T) (hi : Function.Injective roots) :
    ∃ σ : S ≃ Idx, ∀ s, Linked e i ζ N (roots s) (σ s) := by
  choose f hf using fun s => he.link hc hz hN ha (hr s)
  have hj : Function.Injective f := by
    intro s t hst
    apply hi
    have h := hf s
    rw [hst] at h
    exact h.unique (hf t) hc
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hj,by rw [hs];simp [Idx,ZMod.card]⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

theorem Linked.mark (h : Linked e i ζ N t l) (he : Registered e i)
    (hv : Above (N *ᵥ incl e.anchor) (e.anchorJ i:k))
    (hd : e.scale e.anchor≠0) : e.cub t (incl e.anchor)≠0 := by
  have ha : e.form (incl e.anchor:V k)=0 := by
    rw [form_eq,he.agrees,he.on_curve,Rat.cast_zero]
  have hs : e.scale (incl e.anchor:V k)≠0 := by
    have ht : e.scale (incl e.anchor:V k)=((e.scale e.anchor:ℚ):k) := by
      simp only [Entry.scale,Form3.val,incl]
      push_cast
      rfl
    rw [ht]
    exact_mod_cast hd
  have hn : H (N *ᵥ incl e.anchor)≠0 := hv.six
  obtain ⟨c,_,hc⟩ := h.power
  intro h0
  have hh := hc _ ha hn
  rw [h0,zero_pow (by decide : (4:ℕ)≠0),mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero (h.nonzero _ ha hn) hn) (pow_ne_zero 2 hs) hh

end FctCubeSeven.KleinTensor.Entry

namespace FctCubeSeven.KleinTensor

def record5 : Entry where
  T := ⟨123,30,-84,0,21,0,0,-2⟩
  A := ⟨⟨-1605389928203407302,543449886470509896,748189658051467776,-448697253191833980,20888261001288000,-17330293877401944,6090668770292226,19525882200426216⟩,
     ⟨-2994447637350,542175757308,2038153740984,-1047406285800,52121470464,-21581546364,5914080540,46315114524⟩,
     ⟨-13145877,5256360,5591772,-3622626,197550,-107046,80793,161724⟩⟩
  W := 2268699557446669032
  u := ⟨⟨⟨0,0,0,0,0,0,0,0⟩,
      ⟨4212036168984,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩⟩,
     ⟨⟨2268699557446669032,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩⟩,
     ⟨⟨-21718399949083298664,-16783645766080348008,3239001057478499208,1654243509079114128,-2296334726751373056,-1506931756105067712,-935767015482330360,-254971397453277456⟩,
      ⟨-6124016394972,2951845789788,1268530417728,-788503136652,283772450304,-117499530204,32198882940,18158058576⟩,
      ⟨96753048,75879048,-15406188,-5442528,11339776,7034636,4265744,1097992⟩⟩⟩
  v := ⟨⟨⟨-43328799078757678584,28515514348274862888,20496728342522672352,-14985805519928231352,1914673705407394848,223393762294404408,740539139049921960,748209256913641824⟩,
      ⟨-65180251520496,29067673536720,20591027284968,-15535063672632,1319626350000,-743846980968,472531803408,648552363480⟩,
      ⟨-24521364,-41654508,-3505068,6735932,-4985652,-2975868,-1914136,-720496⟩⟩,
     ⟨⟨2268699557446669032,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩⟩,
     ⟨⟨5061064723638442848,-4558779410487100848,1257646607479918656,-833983161458832,-93254480781305760,62245470505245552,-61221945716182440,-1465788586806432⟩,
      ⟨-44186685413724,20536553109240,20749065736644,-13478030118252,628669993140,-342575000460,322833390264,626277070692⟩,
      ⟨-9969540,-1260672,3110520,117208,-756756,-572516,-282240,-30968⟩⟩⟩
  w := ⟨⟨⟨-12042110318257200384,-6375535911074124648,3056017570189327296,-272826218773600632,-1082585960224605648,-674275386039465672,-400236100849197648,-67021919520873408⟩,
      ⟨60968215351512,-29067673536720,-20591027284968,15535063672632,-1319626350000,743846980968,-472531803408,-648552363480⟩,
      ⟨24521364,41654508,3505068,-6735932,4985652,2975868,1914136,720496⟩⟩,
     ⟨⟨2268699557446669032,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩,
      ⟨0,0,0,0,0,0,0,0⟩⟩,
     ⟨⟨37590085128108413880,6478798189792936392,-10497838861514089512,3832759160111666736,1919146887818855856,1580398090964486640,728105208279081192,-985616463542256⟩,
      ⟨50310701808696,-23488398899028,-22017596154372,14266533254904,-912442443444,460074530664,-355032273204,-644435129268⟩,
      ⟨-86783508,-74618376,12295668,5325320,-10583020,-6462120,-3983504,-1067024⟩⟩⟩
  a := ⟨⟨-4807219164771169998,-4642912103735038590,685859087223624384,523367564206188258,-390519964926413352,-271277586312144030,-186363323965074762,-54546212228030064⟩,
     ⟨-2711431413738,896438876868,183782476584,-686547188982,560305807488,58113112716,160281277848,35852901372⟩,
     ⟨24045282,18854190,-6102072,-2938140,2405556,1590462,1134054,287514⟩⟩
  b := ⟨⟨9502116928073164098,7777467214371319734,-1054449859475518884,-550341271912518162,954200132176670676,611383733311948794,378138448217899890,103946949496076184⟩,
     ⟨322375560714,-1174517004816,278252641800,652381254846,-213575869206,-40002452964,-101295595872,-19710370062⟩,
     ⟨-47636802,-40175937,8352567,5101974,-4870161,-3169098,-2113101,-581211⟩⟩
  c := ⟨⟨-4694897763301994100,-3134555110636281144,368590772251894500,26973707706329904,-563680167250257324,-340106146999804764,-191775124252825128,-49400737268046120⟩,
     ⟨2389055853024,278078127948,-462035118384,34165934136,-346729938282,-18110659752,-58985681976,-16142531310⟩,
     ⟨23591520,21321747,-2250495,-2163834,2464605,1578636,979047,293697⟩⟩
  F := ⟨0,-2,-2,0,6,0,3,-9,3,-1,0,3,0,-1,0⟩
  S := ⟨⟨-119965621841788804920341071291689558860997204510824875008,40610260737865937798623795580647646667135187994333097984,55909804843603825858591415586143336027260108917490581504,-33529701446489163451945701486283147818053059567780177920,1560912508662256901203974154616122022797985470820352000,-1295037078020119142365563890279842571581395278957285376,455136072317436408109392130583484246480845930200034304,1459106326152840812203226062531714953088827974001291264⟩,
     ⟨120525208976144224019422696026119438606170282302113971200,-21822337327352682607282160668610693939727235874803931136,-82034797501084019614042331011953370322829991742610812928,42157645338119788473350668625923762299068924257739673600,-2097866411642073275218141263804067998640492472782553088,868647811070545965520011617043871905687078914511525888,-238039157570994177433606058578958608476692784300103680,-1864163122150696478065657355654598618004905203679172608⟩,
     ⟨109824503349052510354627284873661498755713926072360949760,-43755499442820385454549803502199132543073128718036107264,-34100214968405218349335754039795340417385723257365016576,24904619227791085901526274965925996227412324517850519552,-703971541406677862442992343731871032281891447339978752,1507841483367740166563039033359173874022853964812460032,-462160178606416564164810014279256795583436864818725888,-1049019923182628985214693074910623783877068346695211008⟩,
     ⟨-284993942314381441189286057607812810120743233988769951232,113954417694888065072396133157749988274366929297239797760,121225928616491188846654846757029192717571344613056407552,-78536142188959959291402056608894217485563540475222895616,4282753695642067372678404086727984800051972635563340800,-2320686672253610447865008574375519417394904898742158336,1751538948782635025263509498248615924832189446444287488,3506069646540206042920993280293579416874741698374313984⟩,
     ⟨21009492138466812325980191127594348396355184940874232832,-1867631816614390382290555075998190000277789615836551168,-18063269778366802424957689910756418078323987364700818432,11797376740469337659299636660588650248307174188460220416,-692654925718876499909263531110904147616606052676531200,-138921213270940864207153699760834860029020706903011328,-185748588530808571243272924399318520712960271027621888,-496110025669820651765996452142157449579293048809068544⟩,
     ⟨-111582676175996959971720911262067233199143006957056223744,49060260603509065533291509666662023237552082340619073536,42114330016004410844342258343133164912936280160924408832,-30108311303543884845915023803877493020915108581197868032,1978456604729410622276037240975934663896446584264796160,-940840014596175347200695421694867549241485742536967168,855835320895276606789295662524731237416612117105208832,1339089497709031726021764938643453126447027313355993088⟩,
     ⟨11676991363238761095794280153913881837298879559023200768,0,0,0,0,0,0,0⟩,
     ⟨107740815226030785912928413041761860532113848634271681536,-76503053646427369677583880272506718550869164399479387136,-30888117177663070689474842558621130648137935489328535552,28237297509827392907005193450544301422921256663507872768,-2421365529062326017992664907348259287865374961610071040,698508347626359963288778434190714605202098498192107520,-1383944052992673525029973584836519188463263868066094592,-1324954567769479066305306728243318243685023333814675456⟩,
     ⟨158091625284097566599994525173009204990431782045619431936,-53722706266883226897187780466500379719649664941959464960,-74384635220087910019833220015666871612261831784664366080,46876023699721014042873415166302529820316768005117794304,-2438925794784776408131209616587690660621852298156800000,1374773692004282765735400236678149471579325703425025024,-873330548596532736223623539507720271755472870923986944,-2063613053813095970997276275411103098695758902728439808⟩,
     ⟨8683096133603358098580840893103717459154726843261814784,-7821342352779403767707813495242733425735005697913078784,2157701391140793123097626939731019342847748582497333248,-1430836466273735492770309641731445187564820014918656,-159993532137881332373407350848152507336793510759086080,106792430800976076324038565078319681726428839295292416,-105036404228731037310184094154376544450781105640619520,-2514803486178080563050847249103752147841198814099456⟩⟩
  N := ⟨⟨0,0,0,0,0,0,0,0⟩,
     ⟨1399554,-741123,-550587,399570,-22891,13998,-11095,-17703⟩,
     ⟨1399554,-741123,-550587,399570,-22891,13998,-11095,-17703⟩,
     ⟨-857136,278499,369156,-207090,15243,-5844,4290,9614⟩,
     ⟨-4782240,2384730,1955880,-1352220,83180,-42546,37254,60776⟩,
     ⟨273558,-117138,-65037,53580,-736,5292,-321,-1947⟩,
     ⟨359082,0,0,0,0,0,0,0⟩,
     ⟨4762476,-2649903,-1969692,1434618,-87837,40578,-43920,-64666⟩,
     ⟨-3611046,1871220,1357695,-997464,56468,-35226,27989,44105⟩,
     ⟨995934,-432462,-396648,257748,-14460,11598,-5114,-11256⟩⟩
  d := ⟨0,-93123248634,-93123248634,-32234970681,229226458176,-17908317045,128939882724,-333094697037,196991487495,-42979960908⟩
  q := ⟨⟨5585794215152659945957322072988963163877210260420245589900978369536,-1890879703891929012090411169442720599665305774043306433289758076928,-2603251328764668280011623459323224363014376462256698006375116832768,1561197362212599907261102635287344457392364829967403041950458480640,-72678621820038014071200029574613544976949908676761595621699584000,60299029903358205674405624537071037815876107565486537167470088192,-21191874812359417602927408623464399489528977538332401923360570368,-67938360596886645820111760979024861543453286855288367107262066688⟩,
     ⟨-4902005787753657679570060194739624081370612846547473743832174183424,577405094709921623290542834959498506046586985047162060477541420032,3598015505774864546356438364115794264943357248358298436294757201408,-1803948152088939568759722534068259925319895425904056584495913266176,87096243423588055112574335441477506961752346810514177153154238976,-30944320905685415991084012591960459342109057271221187058931322880,6713687690626011549827102731954926217245747814015852395554499072,79793827836979641615431165803288905639789468432836779439219690496⟩,
     ⟨-5263116508595537709984170541683935192429451636068413420293552191488,1889553319043713318333611768902983902469476438209955534169662059520,1766603686521377407779516018871932455887268103437662240899462084096,-1240803441579591942730111504911641842338689593130529111713144939520,33375560572146110711792713581288156678405295081667856204776446464,-69982990372276860549302828477698711827997138345968373876397316096,20409414906290482701436508305063351740882904643315600001266695680,52291491918515000290744754611951810850819551708435558203705781248⟩,
     ⟨9978518304216142851676108960490075464075544186160863506690187847168,-4119259360194855320523686876221984106249150052852234588524790872064,-4178372237719022392968443300276382284542517734344060644779101683712,2796595098350025817444623537999279626895365001364749687035407392768,-141463346709487068388508457564710295024942462630956694985667340288,83407104533319010148325633940281498270085822119123557313856622592,-63289102947210795253309225753800971993197033936559972556573087744,-123816418265260145971912850383766629277269971343403004479521591296⟩,
     ⟨-4528896105982450219332848842912658022549714153834418715478252119040,2492563651287156026581546614281846257438711929544776679873925332992,1501231675603550914401235110885918522085661848425366651716753303040,-1217182889488079588156971495299892440221180872810581593136092574720,94227134356777169493175538343202089778529239773376439862037148160,-27362103449440080797536211134273257115649006964710803028577168384,45964336470859233649086918703952468209316599455736927200250449408,54940534506135103803621955689908558394017866969564189182583882752⟩,
     ⟨1617995705164959615257745458399904942791851183598292228928816705536,-720361148498327933968052093131625863879902188110172243619439051776,-585315417273270504322048638178391861047635911325512926708700633088,446389765775666429924859581646328488968138616339186490770157636608,-39976037332629370739701216267174934873667717076398753037920221184,9727288108849831383285803958258693625472673995269906121701702656,-15136953604127853180643106159576803737651224409373862965043784192,-19790637195517103498302541386601711420454150559720393638543058944⟩⟩
  p := ⟨0,1,0⟩
  h := 977501
  L := ⟨-490374,-785457,-222021,40032,69390,80676,17091,-369⟩
  j := 25081168509654109345311272907383232593252316
  J := ⟨-35391095974818397916341418856882195075715668,17912834127297334369679811038142043149,903109586890140980955204360461757,1701118402089176743050000798,1217649249974176116453,423374104924254,72714105,5⟩
  l := 42646866210963
  I := ⟨-2101306794,794310426,922946367,-596874957,28650258,-20365947,11447100,26087519⟩

set_option maxHeartbeats 6000000 in
theorem record5_ok : record5.Checked :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end FctCubeSeven.KleinTensor

/-!
Identify the tensors for C5 with the rational twist and the actual
integral-basis cubic of the two-adic test. The scaling by 19949
is the same for every embedding and every point.
-/

namespace FctCubeSeven.KleinTensor

open C5.Octic NumberField

theorem record5_base : record5.Registered 4 ∧
    record5.scale record5.anchor ≠0 := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    norm_num [Entry.form,Form4.val,Octic.Pull.fi,Quartic,record5]
    ring
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem base_j : record5.anchorJ 4=97336/81 := by decide +kernel

theorem base_h : record5.anchorH 4≠0 := record5_base.1.six

theorem record5_root {k:Type} [Field k] {t:k} (h : Rel t) :
    t^8=Row.value t record5.T := by
  unfold C5.Octic.Rel at h
  norm_num [Row.value,record5]
  linear_combination h

theorem record5_cubic {K k : Type} [Field K] [NumberField K] [CommRing k]
    (θ:𝓞 K) (hθ:Rel θ) (ι:𝓞 K →+* k) (x y z:k) :
    record5.cub (ι θ) ![x,y,z]=19949*cubic θ hθ ι x y z := by
  have hm (n:ℕ) : 19949*ι (Row.actual θ hθ (coefficients n)) =
      Row.value (ι θ) (Row.scaled (coefficients n)) := by
    rw [←Row.value_map ι,Row.scale_eq,map_mul,map_ofNat]
  change Form3.val (Row.value (ι θ)) record5.N x y z=_
  unfold cubic cubicValue
  have hvals : record5.N =
      ⟨Row.scalar 0,Row.scaled (coefficients 1),Row.scaled (coefficients 1),
       Row.scaled (coefficients 2),ad (Row.scaled (coefficients 2)) (Row.scaled (coefficients 3)),
       ad (ad (ad (Row.scaled (coefficients 1)) (Row.scaled (coefficients 1)))
         (Row.scaled (coefficients 1))) (Row.scaled (coefficients 3)),
       Row.scaled (coefficients 4),Row.scaled (coefficients 5),
       Row.scaled (coefficients 6),Row.scaled (coefficients 7)⟩ := by rfl
  have ha (u v : Row) : Row.value (ι θ) (ad u v)=Row.value (ι θ) u+Row.value (ι θ) v := by
    simp only [Row.value,ad,Int.cast_add]
    ring
  rw [hvals]
  simp only [Form3.val,ha,←hm,Row.value_scalar,Int.cast_zero]
  ring

end FctCubeSeven.KleinTensor

/-!
The cubic attached to a labelled triangle agrees with the elliptic
descent coordinate, after division by a common cubic and normalization
at the base point. The fourth root is fixed on the entire Klein
quartic by its prime homogeneous ideal.
-/

namespace FctCubeSeven.KleinLock
open Matrix Octic Octic.Pull Octic.Flex
open KleinTensor Cyclic Cyclic.Family TripleTrace
open scoped Classical
noncomputable section

variable {k : Type} [Field k]

private def imageVec (B : M k) : V (Ring k) :=
  B.map MvPolynomial.C *ᵥ ![MvPolynomial.X (some false),MvPolynomial.X none,
    MvPolynomial.X (some true)]

private theorem val_c (v : V k) (a : k) : val v (MvPolynomial.C a)=a := by
  simp [val]

private theorem val_image (B : M k) (v : V k) (j : Fin 3) :
    val v (imageVec B j)=(B *ᵥ v) j := by
  simp [val,imageVec,mulVec,dotProduct,Fin.sum_univ_three,point]

private theorem reg_cub (e:Entry) (t:k) (B:M k) :
    Reg (fun v => e.cub t (B *ᵥ v)) := by
  refine ⟨Form3.val (fun r => MvPolynomial.C (C5.Octic.Row.value t r)) e.N
    (imageVec B 0) (imageVec B 1) (imageVec B 2),?_⟩
  intro v
  simp only [Entry.cub,Form3.val,map_add,map_mul,map_pow,val_c,val_image]

theorem reg_h : Reg (H (k:=k)) := by
  let x : Ring k := MvPolynomial.X (some false)
  let y : Ring k := MvPolynomial.X none
  let z : Ring k := MvPolynomial.X (some true)
  refine ⟨x^5*z+y^5*x+z^5*y-5*x^2*y^2*z^2,?_⟩
  intro v
  simp [H,phi6,val,x,y,z,point]

def numer (v : V k) : k := -4*U (v 0) (v 1) (v 2)

theorem reg_numer (A : M k) : Reg (fun v => numer (A *ᵥ v)) := by
  let x := imageVec A 0
  let y := imageVec A 1
  let z := imageVec A 2
  refine ⟨-4*(x^2*y+y^2*z+z^2*x+x*y*z),?_⟩
  intro v
  simp only [numer,U,x,y,z,map_mul,map_neg,map_ofNat,map_add,map_pow,val_image]

theorem reg_denom (A : M k) (c : k) :
    Reg (fun v => c*coords (A *ᵥ v)) := by
  refine ⟨MvPolynomial.C c*(imageVec A 0*imageVec A 1*imageVec A 2),?_⟩
  intro v
  simp only [coords,map_mul,val_c,val_image]

variable [CharZero k] {ζ : k} {l r : Idx}

def turn (ζ : k) (l r : Idx) (v : V k) := torsionX (projection ζ v l r)

theorem turn_value (hz:IsPrimitiveRoot ζ 7) (hl:l≠r) (v : V k) (hv:On v)
    (hn:H v≠0) :
    let w := mat ζ (code l r) *ᵥ v
    coords w≠0 ∧ numer w=turn ζ l r v*coords w := by
  have hw := word_ok hz (show Clean v from hv) (code l r)
  have hh : H (mat ζ (code l r) *ᵥ v)≠0 := by
    unfold H
    rw [(TripleTrace.compatible hz (code l r)).six]
    exact hn
  have hd : coords (mat ζ (code l r) *ᵥ v)≠0 := no_zero _ _ _ hw hh
  refine ⟨hd,?_⟩
  rw [turn,projection,ite_eq_right hl,value_eq hw,image_finite hw hd,torsionX]
  dsimp only [coords,numer,Cyclic.X] at *
  rw [sub_right_comm,sub_self,zero_sub,neg_mul,neg_mul,div_mul_cancel₀ _ hd]

variable [IsAlgClosed k]

private theorem lock (hz:IsPrimitiveRoot ζ 7) (hl:l≠r) (a : V k)
    (ha:On a) (han:H a≠0) (e:Entry) (B:M k) (t s c:k)
    (hp:turn ζ l r a*e.cub t (B *ᵥ a)≠0)
    (he:turn ζ l r a*e.cub t (B *ᵥ a)=c*e.cub s (B *ᵥ a))
    (h:∀ v, On v → H v≠0 →
      (turn ζ l r v*e.cub t (B *ᵥ v))^4=(c*e.cub s (B *ᵥ v))^4)
    (v:V k) (hv:On v) (hn:H v≠0) :
    turn ζ l r v*e.cub t (B *ᵥ v)=c*e.cub s (B *ᵥ v) := by
  let A := mat ζ (code l r)
  have h1 := (reg_numer A).mul (reg_cub e t B)
  have h2 := (reg_denom A c).mul (reg_cub e s B)
  obtain ⟨had,hat⟩ := turn_value hz hl a ha han
  obtain ⟨hvd,hvt⟩ := turn_value hz hl v hv hn
  apply mul_left_cancel₀ hvd
  have hs : numer (A *ᵥ v)*e.cub t (B *ᵥ v)=c*coords (A *ᵥ v)*e.cub s (B *ᵥ v) := by
    apply fourth reg_h h1 h2 ha han _ _ _ v hv
    · rw [show numer (A *ᵥ a)=_ from hat,mul_right_comm]
      exact mul_ne_zero hp had
    · rw [show numer (A *ᵥ a)=_ from hat,mul_right_comm,he,mul_right_comm c]
    · intro u hu hnu
      rw [show numer (A *ᵥ u)=_ from (turn_value hz hl u hu hnu).2,
        mul_right_comm,mul_right_comm c,mul_pow,mul_pow (c*_)]
      rw [h u hu hnu]
  rw [show numer (A *ᵥ v)=_ from hvt] at hs
  linear_combination hs

variable {e:Entry} {i:Fin 10} {N:M k} {t s u:k}

omit [IsAlgClosed k] in
private theorem powers (hz:IsPrimitiveRoot ζ 7) (hl:l≠r) (hN:Entry.Represents e u N)
    (ht : Entry.Linked e i ζ N t l) (hs : Entry.Linked e i ζ N s r) :
    ∃ d:k, d≠0 ∧ ∀ X:V k, e.form X=0 → H (N *ᵥ X)≠0 →
      (turn ζ l r (N *ᵥ X)*e.cub t X)^4=d*(e.cub s X)^4 := by
  obtain ⟨a,ha,h₁⟩ := ht.power
  obtain ⟨b,hb,h₂⟩ := hs.power
  refine ⟨12544*b/a,div_ne_zero (mul_ne_zero (by norm_num) hb) ha,?_⟩
  intro X hx hn
  have h : Clean (N *ᵥ X) := (hN.quartic X).trans hx
  have hm : turn ζ l r (N *ᵥ X)^4*atLabel ζ (N *ᵥ X) l=12544*atLabel ζ (N *ᵥ X) r :=
    (eq_div_iff (ht.nonzero X hx hn)).mp (Special.pair_ratio hz h hn l r hl)
  apply mul_left_cancel₀ ha
  calc
    _ = turn ζ l r (N *ᵥ X)^4 * (a*(e.cub t X)^4) := by ring
    _ = 12544*(b*(e.cub s X)^4) := by
      rw [←h₁ X hx hn,←h₂ X hx hn]
      linear_combination H (N *ᵥ X)*e.scale X^2 * hm
    _ = _ := by field_simp

theorem coordinate (hz:IsPrimitiveRoot ζ 7) (hl:l≠r) (hN:Entry.Represents e u N)
    (ht : Entry.Linked e i ζ N t l) (hs : Entry.Linked e i ζ N s r)
    (he : Entry.Registered e i) (hd : e.scale e.anchor≠0)
    (X:V k) (hx:e.form X=0) (hn:H (N *ᵥ X)≠0) :
    turn ζ l r (N *ᵥ X)*e.cub t X =
      (turn ζ l r (N *ᵥ incl e.anchor)*e.cub t (incl e.anchor)/e.cub s (incl e.anchor))*
        e.cub s X := by
  let p : V k := incl e.anchor
  let a := N *ᵥ p
  let B := N⁻¹
  have hi (v:V k) : N *ᵥ (B *ᵥ v)=v := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN.unit),one_mulVec]
  have hj (v:V k) : B *ᵥ (N *ᵥ v)=v := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN.unit),one_mulVec]
  have hf : e.form p=0 := by
    unfold p
    rw [Entry.form_eq,he.agrees,he.on_curve,Rat.cast_zero]
  have hv := hN.above he
  have ha : On a := hv.quartic
  have han : H a≠0 := hv.six
  have hc : e.cub s p≠0 := hs.mark he hv hd
  let c := turn ζ l r a*e.cub t p/e.cub s p
  obtain ⟨d,hd',hm⟩ := powers hz hl hN ht hs
  have hy : turn ζ l r a*e.cub t p≠0 := by
    intro h
    have hh := hm _ hf han
    rw [show turn ζ l r (N *ᵥ p)*e.cub t p=0 from h,zero_pow (by decide : (4:ℕ)≠0)] at hh
    exact mul_ne_zero hd' (pow_ne_zero 4 hc) hh.symm
  have hc' : c^4=d := by
    unfold c a
    rw [div_pow,hm _ hf han,mul_div_cancel_right₀ _ (pow_ne_zero 4 hc)]
  have hp : turn ζ l r a*e.cub t (B *ᵥ a)≠0 := by
    unfold a
    rw [hj]
    exact hy
  have hu : turn ζ l r a*e.cub t (B *ᵥ a)=c*e.cub s (B *ᵥ a) := by
    unfold c a
    rw [hj,div_mul_cancel₀ _ hc]
  have h (v:V k) (hv:On v) (hnv:H v≠0) :
      (turn ζ l r v*e.cub t (B *ᵥ v))^4=(c*e.cub s (B *ᵥ v))^4 := by
    have hf' : e.form (B *ᵥ v)=0 := by rw [←hN.quartic,hi];exact hv
    have ht' := hm _ hf' (by rw [hi];exact hnv)
    rw [hi] at ht'
    rw [ht',mul_pow c,hc']
  have hx' : On (N *ᵥ X) := (hN.quartic X).trans hx
  have herr := lock hz hl a ha han e B t s c hp hu h _ hx' hn
  rw [hj] at herr
  exact herr

end
end FctCubeSeven.KleinLock

/-!
The octic coordinates of the fifth twist in Poonen, Schaefer
and Stoll. The two selected dyadic fibres contain no flexes,
as checked by polynomial identities on the two lines.
-/

namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Pull FctCubeSeven.Octic.Flex NumberField
open FctCubeSeven.KleinTensor

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k]
  {θ:𝓞 K} {N:M k} {ζ t:k}

def basePoint (k:Type) [Field k] : V k := ![0,1,0]

omit [CharZero k] in
theorem anchor_eq : (incl record5.anchor : V k) = basePoint k := by
  rw [Entry.anchor_eq]
  change ![((0:ℤ):k),((1:ℤ):k),((0:ℤ):k)]= ![0,1,0]
  norm_num

omit [CharZero k] in
theorem equation (v:V k) : record5.form v=Two.F (v 0) (v 1) (v 2) := by
  norm_num [Entry.form,Form4.val,record5,Two.F,Two.A,Two.B,Two.D]
  ring

def hessian (x y z:k) : M k :=
  sym (-12*x*y-12*x*z+12*y*z) (18*x*y-18*x*z+18*y*z) (6*x*y-6*x*z-6*y*z)
    (-6*x^2+12*x*z+9*y^2-18*y*z+3*z^2)
    (-6*x^2+12*x*y-9*y^2+6*y*z-3*z^2)
    (6*x^2-18*x*y+6*x*z+9*y^2-3*z^2)

theorem hessian_eq (hN : Entry.Represents record5 t N) (v:V k) :
    hessian (v 0) (v 1) (v 2)=FctCubeSeven.Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (hessian (v 0) (v 1) (v 2)) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,equation,Pi.add_apply,Pi.sub_apply,hessian,form_sym,
    Two.F,Two.A,Two.B,Two.D]
  ring

set_option maxHeartbeats 1000000 in
private theorem resultant {x z:k} (hx:x=1 ∨ x= -1) (hf:Two.F x 1 z=0) :
    (hessian x 1 z).det ≠ 0 := by
  intro h
  simp [hessian,det_fin_three,sym] at h
  unfold Two.F Two.A Two.B Two.D at hf
  rcases hx with rfl|rfl
  · have he : (11626416:k)=0 := by
      linear_combination
        (483840*z^5-1700514*z^4+1597536*z^3+887004*z^2-2290032*z+24090966)*hf +
        (17920*z^2-18182*z+9233)*h
    norm_num at he
  · have he : (56784897072:k)=0 := by
      linear_combination
        (40018320*z^5-798468354*z^4+161444880*z^3+18001548*z^2-133896240*z+1226178054)*hf +
        (2223240*z-14716153)*h
    norm_num at he

theorem away (hN : Entry.Represents record5 t N) {x z:k} (hx:x=1 ∨ x= -1)
    (hf:Two.F x 1 z=0) : H (N *ᵥ ![x,1,z]) ≠0 := by
  intro h
  have he : six (hessian x 1 z)=0 := by
    change six (hessian (![x,1,z] 0) (![x,1,z] 1) (![x,1,z] 2))=0
    rw [hessian_eq hN,six_mat,six_D,h,mul_zero]
  exact div_ne_zero (neg_ne_zero.mpr (resultant hx hf)) (by norm_num : (54:k)≠0) he

theorem above (hN : Entry.Represents record5 t N) :
    Above (N *ᵥ basePoint k) (97336/81:k) := by
  have h := hN.above record5_base.1
  rw [anchor_eq,base_j] at h
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

noncomputable def restrict (f:K →ₐ[ℚ] k) : 𝓞 K →+* k :=
  f.toRingHom.comp (algebraMap (𝓞 K) K)

structure Geometry (θ : 𝓞 K) (ζ : k) (N:M k) (σ : (K →ₐ[ℚ] k) ≃ Idx) : Prop where
  witness : ∃ t:k, Entry.Represents record5 t N
  labels : ∀ s, Entry.Linked record5 4 ζ N (s (θ:K)) (σ s)

theorem make [IsAlgClosed k] (hθ:FctCubeSeven.C5.Octic.Rel θ) (P:PowerBasis ℚ K)
    (hp:P.gen=(θ:K)) (hd:P.dim=8) (hz:IsPrimitiveRoot ζ 7) :
    ∃ (N:M k) (σ : (K →ₐ[ℚ] k) ≃ Idx), Geometry θ ζ N σ := by
  classical
  let _ : Fintype (K →ₐ[ℚ] k) := PowerBasis.AlgHom.fintype P
  have hh : Fintype.card (K →ₐ[ℚ] k)=8 := by
    rw [Fintype.card_eq_nat_card,AlgHom.natCard_of_powerBasis P
      (Algebra.IsSeparable.isSeparable _ _) (IsAlgClosed.splits _),hd]
  have hi : Function.Injective (fun s : K →ₐ[ℚ] k => s (θ:K)) := by
    intro f g he
    apply P.algHom_ext
    rw [hp]
    exact he
  have hr (s : K →ₐ[ℚ] k) : s (θ:K)^8=FctCubeSeven.C5.Octic.Row.value (s (θ:K)) record5.T :=
    record5_root (hθ.map (restrict s))
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (by rw [hh];decide : 0<Fintype.card (K →ₐ[ℚ] k))
  obtain ⟨N,hN⟩ := record5_ok.rep (hr s)
  have hc := record5_base.1
  obtain ⟨σ,hσ⟩ := hc.links record5_ok hz (hN.compatible hc) (hN.above hc) hh _ hr hi
  exact ⟨N,σ,⟨_,hN⟩,hσ⟩

end FctCubeSeven.C5.Realization

/-!
Sign and labelling of the descent coordinates. The first theorem
works for every field automorphism, in particular for the actions
of both absolute Galois groups needed for the comparison.
-/

namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Pull FctCubeSeven.Octic.Flex NumberField
open FctCubeSeven.KleinTensor Cyclic Cyclic.Family
open scoped Classical

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k]
  {θ:𝓞 K} {N:M k} {ζ:k} {σ:(K →ₐ[ℚ] k) ≃ Idx}

theorem Geometry.equivariant (h:Geometry θ ζ N σ) (g:k≃+*k) (s t : K →ₐ[ℚ] k)
    (he:g (s (θ:K))=t (θ:K)) :
    g (atLabel ζ (N *ᵥ basePoint k) (σ s))=atLabel ζ (N *ᵥ basePoint k) (σ t) := by
  have ha := (h.labels s).anchor
  have hb := (h.labels t).anchor
  rw [anchor_eq] at ha hb
  have hc := congrArg g.toRingHom ha
  rw [map_mul,map_mul,map_intCast,map_ratCast,map_mul,map_ofNat,Octic.Row.value_map] at hc
  have hm : g.toRingHom (s (θ:K))=t (θ:K) := he
  rw [hm,←hb] at hc
  have hh : (record5.h:k)≠0 := Int.cast_ne_zero.mpr record5_ok.nz.2.2.1
  have h6 : (record5.anchorH 4:k)≠0 := by exact_mod_cast base_h
  exact mul_right_cancel₀ hh (mul_right_cancel₀ h6 hc)

theorem Geometry.base (h:Geometry θ ζ N σ) :
    Above (N *ᵥ basePoint k) (97336/81:k) := by
  obtain ⟨_,hv⟩ := h.witness
  exact above hv

theorem Geometry.base_ok (h:Geometry θ ζ N σ) :
    Compatible 4 N 1 ∧ N.det≠0 := by
  obtain ⟨_,hv⟩ := h.witness
  exact ⟨hv.compatible record5_base.1,hv.unit⟩

theorem Geometry.clean (h:Geometry θ ζ N σ) {x y z : k} (hf:Two.F x y z=0) :
    Clean (N *ᵥ ![x,y,z]) := by
  obtain ⟨_,hv⟩ := h.witness
  change FctCubeSeven.Octic.Pull.F _=0
  rw [hv.quartic,equation]
  exact hf

theorem Geometry.fibre (h:Geometry θ ζ N σ) {x z : k} (hx:x=1 ∨ x= -1) (hf:Two.F x 1 z=0) :
    H (N *ᵥ ![x,1,z])≠0 := by
  obtain ⟨_,hv⟩ := h.witness
  exact away hv hx hf

theorem Geometry.turn_ne (h:Geometry θ ζ N σ) (hz:IsPrimitiveRoot ζ 7)
    {s t : K →ₐ[ℚ] k} (hst:s≠t) {x y z:k} (hf:Two.F x y z=0) (hn:H (N *ᵥ ![x,y,z])≠0) :
    torsionX (projection ζ (N *ᵥ ![x,y,z]) (σ s) (σ t))≠0 := by
  have hv : record5.form ![x,y,z]=0 := by rw [equation];exact hf
  have hu := (h.labels s).nonzero _ hv hn
  have ht := (h.labels t).nonzero _ hv hn
  have hh := Special.pair_ratio hz (h.clean hf) hn _ _ (σ.injective.ne hst)
  intro hq
  rw [hq,zero_pow (by decide : (4:ℕ)≠0)] at hh
  exact div_ne_zero (mul_ne_zero (by norm_num) ht) hu hh.symm

variable [IsAlgClosed k]

theorem Geometry.coordinate (h:Geometry θ ζ N σ) (hz:IsPrimitiveRoot ζ 7) (hθ:Octic.Rel θ)
    {s t : K →ₐ[ℚ] k} (hst:s≠t) {x y z:k} (hf:Two.F x y z=0) (hn:H (N *ᵥ ![x,y,z])≠0) :
    torsionX (projection ζ (N *ᵥ ![x,y,z]) (σ s) (σ t)) * Octic.cubic θ hθ (restrict s) x y z =
      torsionX (projection ζ (N *ᵥ basePoint k) (σ s) (σ t)) * Octic.cubic θ hθ (restrict t) x y z := by
  obtain ⟨_,hv⟩ := h.witness
  have hu : record5.form ![x,y,z]=0 := by rw [equation];exact hf
  have hc := KleinLock.coordinate hz (σ.injective.ne hst) hv (h.labels s) (h.labels t)
    record5_base.1 record5_base.2 _ hu hn
  have hr (i:K →ₐ[ℚ] k) (a b c:k) :
      record5.cub (i (θ:K)) ![a,b,c]=19949*Octic.cubic θ hθ (restrict i) a b c :=
    record5_cubic θ hθ (restrict i) a b c
  rw [anchor_eq] at hc
  unfold basePoint KleinLock.turn at hc
  simp only [hr,Octic.cubic_base] at hc
  rw [mul_div_cancel_right₀ _ (by norm_num : (19949:k)*18≠0)] at hc
  apply mul_left_cancel₀ (by norm_num : (19949:k)≠0)
  unfold basePoint
  linear_combination hc

end FctCubeSeven.C5.Realization

/-!
The two actual rational-over-dyadics points used in the octic
comparison give degree-zero divisors on the Klein model. Their
signed products on the ordered elliptic projections are exactly
the quotients of the integral cubic evaluations.
-/

namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Pull FctCubeSeven.Octic.Flex NumberField
open FctCubeSeven.KleinTensor Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k]
  {θ:𝓞 K} {N:M k} {ζ:k} {σ:(K →ₐ[ℚ] k) ≃ Idx}

def source (N:M k) (x z:k) : Divisor k :=
  [(N *ᵥ ![x,1,z],true),(N *ᵥ basePoint k,false)]

omit [CharZero k] in
theorem source_degree (N:M k) (x z:k) : weight (source N x z)=0 := by
  simp [source,KleinDiv.Fibre.weight]

theorem source_period (ζ:k) (N:M k) (x z:k) (i j:Idx) :
    periods ζ (source N x z) i j=edge ζ (N *ᵥ ![x,1,z]) (N *ᵥ basePoint k) i j := by
  simp [periods,total,signedSum,push,source,edge,sub_eq_add_neg]

theorem Geometry.away (h:Geometry θ ζ N σ) {x z:k} (hx:x=1 ∨ x= -1) (hf:Two.F x 1 z=0) :
    Away (source N x z) := by
  intro p hp
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact ⟨h.clean hf,h.fibre hx hf⟩
  · exact ⟨h.base.quartic,h.base.six⟩

theorem Geometry.mark_ne (h:Geometry θ ζ N σ) (hz:IsPrimitiveRoot ζ 7)
    {s t : K →ₐ[ℚ] k} (hst:s≠t) :
    torsionX (projection ζ (N *ᵥ basePoint k) (σ s) (σ t))≠0 := by
  apply h.turn_ne hz hst
  · simp [Two.F,Two.A,Two.B,Two.D]
  · exact h.base.six

theorem source_pair (ζ:k) (N:M k) (x z:k) {i j:Idx} (h:i≠j) :
    dpair ζ i j (source N x z)=
      torsionX (projection ζ (N *ᵥ ![x,1,z]) i j) /
        torsionX (projection ζ (N *ᵥ basePoint k) i j) := by
  simp [source,dpair,mulAt,divImage,projection,h,div_eq_mul_inv]

variable [IsAlgClosed k]

theorem Geometry.pair (h:Geometry θ ζ N σ) (hz:IsPrimitiveRoot ζ 7) (hθ:Octic.Rel θ)
    {s t : K →ₐ[ℚ] k} (hst:s≠t) {x z:k} (hx:x=1 ∨ x= -1) (hf:Two.F x 1 z=0)
    (hn:Octic.cubic θ hθ (restrict s) x 1 z≠0) :
    dpair ζ (σ s) (σ t) (source N x z)=
      Octic.cubic θ hθ (restrict t) x 1 z / Octic.cubic θ hθ (restrict s) x 1 z := by
  rw [source_pair _ _ _ _ (σ.injective.ne hst),div_eq_div_iff (h.mark_ne hz hst) hn,
    mul_comm (Octic.cubic θ hθ (restrict t) x 1 z)]
  exact h.coordinate hz hθ hst hf (h.fibre hx hf)

end
end FctCubeSeven.C5.Realization

/-!
The three oriented elliptic projections around each triangle of
labels telescope on degree-zero divisors. Their pointwise equations
are initially only fourth-power identities. Primality of the Klein
equation makes the discrepancy constant in the point; degree zero
then removes this constant, including its sign.
-/

namespace FctCubeSeven.Cyclic.Special

open scoped Matrix
open Family KleinDiv.Fibre TripleTrace Octic Octic.Flex
open FctCubeSeven.Cyclic.Norm (Vec)
open FctCubeSeven.KleinLock
open scoped Classical
noncomputable section

variable {k : Type} [Field k] {D : Divisor k} {ζ : k}

private def Ratio (f : Vec k → k) : Prop :=
  ∃ p q : Vec k → k, Reg p ∧ Reg q ∧
    ∀ v, On v → Pull.H v≠0 → q v≠0 ∧ p v=f v*q v ∧ f v≠0

private theorem regular_const (c : k) : Reg (fun _ : Vec k => c) :=
  ⟨MvPolynomial.C c,fun v => by simp [val]⟩

private theorem Ratio.one : Ratio (fun _ : Vec k => (1:k)) :=
  ⟨_,_,regular_const 1,regular_const 1,fun _ _ _ => ⟨one_ne_zero,(one_mul _).symm,one_ne_zero⟩⟩

private theorem Ratio.mul {f g : Vec k → k} (hf : Ratio f) (hg : Ratio g) :
    Ratio (fun v => f v*g v) := by
  obtain ⟨p,q,hp,hq,hf⟩ := hf
  obtain ⟨r,s,hr,hs,hg⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hs,?_⟩
  intro v hv hn
  obtain ⟨ha,hb,hc⟩ := hf _ hv hn
  obtain ⟨hd,he,hj⟩ := hg _ hv hn
  exact ⟨mul_ne_zero ha hd,by rw [hb,he,mul_mul_mul_comm],mul_ne_zero hc hj⟩

private theorem mult (f g : Vec k → k) (D : Divisor k) :
    mulAt f D*mulAt g D=mulAt (fun x => f x*g x) D := by
  induction D with
  | nil => simp [mulAt]
  | cons p D ih =>
    obtain ⟨x,e⟩ := p
    cases e <;> simp only [mulAt,List.map_cons,List.prod_cons,Bool.false_eq_true,
      ite_false,ite_true,mul_inv] at ih ⊢ <;> rw [←ih] <;> ac_rfl

private theorem fixed_product (c:k) (hc:c≠0) (D:Divisor k) :
    mulAt (fun _ => c) D=c^weight D := by
  induction D with
  | nil => simp [mulAt,KleinDiv.Fibre.weight]
  | cons p D ih =>
    obtain ⟨x,e⟩ := p
    cases e <;> simp only [mulAt,KleinDiv.Fibre.weight,List.map_cons,List.prod_cons,List.sum_cons,
      Bool.false_eq_true,ite_false,ite_true,zpow_add₀ hc,zpow_neg,zpow_one] at ih ⊢ <;>
      rw [ih]

variable [CharZero k]

private theorem sharp_turn (hz:IsPrimitiveRoot ζ 7) {i j:Idx} (h:i≠j)
    (v : Vec k) (hv : On v) (hn : Pull.H v≠0) : turn ζ i j v≠0 := by
  have hs := (sharp_iff (word_ok hz (show Clean v from hv) (code i j))).mpr
    (by rw [(TripleTrace.compatible hz (code i j)).six];exact hn)
  rw [turn,projection,ite_eq_right h]
  exact torsionX_ne hs.finite hs.seven

private theorem label_ne (hz:IsPrimitiveRoot ζ 7) {i j:Idx} (h:i≠j)
    (v : Vec k) (hv : On v) (hn : Pull.H v≠0) : atLabel ζ v i≠0 := by
  intro he
  have hp := pair_ratio hz (show Clean v from hv) hn i j h
  rw [he,div_zero] at hp
  exact pow_ne_zero 4 (sharp_turn hz h v hv hn) hp

private theorem ratio_turn (hz:IsPrimitiveRoot ζ 7) {i j:Idx} (h:i≠j) :
    Ratio (turn ζ i j) := by
  let A := mat ζ (code i j)
  have hr : Reg (fun v => KleinTensor.coords (A *ᵥ v)) := by
    simpa only [one_mul] using reg_denom A 1
  refine ⟨_,_,reg_numer A,hr,?_⟩
  intro v hv hn
  obtain ⟨hd,he⟩ := turn_value hz h v hv hn
  exact ⟨hd,he,sharp_turn hz h v hv hn⟩

private theorem dpair_turn (ζ:k) {i j:Idx} (h:i≠j) (D:Divisor k) :
    dpair ζ i j D=mulAt (turn ζ i j) D := by
  rw [dpair,mulAt_image]
  apply mulAt_equal
  intro p _
  rw [turn,projection,ite_eq_right h]

variable [IsAlgClosed k]

private theorem Ratio.equal {f g : Vec k → k} (hf : Ratio f) (hg : Ratio g)
    (c:k) (h : ∀ v, On v → Pull.H v≠0 → f v^4=c*g v^4)
    (hD:Away D) (hd:weight D=0) : mulAt f D=mulAt g D := by
  obtain ⟨p,q,hp,hq,hf⟩ := hf
  obtain ⟨r,s,hr,hs,hg⟩ := hg
  by_cases hnil : D=[]
  · rw [hnil];simp [mulAt]
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil D hnil
  have hv := hD z hz
  let a := z.1
  let u := f a/g a
  obtain ⟨ha,hb,hc⟩ := hf a hv.1 hv.2
  obtain ⟨hj,hk,hl⟩ := hg a hv.1 hv.2
  have hu : u≠0 := div_ne_zero hc hl
  have he : f a=u*g a := (div_mul_cancel₀ _ hl).symm
  have hh : u^4=c := by
    rw [show u=f a/g a from rfl,div_pow,h a hv.1 hv.2,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 hl)]
  have heq (v : Vec k) (ho : On v) :
      p v*s v=u*r v*q v := by
    apply fourth reg_h (hp.mul hs) (((regular_const u).mul hr).mul hq)
      (show On a from hv.1) hv.2 _ _ _ v ho
    · rw [hb]
      exact mul_ne_zero (mul_ne_zero hc ha) hj
    · rw [hb,hk,he]
      ring
    · intro w hw hnw
      rw [(hf w hw hnw).2.1,(hg w hw hnw).2.1]
      simp only [mul_pow,hh,h w hw hnw]
      ring
  have hvv : mulAt f D=mulAt (fun x => u*g x) D := by
    apply mulAt_equal
    intro v hvin
    obtain ⟨ho,hn⟩ := hD v hvin
    obtain ⟨hq',hp',_⟩ := hf _ ho hn
    obtain ⟨hs',hr',_⟩ := hg _ ho hn
    have hx := heq _ ho
    rw [hp',hr'] at hx
    apply mul_right_cancel₀ (mul_ne_zero hq' hs')
    linear_combination hx
  rw [hvv,← mult (fun _ => u) g D,fixed_product _ hu,hd,zpow_zero,one_mul]

theorem dpair_triangle (hz:IsPrimitiveRoot ζ 7) (hD:Away D) (hd:weight D=0)
    (i l j:Idx) (hil:i≠l) (hlj:l≠j) (hij:i≠j) :
    dpair ζ i l D*dpair ζ l j D=dpair ζ i j D := by
  rw [dpair_turn _ hil,dpair_turn _ hlj,dpair_turn _ hij,mult]
  refine ((ratio_turn hz hil).mul (ratio_turn hz hlj)).equal (ratio_turn hz hij) 12544 ?_ hD hd
  intro v hv hn
  have hi := label_ne hz hil v hv hn
  have hl := label_ne hz hlj v hv hn
  rw [mul_pow,turn,turn,turn,pair_ratio hz hv hn _ _ hil,pair_ratio hz hv hn _ _ hlj,
    pair_ratio hz hv hn _ _ hij]
  field_simp

theorem dpair_reverse (hz:IsPrimitiveRoot ζ 7) (hD:Away D) (hd:weight D=0)
    (i j:Idx) (hij:i≠j) : dpair ζ i j D*dpair ζ j i D=1 := by
  rw [dpair_turn _ hij,dpair_turn _ hij.symm,mult]
  have h1 : mulAt (fun _ => (1:k)) D=1 := by rw [fixed_product _ one_ne_zero,hd,zpow_zero]
  refine Eq.trans ?_ h1
  refine ((ratio_turn hz hij).mul (ratio_turn hz hij.symm)).equal Ratio.one (12544^2) ?_ hD hd
  intro v hv hn
  have hi := label_ne hz hij v hv hn
  have hj := label_ne hz hij.symm v hv hn
  rw [mul_pow,turn,turn,pair_ratio hz hv hn _ _ hij,pair_ratio hz hv hn _ _ hij.symm,one_pow]
  field_simp

end
end FctCubeSeven.Cyclic.Special

/-!
Two genuine source divisors for the fifth twist. Their ordered
pair products are independent modulo the global classes. This
version works directly with an equivariant multiplicative triangle
of square roots, so no preselected system of eight roots is needed.
-/

namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Pull FctCubeSeven.Octic.Flex NumberField
open IsDedekindDomain Cyclic.Special KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {K L:Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra ℚ_[2] L]
  {θ:𝓞 K} {N:M L} {ζ:L} {σ:(K →ₐ[ℚ] L) ≃ Idx}

def ordinate (L:Type) [Field L] [Algebra ℚ_[2] L] (w:ℤ_[2]) :=
  3+16*algebraMap ℚ_[2] L (w:ℚ_[2])

def translate (g:Gal(L/ℚ_[2])) (s:K →ₐ[ℚ] L) : K →ₐ[ℚ] L :=
  (g.toRingHom.comp s.toRingHom).toRatAlgHom

def ProductLift (ζ:L) (σ:(K →ₐ[ℚ] L) ≃ Idx) (U V:Divisor L) (x:K) (b c:Bool) : Prop :=
  ∃ u : (K →ₐ[ℚ] L) → (K →ₐ[ℚ] L) → L,
    (∀ s, u s s=1) ∧ (∀ s t r, u s t*u t r=u s r) ∧
    (∀ s t, s≠t → t x/s x*(if b then dpair ζ (σ s) (σ t) U else 1)*
      (if c then dpair ζ (σ s) (σ t) V else 1)=(u s t)^2) ∧
    ∀ g:Gal(L/ℚ_[2]), ∀ s t, g (u s t)=u (translate g s) (translate g t)

omit [CharZero L] in
private theorem transport_f (w:ℤ_[2]) (x:ℤ_[2]) (hf:Two.F x 1 (3+16*w)=0) :
    Two.F (algebraMap ℚ_[2] L (x:ℚ_[2])) 1 (ordinate L w)=0 := by
  let i := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  have he : Two.F (i x) 1 (3+16*i w)=0 := by
    unfold Two.F Two.A Two.B Two.D at hf ⊢
    simpa only [map_add,map_sub,map_mul,map_neg,map_one,map_zero,map_pow,map_ofNat]
      using congrArg i hf
  exact he

variable [IsAlgClosure ℚ_[2] L]

theorem Geometry.separation (h:Geometry θ ζ N σ) (hz:IsPrimitiveRoot ζ 7) (hθ:Octic.Rel θ)
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) :
    ∃ w z:ℤ_[2],
      let U := source N 1 (ordinate L w)
      let V := source N (-1) (ordinate L z)
      Two.F 1 1 (ordinate L w)=0 ∧ Two.F (-1) 1 (ordinate L z)=0 ∧
      weight U=0 ∧ weight V=0 ∧ Away U ∧ Away V ∧
      ∀ x:K, x≠0 → IsSquare (Algebra.norm ℚ x) →
        (∀ p:HeightOneSpectrum (𝓞 K), (42:𝓞 K) ∉ p.asIdeal → IsSquare (p.valuation K x)) →
        ∀ b c:Bool, ProductLift ζ σ U V x b c →
        b=false ∧ c=false ∧ ∃ q:ℚ, q≠0 ∧ IsSquare (x*(q:K)) := by
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨w,z,hw,hz',hn,hind⟩ := Octic.global_test θ hθ P hp hd L
  have hwL : Two.F 1 1 (ordinate L w)=0 := by
    simpa only [PadicInt.coe_one,map_one] using transport_f (L:=L) _ _ hw
  have hzL : Two.F (-1) 1 (ordinate L z)=0 := by
    simpa only [PadicInt.coe_neg,PadicInt.coe_one,map_neg,map_one] using transport_f (L:=L) _ _ hz'
  let U := source N 1 (ordinate L w)
  let V := source N (-1) (ordinate L z)
  refine ⟨w,z,hwL,hzL,source_degree _ _ _,source_degree _ _ _,h.away (.inl rfl) hwL,
    h.away (.inr rfl) hzL,?_⟩
  intro x hx hm hs b c hu
  obtain ⟨u,hdiag,htri,hpow,hgal⟩ := hu
  let o := σ.symm none
  let f (s:K →ₐ[ℚ] L) := Octic.testValue θ hθ s 1 w
  let g (s:K →ₐ[ℚ] L) := Octic.testValue θ hθ s (-1) z
  let d (s:K →ₐ[ℚ] L) := s x*(if b then f s else 1)*(if c then g s else 1)
  have dn (s:K →ₐ[ℚ] L) : d s≠0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero s).mpr hx) (by split;exact (hn s).1;exact one_ne_zero))
      (by split;exact (hn s).2;exact one_ne_zero)
  have un (s:K →ₐ[ℚ] L) : u o s≠0 :=
    left_ne_zero_of_mul ((htri o s o).trans_ne ((hdiag o).trans_ne one_ne_zero))
  have quot (s t:K →ₐ[ℚ] L) : u o t/u o s=u s t := by
    rw [div_eq_iff (un s),mul_comm,htri]
  apply hind x hx hm hs b c
  refine ⟨u o,?_,?_⟩
  · intro s t
    change d t/d s=(u o t/u o s)^2
    rw [quot]
    by_cases he:s=t
    · subst t
      rw [div_self (dn s),hdiag,one_pow]
    have hf : dpair ζ (σ s) (σ t) U=f t/f s :=
      h.pair hz hθ he (.inl rfl) hwL (hn s).1
    have hg : dpair ζ (σ s) (σ t) V=g t/g s :=
      h.pair hz hθ he (.inr rfl) hzL (hn s).2
    have hh : t x/s x*(if b then dpair ζ (σ s) (σ t) U else 1)*
        (if c then dpair ζ (σ s) (σ t) V else 1)=(u s t)^2 := hpow s t he
    rw [←hh,hf,hg]
    unfold d
    rw [mul_div_mul_comm,mul_div_mul_comm (t x)]
    cases b <;> cases c <;> simp
  · intro a s t
    change a (u o t/u o s)=u o (translate a t)/u o (translate a s)
    rw [quot,quot,hgal]

end
end FctCubeSeven.C5.Realization
