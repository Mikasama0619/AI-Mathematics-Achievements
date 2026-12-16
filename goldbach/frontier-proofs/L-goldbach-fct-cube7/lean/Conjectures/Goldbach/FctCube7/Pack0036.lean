import Conjectures.Goldbach.FctCube7.Pack0016
import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.Pack0032
import Conjectures.Goldbach.FctCube7.Pack0027
import Mathlib.Tactic.NormNum.Prime

section

/-! Direct comparison of the geometric quotient and the packed trace coordinates. -/
namespace FctCubeSeven.Grid

open Matrix Octic Octic.Flex Cyclic Cyclic.Family WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {F:Type} [Field F]

private theorem finite_scale {d:F} (hd:d≠0) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (x y z:F) :
    Good.finite (d*x) (d*y) (d*z) h2 h7 = Good.finite x y z h2 h7 := by
  have hK : klein (d*x) (d*y) (d*z)=d^4*klein x y z := by unfold klein; ring
  have hc : (d*x)*(d*y)*(d*z)=d^3*(x*y*z) := by ring
  have he : (klein (d*x) (d*y) (d*z)=0 ∧ (d*x)*(d*y)*(d*z)≠0) ↔
      (klein x y z=0 ∧ x*y*z≠0) := by
    have hd₃ : d^3≠0 := pow_ne_zero 3 hd
    have hd₄ : d^4≠0 := pow_ne_zero 4 hd
    rw [hK,hc,mul_eq_zero,mul_ne_zero_iff]
    constructor
    · rintro ⟨h₁,_,h₂⟩
      exact ⟨h₁.resolve_left hd₄,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨Or.inr h₁,hd₃,h₂⟩
  by_cases hv : klein x y z=0 ∧ x*y*z≠0
  · rw [Good.finite,dite_eq_left (he.mpr hv),Good.finite,dite_eq_left hv,Point.some.injEq]
    have hu : U (d*x) (d*y) (d*z)=d^3*U x y z := by unfold U; ring
    have hw : W (d*x) (d*y) (d*z)=d^3*W x y z := by unfold W U V; ring
    constructor
    · rw [X,X,hu,hc]
      field_simp [pow_ne_zero 3 hd,hv.2] <;> ring
    · rw [Y,Y,hw,hc]
      field_simp [pow_ne_zero 3 hd,hv.2] <;> ring
  rw [Good.finite,dite_eq_right (mt he.mp hv),Good.finite,dite_eq_right hv]

theorem cross_smul (η:F) {d:F} (hd:d≠0) (w:Fin 3→F) (h2:(2:F)≠0) (h7:(7:F)≠0) :
    Good.cross η (d • w) h2 h7=Good.cross η w h2 h7 := by
  simpa only [Good.cross,Pi.smul_apply,smul_eq_mul,mul_left_comm] using
    finite_scale hd h2 h7 (η*w 0) (η^4*w 1) (η^2*w 2)

theorem model_smul (η:F) {d:F} (hd:d≠0) (w:Fin 3→F) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (s:Bool) :
    Good.model η (d • w) h2 h7 s=Good.model η w h2 h7 s := by
  cases s
  · exact cross_smul η hd w h2 h7
  simp only [Good.model,ite_true,mulVec_smul]
  exact cross_smul η hd _ h2 h7

def realU (g:Data) (x y z:F) := x*x*y*(g.a:F)+y*y*z*(g.a4:F)+z*z*x*(g.a2:F)+x*y*z
def imagU (g:Data) (x y z:F) := x*x*y*(g.b:F)+y*y*z*(g.b4:F)+z*z*x*(g.b2:F)
def realV (g:Data) (x y z:F) := x*y*y*(g.a2:F)+y*z*z*(g.a:F)+z*x*x*(g.a4:F)
def imagV (g:Data) (x y z:F) := x*y*y*(g.b2:F)+y*z*z*(g.b:F)+z*x*x*(g.b4:F)

def traceH (q:Fin 3→F) := q 0*q 1*q 2
def traceU (g:Data) (q:Fin 3→F) := 7*traceH q-4*realU g (q 0) (q 1) (q 2)
def traceV (g:Data) (q:Fin 3→F) := 4*imagU g (q 0) (q 1) (q 2)
def traceR (g:Data) (q:Fin 3→F) :=
  -12*realU g (q 0) (q 1) (q 2)+8*realV g (q 0) (q 1) (q 2)+16*traceH q
def traceT (g:Data) (q:Fin 3→F) := 12*imagU g (q 0) (q 1) (q 2)+8*imagV g (q 0) (q 1) (q 2)

private theorem scaled_uvw {g:Data} {η I:F} (hp:Powers g I η) (x y z:F) :
    (η*x)*(η^4*y)*(η^2*z)=x*y*z ∧
    U (η*x) (η^4*y) (η^2*z)=realU g x y z-I*imagU g x y z ∧
    V (η*x) (η^4*y) (η^2*z)=realV g x y z+I*imagV g x y z := by
  have h : (η*x)*(η^4*y)*(η^2*z)=x*y*z := by
    calc
      _ = η^7*(x*y*z) := by ring
      _ = _ := by rw [hp.seventh,one_mul]
  have h8 : η^8=η := by rw [show (8:ℕ)=7+1 from rfl,pow_add,hp.seventh,one_mul,pow_one]
  have h9 : η^9=η^2 := by rw [show (9:ℕ)=7+2 from rfl,pow_add,hp.seventh,one_mul]
  have h10 : η^10=η^3 := by rw [show (10:ℕ)=7+3 from rfl,pow_add,hp.seventh,one_mul]
  refine ⟨h,?_,?_⟩
  · unfold U
    rw [h,show (η*x)^2*(η^4*y)=η^6*(x^2*y) by ring,
      show (η^4*y)^2*(η^2*z)=η^10*(y^2*z) by ring,
      show (η^2*z)^2*(η*x)=η^5*(z^2*x) by ring,h10,hp.six,hp.three,hp.five]
    unfold realU imagU
    ring
  · unfold V
    rw [show (η*x)*(η^4*y)^2=η^9*(x*y^2) by ring,
      show (η^4*y)*(η^2*z)^2=η^8*(y*z^2) by ring,
      show (η^2*z)*(η*x)^2=η^4*(z*x^2) by ring,h9,h8,hp.two,hp.four,hp.one]
    unfold realV imagV
    ring

theorem cross_form {g:Data} {η I:F} (hp:Powers g I η) (w:Fin 3→F)
    (h2:(2:F)≠0) (h7:(7:F)≠0) (hf:Clean w) (hn:traceH w≠0) :
    ∃ q:(E F).Nonsingular ((traceU g w+I*traceV g w)/traceH w)
        ((traceR g w+I*traceT g w)/traceH w),
      Good.cross η w h2 h7=Point.some _ _ q := by
  let x := w 0
  let y := w 1
  let z := w 2
  obtain ⟨hh,hu,hv⟩ := scaled_uvw hp x y z
  have hn' : (η*x)*(η^4*y)*(η^2*z)≠0 := hh.trans_ne hn
  have hf' : klein (η*x) (η^4*y) (η^2*z)=0 :=
    (Octic.Flex.diagonal η hp.seventh x y z).1.trans hf
  have hX : X (η*x) (η^4*y) (η^2*z)=(traceU g w+I*traceV g w)/traceH w := by
    unfold X
    rw [hh,hu]
    have hD : x*y*z≠0 := hn
    change 7-4*(realU g x y z-I*imagU g x y z)/(x*y*z)=
      (7*(x*y*z)-4*realU g x y z+I*(4*imagU g x y z))/(x*y*z)
    rw [eq_div_iff hD,sub_mul,div_mul_cancel₀ _ hD]
    ring
  have hY : Y (η*x) (η^4*y) (η^2*z)=(traceR g w+I*traceT g w)/traceH w := by
    have hp4 : 4*(η*x)*(η^4*y)*(η^2*z)=4*(x*y*z) := by
      calc
        _ = 4*((η*x)*(η^4*y)*(η^2*z)) := by ring
        _ = _ := by rw [hh]
    unfold Y W
    rw [hh,hu,hv,hp4]
    change (4*(-3*(realU g x y z-I*imagU g x y z)+
      2*(realV g x y z+I*imagV g x y z)+4*(x*y*z)))/(x*y*z)=
      (-12*realU g x y z+8*realV g x y z+16*(x*y*z)+
        I*(12*imagU g x y z+8*imagV g x y z))/(x*y*z)
    congr 1
    ring
  refine ⟨?_,?_⟩
  · rw [←hX,←hY]
    exact Good.nonsingular _ _ _ h2 h7 hf' hn'
  change Good.finite (η*x) (η^4*y) (η^2*z) h2 h7=_
  rw [Good.finite,dite_eq_left ⟨hf',hn'⟩,Point.some.injEq]
  exact ⟨hX,hY⟩

theorem cross_axis {η:F} (h2:(2:F)≠0) (h7:(7:F)≠0) {w:Fin 3→F}
    (hp:η^7=1) (hh:traceH w=0) :
    Good.cross η w h2 h7=0 := by
  have h : (η*w 0)*(η^4*w 1)*(η^2*w 2)=0 := by
    calc
      _ = η^7*traceH w := by unfold traceH; ring
      _ = 0 := by rw [hp,hh,mul_zero]
  exact dite_eq_right (fun e=>e.2 h)

end
end FctCubeSeven.Grid

end

section

/-! The two actual quotient projections, in both quadratic signs, satisfy the
    packed row; the reflection certificate gives the second row. -/
namespace FctCubeSeven.Grid

open Matrix Octic Octic.Flex Cyclic Cyclic.Family WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {F:Type} [Field F] {g:Data} [CharP F g.p]

private theorem p_pred (hp:0<g.p) : ((g.p-1:ℕ):F) = -1 := by
  have hp' := congrArg (fun n:ℕ => (n:F)) (Nat.sub_add_cancel (by omega : 1≤g.p))
  rw [Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero F g.p] at hp'
  linear_combination hp'

private theorem row_ne_zero (hg:check g=true) {r:ℕ} (hr:r≤g.p) :
    rowPoint F g r≠0 := by
  by_cases h:r<3
  · have hs := small_row (F:=F) h (checked_row hg hr).1
    rw [hs]
    intro he
    interval_cases r
    · exact one_ne_zero (congrFun he 0)
    · exact one_ne_zero (congrFun he 1)
    · exact one_ne_zero (congrFun he 2)
  have hh := (big_row (F:=F) (by omega : 3≤r) (checked_row hg hr).1).2.2
  intro he
  have h0 := congrFun he 0
  simp only [rowPoint,Matrix.cons_val_zero,hh,Nat.cast_one,Pi.zero_apply] at h0
  exact one_ne_zero h0

private theorem proportional {v w:Fin 3→F} (hv:v≠0) (hw:w≠0)
    (h01:v 0*w 1=v 1*w 0) (h02:v 0*w 2=v 2*w 0) (h12:v 1*w 2=v 2*w 1) :
    ∃ d:F, d≠0 ∧ v=d • w := by
  have hall (i j:Fin 3) : v i*w j=v j*w i := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01
    · exact h02
    · exact h01.symm
    · rfl
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · rfl
  obtain ⟨j,hj⟩ : ∃ j, w j≠0 := by
    by_contra! h
    exact hw (funext h)
  let d := v j/w j
  have he : v=d • w := by
    funext i
    change v i=v j/w j*w i
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hj).mpr (hall i j)
  refine ⟨d,?_,he⟩
  exact fun h=>hv (by rw [he,h,zero_smul])

private theorem raw_inj (h7:(7:F)≠0) {η:F} (hz:IsPrimitiveRoot η 7) {v:Fin 3→F} (hn:v≠0) :
    rawM (η+η^6) *ᵥ v≠0 := by
  let t:=η+η^6
  have ht : t^3+t^2-2*t-1=0 := row_parameter η hz.pow_eq_one (hz.ne_one (by decide))
  have hd : d t≠0 := by
    intro he
    apply h7
    unfold d at he
    linear_combination (6+t-2*t^2)*he-(2*t-5)*ht
  have hu : (rawM t).det≠0 := by
    rw [raw_det _ ht]
    exact neg_ne_zero.mpr (pow_ne_zero 3 hd)
  intro he
  exact hn (Matrix.eq_zero_of_mulVec_eq_zero hu he)

theorem flip_row (hp:0<g.p) (h7:(7:F)≠0) (hg:check g=true)
    {η I:F} (hη:IsPrimitiveRoot η 7) (hP:Powers g I η) {r:ℕ} (hr:r≤g.p) :
    s g r≤g.p ∧ ∃ d:F, d≠0 ∧
      rawM (η+η^6) *ᵥ rowPoint F g r=d • rowPoint F g (s g r) := by
  have h := (checked_row hg hr).2.1
  let x:=qx r
  let y:=qy g r
  let z:=qz g r
  let t:=2*g.a
  let l:=1+(g.p-1)*t*t
  let X:=x+t*y+l*z
  let Y:=t*x+l*y+z
  let Z:=l*x+y+t*z
  let j:=s g r
  change (decide (j≤g.p) && eq g.p (X*qy g j) (Y*qx j) &&
    eq g.p (X*qz g j) (Z*qx j) && eq g.p (Y*qz g j) (Z*qy g j))=true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj,h01⟩,h02⟩,h12⟩ := h
  have h0 := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp h01
  have h1 := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp h02
  have h2 := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp h12
  simp only [Nat.cast_mul] at h0 h1 h2
  have ht : η+η^6=(t:F) := by rw [hP.six,hP.one]; dsimp only [t]; push_cast; ring
  have hl : 1-(t:F)^2=(l:F) := by
    dsimp only [l]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,p_pred hp]
    ring
  have hvec : rawM (η+η^6) *ᵥ rowPoint F g r= ![(X:F),(Y:F),(Z:F)] := by
    rw [ht,raw_vec]
    have he (a b c:ℕ) : Octic.Flex.row (t:F) (a:F) (b:F) (c:F)=
        ((a+t*b+l*c:ℕ):F) := by
      unfold Octic.Flex.row
      simp only [Nat.cast_add,Nat.cast_mul,hl]
    funext k
    fin_cases k
    · change Octic.Flex.row (t:F) (x:F) (y:F) (z:F)=(X:F)
      exact he x y z
    · change Octic.Flex.row (t:F) (z:F) (x:F) (y:F)=(Y:F)
      rw [he]
      dsimp only [Y]
      push_cast
      ring
    · change Octic.Flex.row (t:F) (y:F) (z:F) (x:F)=(Z:F)
      rw [he]
      dsimp only [Z]
      push_cast
      ring
  refine ⟨hj,proportional (raw_inj h7 hη (row_ne_zero hg hr)) (row_ne_zero hg hj) ?_ ?_ ?_⟩
  · rw [hvec]
    change (X:F)*(qy g j:F)=(Y:F)*(qx j:F)
    exact h0
  · rw [hvec]
    change (X:F)*(qz g j:F)=(Z:F)*(qx j:F)
    exact h1
  · rw [hvec]
    change (Y:F)*(qz g j:F)=(Z:F)*(qy g j:F)
    exact h2

private theorem row_trace (hp:0<g.p) (h2:(2:F)≠0) (h7:(7:F)≠0) (hg:check g=true)
    {I:F} (hI:I≠0) (hD:I^2=(g.D:F)) (hCoeff:coeffCheck g=true)
    (hη:((g.a:F)+(g.b:F)*I)^7=1)
    {B C:(E F).Point}
    (bl:∀ j:ℕ, 0<j → j≤g.p → ∃ q:(E F).Nonsingular (bx g.B j:F) (byc g.B j:F),
      j • B=Point.some _ _ q)
    (cl:∀ j:ℕ, 0<j → j≤g.p → ∃ q:(E F).Nonsingular (bx g.C j:F) (I*(byc g.C j:F)),
      j • C=Point.some _ _ q)
    {j:ℕ} (hj:j≤g.p) :
    let η : F := (g.a:F)+(g.b:F)*I
    let P := Good.cross η (rowPoint F g j) h2 h7
    let Q := Good.cross (η^6) (rowPoint F g j) h2 h7
    P+Q=m g j • B ∧ P-Q=n g j • C := by
  let η : F := (g.a:F)+(g.b:F)*I
  let w := rowPoint F g j
  have hc := (checked_row hg hj).2.2
  have hP : Powers g I η := signed_powers hD hCoeff hη false
  have hQ : Powers g (-I) (η^6) := signed_powers hD hCoeff hη true
  by_cases hs:j<3
  · have hw := small_row (F:=F) hs (checked_row hg hj).1
    have hH : traceH w=0 := by
      dsimp only [w]
      rw [hw]
      interval_cases j <;> simp [traceH]
    have hleft := cross_axis h2 h7 hP.seventh hH
    have hright := cross_axis h2 h7 hQ.seventh hH
    simp only [checkQ,ite_eq_left hs,Bool.and_eq_true,beq_iff_eq] at hc
    change Good.cross η w h2 h7+Good.cross (η^6) w h2 h7=m g j • B ∧
      Good.cross η w h2 h7-Good.cross (η^6) w h2 h7=n g j • C
    simp [hleft,hright,n,hc.1,hc.2]
  have hr := big_row (F:=F) (by omega : 3≤j) (checked_row hg hj).1
  have hH : traceH w≠0 := by
    intro h
    change (qx j:F)*(qy g j:F)*(qz g j:F)=0 at h
    rw [hr.2.2,Nat.cast_one,one_mul] at h
    have he := hr.1
    rcases mul_eq_zero.mp h with hy|hz
    · rw [hy,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul] at he
      exact zero_ne_one he
    · rw [hz,mul_zero] at he
      exact zero_ne_one he
  obtain ⟨p,hp'⟩ := cross_form hP w h2 h7 hr.2.1 hH
  obtain ⟨q,hq'⟩ := cross_form hQ w h2 h7 hr.2.1 hH
  let x := qx j
  let y := qy g j
  let z := qz g j
  let h := x*y*z
  let U := x*x*y*g.a+y*y*z*g.a4+z*z*x*g.a2+h
  let J := x*x*y*g.b+y*y*z*g.b4+z*z*x*g.b2
  let V := x*y*y*g.a2+y*z*z*g.a+z*x*x*g.a4
  let L := x*y*y*g.b2+y*z*z*g.b+z*x*x*g.b4
  let u := 7*h + 4*(g.p-1)*U
  let v := 4*J
  let r := 12*(g.p-1)*U+8*V+16*h
  let t := 12*J+8*L
  change (if j<3 then m g j == 0 && k g j == 0
    else traces g h u v r t (m g j) (k g j))=true at hc
  rw [ite_eq_right hs] at hc
  have hH' : (h:F)=traceH w := by
    change (h:F)=(x:F)*(y:F)*(z:F)
    simp only [h,Nat.cast_mul]
  have hU : (u:F)=traceU g w := by
    simp only [u,U,traceU,traceH,realU,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,w,
      rowPoint,x,y,z,h,p_pred hp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have hV : (v:F)=traceV g w := by
    simp only [v,J,traceV,imagU,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,w,
      rowPoint,x,y,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have hR : (r:F)=traceR g w := by
    simp only [r,U,V,h,traceR,traceH,realU,realV,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,w,
      rowPoint,x,y,z,p_pred hp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have hT : (t:F)=traceT g w := by
    simp only [t,J,L,traceT,imagU,imagV,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,w,
      rowPoint,x,y,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  let p' : (E F).Nonsingular (((u:F)+I*(v:F))/(h:F)) (((r:F)+I*(t:F))/(h:F)) := by
    rw [hU,hV,hR,hT,hH']
    exact p
  let q' : (E F).Nonsingular (((u:F)-I*(v:F))/(h:F)) (((r:F)-I*(t:F))/(h:F)) := by
    rw [hU,hV,hR,hT,hH',sub_eq_add_neg,sub_eq_add_neg,←neg_mul,←neg_mul]
    exact q
  have he := traces_sound h2 hI hD (hH'.trans_ne hH) hc bl cl p' q'
  have hpEq : Point.some _ _ p'=Point.some _ _ p := by
    rw [Point.some.injEq]
    constructor
    · rw [hU,hV,hH']
    · rw [hR,hT,hH']
  have hqEq : Point.some _ _ q'=Point.some _ _ q := by
    rw [Point.some.injEq]
    constructor
    · rw [hU,hV,hH',sub_eq_add_neg,neg_mul]
    · rw [hR,hT,hH',sub_eq_add_neg,neg_mul]
  rw [hpEq,hqEq] at he
  change Good.cross η w h2 h7+Good.cross (η^6) w h2 h7=m g j • B ∧
    Good.cross η w h2 h7-Good.cross (η^6) w h2 h7=n g j • C
  rw [hp',hq']
  exact he

theorem recognized_models (hp:0<g.p) (h2:(2:F)≠0) (h7:(7:F)≠0) (hg:check g=true)
    {I:F} (hI:I≠0) (hD:I^2=(g.D:F)) (hCoeff:coeffCheck g=true)
    (hη:IsPrimitiveRoot ((g.a:F)+(g.b:F)*I) 7) :
    let η : F := (g.a:F)+(g.b:F)*I
    ∃ B C:(E F).Point, addOrderOf B=g.p+1 ∧ addOrderOf C=g.p+1 ∧
      ∀ i:ℕ, i≤g.p → recognized g
        (fun e s=>Good.model (Good.sign η e) (rowPoint F g i) h2 h7 s) i B C := by
  let η : F := (g.a:F)+(g.b:F)*I
  have hl := hg
  simp only [check,Bool.and_eq_true] at hl
  obtain ⟨B,hB,bl⟩ := line_points (F:=F) (p:=g.p) (j:=(1:F)) hp
    (by simp) one_ne_zero h2 h7 hl.1.1
  have bl' (j:ℕ) (hj:0<j) (hj':j≤g.p) :
      ∃ P:(E F).Nonsingular (bx g.B j:F) (byc g.B j:F), j • B=Point.some _ _ P := by
    simpa only [one_mul] using bl j hj hj'
  obtain ⟨C,hC,cl⟩ := line_points (p:=g.p) hp hD hI h2 h7 hl.1.2
  refine ⟨B,C,hB,hC,fun i hi=>recognized.of_pair ?_ ?_⟩
  · simpa only [Good.model,Good.sign,Bool.false_eq_true,ite_false,ite_true] using
      row_trace hp h2 h7 hg hI hD hCoeff hη.pow_eq_one bl' cl hi
  have hP : Powers g I η := signed_powers hD hCoeff hη.pow_eq_one false
  obtain ⟨hs,d,hd,hraw⟩ := flip_row hp h7 hg hη hP hi
  change rawM (η+η^6) *ᵥ rowPoint F g i=d • rowPoint F g (s g i) at hraw
  have h (e:Bool) : Good.model (Good.sign η e) (rowPoint F g i) h2 h7 true =
      Good.cross (Good.sign η e) (rowPoint F g (s g i)) h2 h7 := by
    have he : Good.sign η e+(Good.sign η e)^6=η+η^6 := Good.sign_parameter e hη.pow_eq_one
    change Good.cross (Good.sign η e)
      (rawM (Good.sign η e+(Good.sign η e)^6) *ᵥ rowPoint F g i) h2 h7=_
    rw [he,hraw]
    exact cross_smul _ hd _ h2 h7
  rw [h false,h true]
  simpa only [Good.sign,Bool.false_eq_true,ite_false,ite_true] using
    row_trace hp h2 h7 hg hI hD hCoeff hη.pow_eq_one bl' cl hs

end
end FctCubeSeven.Grid

end

section

/-! Specialization of the same genuine global period relation at a grid prime.
    Coefficients are not chosen afresh after reduction. -/
namespace FctCubeSeven.GridFrames

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace Grid
open scoped Classical

noncomputable section

variable {K F:Type} [Field K] [Field F] [CharZero K] [IsAlgClosed K]
    {R:ValuationSubring K} {g:Grid.Data} [Fact g.p.Prime] [CharP F g.p]
    {ρ:R→+*F} [IsLocalHom ρ]

def RowAt (F:Type) [Field F] (D:Pull.M ℤ) (g:Grid.Data) (j:ℕ) (w:Fin 3→ℤ) : Prop :=
  ∃ d:F, d≠0 ∧ coordinates F D (w 0) (w 1) (w 2)=d • rowPoint F g j

theorem classify_coords (hg:Grid.check g=true) (hdiv:7∣g.p+1) (D:Pull.M ℤ)
    (x y z:ℤ) (hc:Clean (coordinates F D x y z)) (hn:coordinates F D x y z≠0) :
    ∃ j:ℕ, j≤g.p ∧ RowAt F D g j ![x,y,z] := by
  let φ : ZMod g.p →+* F := ZMod.castHom dvd_rfl F
  let u := coordinates (ZMod g.p) D x y z
  have hmap : φ ∘ u=coordinates F D x y z := coordinates_map φ D x y z
  have hu : u≠0 := by
    intro hu
    apply hn
    rw [←hmap,hu]
    funext i
    exact φ.map_zero
  have hcu : Clean u := by
    apply φ.injective
    unfold Clean at hc
    unfold klein at hc ⊢
    rw [←hmap] at hc
    simpa only [Function.comp_apply,map_add,map_mul,map_pow,map_zero] using hc
  obtain ⟨j,hj,a,ha,h⟩ := row_complete hdiv hg hcu hu
  refine ⟨j,hj,φ a,(map_ne_zero φ).mpr ha,?_⟩
  change coordinates F D x y z=_
  rw [←hmap,h]
  funext i
  fin_cases i <;> simp [rowPoint,Function.comp_apply,Pi.smul_apply,smul_eq_mul]

theorem one_prime_model (hρ:Function.Surjective ρ)
    (h2:(2:F)≠0) (h7:(7:F)≠0) (hg:Grid.check g=true)
    {I:F} (hI:I≠0) (hD:I^2=(g.D:F)) (hCoeff:coeffCheck g=true)
    (hη:IsPrimitiveRoot ((g.a:F)+(g.b:F)*I) 7)
    {ζ:K} (hz:IsPrimitiveRoot ζ 7) {ic:Fin 10}
    {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered ic)
    {t₀:K} {N:Pull.M K} (hN:E.Represents t₀ N)
    {t r l b:ℤ} {D:Pull.M ℤ} (hSeed:Good.Seeds.Matches E g.p t r l b D) :
    ∃ J:Bool → Bool → Idx × Idx, ∃ B C:(Cyclic.E F).Point,
      addOrderOf B=g.p+1 ∧ addOrderOf C=g.p+1 ∧
      ∀ (x y z:ℤ), PrimitiveRep x y z → Quartic ic x y z=0 →
        ∀ j:ℕ, j≤g.p → RowAt F D g j ![x,y,z] →
          recognized g (fun e s=>Good.red ρ hρ h2 h7
            (projection ζ (N *ᵥ Pull.incl (vint ℚ x y z)) (J e s).1 (J e s).2)) j B C := by
  have hp : g.p.Prime := Fact.out
  obtain ⟨J,hJ⟩ := actual_projection ρ hρ hp h2 h7 hz hη he hr hN hSeed
  obtain ⟨B,C,hB,hC,hm⟩ := recognized_models hp.pos h2 h7 hg hI hD hCoeff hη
  refine ⟨J,B,C,hB,hC,?_⟩
  intro x y z hprim hq j hj hrow
  obtain ⟨a,ha,ha'⟩ := hrow
  have hc : coordinates F D x y z = a • rowPoint F g j := ha'
  have hh : (fun e s=>Good.red ρ hρ h2 h7
      (projection ζ (N *ᵥ Pull.incl (vint ℚ x y z)) (J e s).1 (J e s).2)) =
      fun e s=>Good.model (Good.sign ((g.a:F)+(g.b:F)*I) e) (rowPoint F g j) h2 h7 s := by
    funext e s
    rw [hJ e s x y z hprim hq,hc,model_smul _ ha]
  rw [hh]
  exact hm j hj

end
end FctCubeSeven.GridFrames

end

section

/-! Rank two supplies one primitive integral relation before either prime
is chosen. The canonical degree-four class is the second direction on
the last three curves. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special KleinDiv.Fibre
open scoped Classical

noncomputable section

variable {K k:Type} [Field K] [NumberField K] [Field k] [CharZero k]
    {ζ j:k} {N:Pull.M k} [IsAlgClosure ℚ k]

def AtPoint (ζ:k) (N:Pull.M k) (q:Pull.V ℚ) :=
  projection ζ (N *ᵥ Pull.incl q)

def GlobalRelation (ζ:k) (N:Pull.M k) (i:Fin 4) (q o A B:Pull.V ℚ)
    (a h k₀:ℤ) : Prop :=
  a • (AtPoint ζ N q-AtPoint ζ N o)=h • (AtPoint ζ N A-AtPoint ζ N o)+
    k₀ • (if i=0 then AtPoint ζ N B-AtPoint ζ N o else -((4:ℕ) • AtPoint ζ N o))

omit [IsAlgClosure ℚ k] in
theorem canonical_mem (s:∀ σ:Gal(k/ℚ), Motion ζ σ (Passport.move N σ))
    (hz:IsPrimitiveRoot ζ 7) (hN:N.det≠0) {p:Pull.V ℚ} (hv:Above (N *ᵥ Pull.incl p) j)
    (o:Pull.V ℚ) (ho:Clean (N *ᵥ Pull.incl o) ∧ N *ᵥ Pull.incl o≠0) :
    -((4:ℕ) • AtPoint ζ N o)∈fixedPeriods s := by
  refine ⟨canonical_period hz hv ho.1 ho.2,?_⟩
  intro g u v
  simp only [AtPoint,Pi.neg_apply,Pi.smul_apply,map_neg,map_nsmul,
    (s g).project hz hv ho.1,Passport.move_anchor g hN]

omit [IsAlgClosure ℚ k] in
theorem difference_mem (s:∀ σ:Gal(k/ℚ), Motion ζ σ (Passport.move N σ))
    (hz:IsPrimitiveRoot ζ 7) (hN:N.det≠0) {p:Pull.V ℚ} (hv:Above (N *ᵥ Pull.incl p) j)
    (q o:Pull.V ℚ) (hq:Clean (N *ᵥ Pull.incl q) ∧ N *ᵥ Pull.incl q≠0)
    (ho:Clean (N *ᵥ Pull.incl o) ∧ N *ᵥ Pull.incl o≠0) :
    AtPoint ζ N q-AtPoint ζ N o∈fixedPeriods s := by
  have h := located_pair s hz hN p hv q o hq ho
  have he : periods ζ [(N *ᵥ Pull.incl q,true),(N *ᵥ Pull.incl o,false)] =
      AtPoint ζ N q-AtPoint ζ N o := by
    funext u v
    simp [periods,total,push,signedSum,AtPoint,sub_eq_add_neg]
  rwa [he] at h

theorem primitive_global_relation (hz:IsPrimitiveRoot ζ 7) (hN:N.det≠0)
    (p:Pull.V ℚ) (hv:Above (N *ᵥ Pull.incl p) j)
    (s:∀ σ:Gal(k/ℚ), Motion ζ σ (Passport.move N σ))
    (lab:(K →ₐ[ℚ] k) ≃ Idx)
    (ho:∀ g:Gal(k/ℚ),∀ t,(s g).label (lab t)=lab (g.toAlgHom.comp t))
    (i:Fin 4) (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (FctCubeSeven.Smooth.original i))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (hfin:Finite ((fixedPeriods s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods s) 2).range))
    (h₂:Nat.card (ModN (fixedPeriods s) 2)≤4)
    (q o A B:Pull.V ℚ)
    (hs:∀ t:Pull.V ℚ, t=q ∨ t=o ∨ t=A ∨ t=B →
      Clean (N *ᵥ Pull.incl t) ∧ N *ᵥ Pull.incl t≠0) :
    ∃ a h k₀:ℤ, (¬3∣a ∨ ¬3∣h ∨ ¬3∣k₀) ∧ (¬7∣a ∨ ¬7∣h ∨ ¬7∣k₀) ∧
      GlobalRelation ζ N i q o A B a h k₀ := by
  have hO := hs o (by tauto)
  let D:fixedPeriods s := ⟨_,difference_mem s hz hN hv q o (hs q (by tauto)) hO⟩
  let U:fixedPeriods s := ⟨_,difference_mem s hz hN hv A o (hs A (by tauto)) hO⟩
  let V:fixedPeriods s := if i=0 then ⟨_,difference_mem s hz hN hv B o (hs B (by tauto)) hO⟩
    else ⟨_,canonical_mem s hz hN hv o hO⟩
  obtain ⟨a,h,k₀,h3,h7,hR⟩ := later_primitive hz hN p hv s lab ho i θ hθ P hp hfin h₂ D U V
  refine ⟨a,h,k₀,h3,h7,?_⟩
  have he := congrArg ((fixedPeriods s).subtype) hR
  simp only [map_zsmul,map_add] at he
  change a • D.val = h • U.val + k₀ • V.val at he
  by_cases hi:i=0 <;> simpa only [D,U,V,hi,ite_true,ite_false,GlobalRelation] using he

variable [IsAlgClosed k] {F:Type} [Field F] {R:ValuationSubring k}
    {ρ:R→+*F} [IsLocalHom ρ] (hρ:Function.Surjective ρ)
    (h2:(2:F)≠0) (h7:(7:F)≠0)

omit [IsAlgClosure ℚ k] in
theorem relation_specializes {i:Fin 4} {q o A B:Pull.V ℚ} {a h k₀:ℤ}
    (hR:GlobalRelation ζ N i q o A B a h k₀) (J:Bool→Bool→Idx×Idx)
    (e s:Bool) :
    let f := fun T:Pull.V ℚ => Good.red ρ hρ h2 h7 (AtPoint ζ N T (J e s).1 (J e s).2)
    a • (f q-f o)=h • (f A-f o)+k₀ • (if i=0 then f B-f o else -((4:ℕ) • f o)) := by
  have hh := congrFun (congrFun hR (J e s).1) (J e s).2
  have he := congrArg (Good.red ρ hρ h2 h7) hh
  by_cases hi:i=0 <;>
    simpa only [hi,ite_true,ite_false,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Pi.neg_apply,map_add,map_sub,map_nsmul,map_zsmul,map_neg] using he

end
end FctCubeSeven.GridFrames

end

section

/-! Exact mark certificates for the eight recovered prime frames. -/
namespace FctCubeSeven.GridFrames.Marks
open Octic Grid Grid.Sieve GridSeeds KleinTensor
open scoped Classical

def curve (i:Fin 4) : Fin 10 := ⟨6+i.val,by omega⟩

def entry : Fin 4→KleinTensor.Entry := ![record7,record8,record9,record10]

def point : Fin 4→Fin 3→Fin 3→ℤ :=
  ![![![0,1,0],![0,0,1],![0,1,1]],![![0,0,1],![2,-1,0],![0,0,1]],![![0,0,1],![1,1,0],![0,0,1]],![![1,0,0],![1,1,0],![1,0,0]]]

def label (l:Lane) : Fin 3 → ℕ := ![l.o,l.A,l.B]

def mainFrame : Fin 4→Pull.M ℤ := ![frame7_251,frame8_251,frame9_251,frame10_251]

def auxFrame : Fin 4→Pull.M ℤ := ![frame7_13,frame8_503,frame9_167,frame10_461]

def mainScale : Fin 4→Fin 3→ℕ := ![![55,76,131],![165,21,165],![39,243,39],![51,248,51]]

def auxScale : Fin 4→Fin 3→ℕ := ![![10,12,9],![302,485,302],![5,115,5],![138,25,138]]

theorem entry_checked (i:Fin 4) : (entry i).Checked := by
  fin_cases i
  · exact record7_ok
  · exact record8_ok
  · exact record9_ok
  · exact record10_ok

theorem entry_registered (i:Fin 4) : (entry i).Registered (curve i) := by
  fin_cases i
  · exact record7_registered
  · exact record8_registered
  · exact record9_registered
  · exact record10_registered

theorem mark_primitive (i:Fin 4) (j:Fin 3) :
    PrimitiveRep (point i j 0) (point i j 1) (point i j 2) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  fin_cases i <;> fin_cases j <;> simp [point]

theorem mark_quartic (i:Fin 4) (j:Fin 3) :
    Quartic (curve i) (point i j 0) (point i j 1) (point i j 2)=0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem aux_prime (i:Fin 4) : (aux i).g.p.Prime := by fin_cases i <;> decide +kernel

theorem main_seed (i:Fin 4) :
    ∃ t r l b:ℤ, Good.Seeds.Matches (entry i) 251 t r l b (mainFrame i) := by
  fin_cases i
  · exact ⟨_,_,_,_,matches7_251⟩
  · exact ⟨_,_,_,_,matches8_251⟩
  · exact ⟨_,_,_,_,matches9_251⟩
  · exact ⟨_,_,_,_,matches10_251⟩

theorem aux_seed (i:Fin 4) :
    ∃ t r l b:ℤ, Good.Seeds.Matches (entry i) (aux i).g.p t r l b (auxFrame i) := by
  fin_cases i
  · exact ⟨_,_,_,_,matches7_13⟩
  · exact ⟨_,_,_,_,matches8_503⟩
  · exact ⟨_,_,_,_,matches9_167⟩
  · exact ⟨_,_,_,_,matches10_461⟩

theorem prime251 : Nat.Prime 251 := by norm_num

set_option maxHeartbeats 4000000 in
theorem mark_main (i:Fin 4) (j:Fin 3) :
    letI : Fact (Nat.Prime 251) := ⟨prime251⟩
    RowAt (ZMod 251) (mainFrame i) (main i).g (label (main i) j) (point i j) := by
  letI : Fact (Nat.Prime 251) := ⟨prime251⟩
  refine ⟨(mainScale i j:ZMod 251),?_,?_⟩
  all_goals fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem mark_aux (i:Fin 4) (j:Fin 3) :
    letI : Fact (Nat.Prime (aux i).g.p) := ⟨aux_prime i⟩
    RowAt (ZMod (aux i).g.p) (auxFrame i) (aux i).g (label (aux i) j) (point i j) := by
  letI : Fact (Nat.Prime (aux i).g.p) := ⟨aux_prime i⟩
  refine ⟨(auxScale i j:ZMod (aux i).g.p),?_,?_⟩
  all_goals fin_cases i <;> fin_cases j <;> decide +kernel

end FctCubeSeven.GridFrames.Marks

end

section

/-! Build both actual specializations and apply the archived two-prime sieve. -/
namespace FctCubeSeven.GridFrames

open Matrix Octic Cyclic Cyclic.Family Grid Grid.Sieve IsLocalRing
open scoped Classical

noncomputable section

def toRat (v:Fin 3→ℤ) : Pull.V ℚ := vint ℚ (v 0) (v 1) (v 2)

theorem rowAt_map {F S:Type} [Field F] [Field S] (φ:F→+*S)
    {D:Pull.M ℤ} {g:Grid.Data} {r:ℕ} {w:Fin 3→ℤ} (h:RowAt F D g r w) :
    RowAt S D g r w := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨φ a,(map_ne_zero φ).mpr ha,?_⟩
  rw [←coordinates_map φ D (w 0) (w 1) (w 2),h]
  funext i
  fin_cases i <;> simp [rowPoint,Function.comp_apply,Pi.smul_apply,smul_eq_mul]

structure LaneCertificate (l:Grid.Sieve.Lane) : Prop where
  pprime : l.g.p.Prime
  not_two : ¬ l.g.p ∣ (2:ℕ)
  not_seven : ¬ l.g.p ∣ (7:ℕ)
  discriminant : ¬ l.g.p ∣ l.g.D
  divides : l.d ∣ l.g.p+1
  cover : 7 ∣ l.g.p+1
  checked : Grid.check l.g=true
  coeff : Grid.coeffCheck l.g=true
  root : ∀ {F:Type} [Field F] [CharP F l.g.p] {I:F},
    I^2=(l.g.D:F) → IsPrimitiveRoot ((l.g.a:F)+(l.g.b:F)*I) 7

private theorem cast_minus {p a b:ℕ} {F:Type} [Field F] [CharP F p] (hp:a+b=p) :
    (a:F)= -(b:F) := by
  have h := congrArg (fun n:ℕ => (n:F)) hp
  rw [Nat.cast_add,CharP.cast_eq_zero F p] at h
  linear_combination h

theorem main_cert (i:Fin 4) : LaneCertificate (main i) := by
  refine ⟨Marks.prime251, ?_, ?_, ?_, ?_, ?_, check251, coeff251, ?_⟩
  · change ¬ (251 : ℕ) ∣ 2
    decide
  · change ¬ (251 : ℕ) ∣ 7
    decide
  · change ¬ (251 : ℕ) ∣ 250
    decide
  · change (63 : ℕ) ∣ 252
    decide
  · change (7 : ℕ) ∣ 252
    decide
  intro F _ _ I hi
  change I^2=((250:ℕ):F) at hi
  rw [cast_minus (p:=251) (a:=250) (b:=1) (by decide),Nat.cast_one] at hi
  exact Good.Seeds.root251 hi

theorem aux_cert (i:Fin 4) : LaneCertificate (aux i) := by
  fin_cases i
  · refine ⟨Marks.aux_prime (0:Fin 4),by decide,by decide,by decide,by decide,by decide,check13,coeff13,?_⟩
    intro F _ _ I hi
    change I^2=((11:ℕ):F) at hi
    rw [cast_minus (p:=13) (a:=11) (b:=2) (by decide),Nat.cast_ofNat] at hi
    exact Good.Seeds.root13 hi
  · refine ⟨Marks.aux_prime (1:Fin 4),by decide,by decide,by decide,by decide,by decide,check503,coeff503,?_⟩
    intro F _ _ I hi
    change I^2=((502:ℕ):F) at hi
    rw [cast_minus (p:=503) (a:=502) (b:=1) (by decide),Nat.cast_one] at hi
    exact Good.Seeds.root503 hi
  · refine ⟨Marks.aux_prime (2:Fin 4),by decide,by decide,by decide,by decide,by decide,check167,coeff167,?_⟩
    intro F _ _ I hi
    change I^2=((166:ℕ):F) at hi
    rw [cast_minus (p:=167) (a:=166) (b:=1) (by decide),Nat.cast_one] at hi
    exact Good.Seeds.root167 hi
  · refine ⟨Marks.aux_prime (3:Fin 4),by decide,by decide,by decide,by decide,by decide,check461,coeff461,?_⟩
    intro F _ _ I hi
    change I^2=((459:ℕ):F) at hi
    rw [cast_minus (p:=461) (a:=459) (b:=2) (by decide),Nat.cast_ofNat] at hi
    exact Good.Seeds.root461 hi

variable {k:Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem lane_holds {l:Grid.Sieve.Lane} (hl:LaneCertificate l) [Fact l.g.p.Prime]
    {ζ:k} (hz:IsPrimitiveRoot ζ 7) {i:Fin 4} {ic:Fin 10}
    {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered ic)
    {t₀:k} {N:Pull.M k} (hN:E.Represents t₀ N)
    {t r l₀ b:ℤ} {D:Pull.M ℤ} (hSeed:Good.Seeds.Matches E l.g.p t r l₀ b D)
    (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hquartic:Quartic ic (w 0) (w 1) (w 2)=0)
    (marks:Fin 3→Fin 3→ℤ)
    (hMarkPrim:∀ j, PrimitiveRep (marks j 0) (marks j 1) (marks j 2))
    (hMarkQuartic:∀ j, Quartic ic (marks j 0) (marks j 1) (marks j 2)=0)
    (hMarkBound:∀ j, Marks.label l j≤l.g.p)
    (hMarkRows:∀ j, RowAt (ZMod l.g.p) D l.g (Marks.label l j) (marks j))
    {a h h₀:ℤ} (hrel:GlobalRelation ζ N i (toRat w) (toRat (marks 0))
      (toRat (marks 1)) (toRat (marks 2)) a h h₀) :
    ∃ n:ℕ, n≤l.g.p ∧ RowAt (ZMod l.g.p) D l.g n w ∧ l.holds i n a h h₀ := by
  obtain ⟨R,hchar⟩ := Good.over_prime k l.g.p hl.pprime
  let F := ResidueField R
  letI : CharP F l.g.p := hchar
  let ρ : R→+*F := residue R
  let φ : ZMod l.g.p →+* F := ZMod.castHom dvd_rfl F
  have hρ : Function.Surjective ρ := residue_surjective
  have h2 : (2:F)≠0 := mt (CharP.cast_eq_zero_iff F l.g.p 2).mp hl.not_two
  have h7 : (7:F)≠0 := mt (CharP.cast_eq_zero_iff F l.g.p 7).mp hl.not_seven
  obtain ⟨I,hI⟩ := Good.Seeds.quadratic R (l.g.D:ℤ)
  have hDI : (ρ I)^2=(l.g.D:F) := by
    have hin : I ^ 2 = (l.g.D : R) := by
      simpa only [Int.cast_natCast] using hI
    calc
      (ρ I) ^ 2 = ρ (I ^ 2) := (map_pow ρ I 2).symm
      _ = ρ (l.g.D : R) := congrArg ρ hin
      _ = (l.g.D : F) := map_natCast ρ l.g.D
  have hI0 : ρ I≠0 := by
    intro he₀
    rw [he₀,zero_pow (by decide : (2:ℕ)≠0)] at hDI
    exact hl.discriminant ((CharP.cast_eq_zero_iff F l.g.p _).mp hDI.symm)
  have hη := hl.root hDI
  obtain ⟨J,B,C,hB,hC,hproof⟩ :=
    one_prime_model hρ h2 h7 hl.checked hI0 hDI hl.coeff hη hz he hr hN hSeed
  have hclean : Clean (coordinates (ZMod l.g.p) D (w 0) (w 1) (w 2)) := by
    have hf := coordinates_clean ρ he hr hSeed hquartic
    apply φ.injective
    rw [←coordinates_map φ D (w 0) (w 1) (w 2)] at hf
    unfold Clean at hf
    unfold klein at hf ⊢
    simpa only [Function.comp_apply,map_add,map_mul,map_pow,map_zero] using hf
  have hDet : ¬ (l.g.p:ℤ) ∣ Good.Seeds.vol D := hSeed.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n,hn,hw⟩ := classify_coords hl.checked hl.cover D (w 0) (w 1) (w 2) hclean
    (coordinates_ne hl.pprime hDet hprim)
  have hwe : ![w 0,w 1,w 2]=w := by
    funext j
    fin_cases j <;> rfl
  rw [hwe] at hw
  let π (w:Fin 3→ℤ) := fun e s=>Good.red ρ hρ h2 h7 (AtPoint ζ N (toRat w) (J e s).1 (J e s).2)
  have ha (j:Fin 3) : recognized l.g (π (marks j)) (Marks.label l j) B C := by
    apply hproof _ _ _ (hMarkPrim j) (hMarkQuartic j) _ (hMarkBound j)
    have he' : ![marks j 0,marks j 1,marks j 2]=marks j := by
      funext x
      fin_cases x <;> rfl
    rw [he']
    exact rowAt_map φ (hMarkRows j)
  have hP : recognized l.g (π w) n B C := by
    apply hproof _ _ _ hprim hquartic n hn
    rw [hwe]
    exact rowAt_map φ hw
  refine ⟨n,hn,hw,?_⟩
  exact recognized.trail hB hC hl.divides hP (ha 0) (ha 1) (fun _=>ha 2)
    (relation_specializes hρ h2 h7 hrel J)

theorem two_lane_filter {ζ:k} (hz:IsPrimitiveRoot ζ 7) (i:Fin 4)
    {t₀:k} {N:Pull.M k} (hN:(Marks.entry i).Represents t₀ N)
    (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0)
    {a h h₀:ℤ} (h3:¬3∣a ∨ ¬3∣h ∨ ¬3∣h₀) (h7:¬7∣a ∨ ¬7∣h ∨ ¬7∣h₀)
    (hrel:GlobalRelation ζ N i (toRat w) (toRat (Marks.point i 0))
      (toRat (Marks.point i 1)) (toRat (Marks.point i 2)) a h h₀) :
    letI : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩
    a≠0 ∧ ∃ r:ℕ, Grid.Sieve.anchor i r ∧
      RowAt (ZMod 251) (Marks.mainFrame i) (main i).g r w := by
  letI : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩
  letI : Fact (Nat.Prime (main i).g.p) := ⟨by
    change Nat.Prime 251
    exact Marks.prime251⟩
  letI : Fact (aux i).g.p.Prime := ⟨Marks.aux_prime i⟩
  obtain ⟨t,r,l,b,hm⟩ := Marks.main_seed i
  obtain ⟨u,s,v,c,ha⟩ := Marks.aux_seed i
  have hmb : ∀ j, Marks.label (main i) j≤(main i).g.p := by
    intro j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hab : ∀ j, Marks.label (aux i) j≤(aux i).g.p := by
    intro j; fin_cases i <;> fin_cases j <;> decide +kernel
  obtain ⟨r',hr',hwm,hmain⟩ := lane_holds (main_cert i) hz (Marks.entry_checked i)
    (Marks.entry_registered i) hN hm w hprim hq (Marks.point i)
    (Marks.mark_primitive i) (Marks.mark_quartic i) hmb (Marks.mark_main i) hrel
  obtain ⟨b',hb',_,haux⟩ := lane_holds (aux_cert i) hz (Marks.entry_checked i)
    (Marks.entry_registered i) hN ha w hprim hq (Marks.point i)
    (Marks.mark_primitive i) (Marks.mark_quartic i) hab (Marks.mark_aux i) hrel
  obtain ⟨ha₀,hanch⟩ := Grid.Sieve.rows h3 h7 hr' hb' hmain haux
  exact ⟨ha₀,r',hanch,hwm⟩

end
end FctCubeSeven.GridFrames

end

section

/-!
Recover table membership of the marked primitive triples and their
rational multiples. Values from the PointTable data of Poonen, Schaefer
and Stoll, tables 2 and 3; repeated marks use the same ratio.
-/
namespace FctCubeSeven.GridFrames

private def markedRatio : Fin 4 → Fin 3 → ℤ × ℕ :=
  ![![(-1,8), (2827145944,4902227890625), (-443688652450511,410338673)],
    ![(-8,1), (47115753283486929654647,61177882701934324623816), (-8,1)],
    ![(8,9), (2136119224668486943257,126521958545506730696), (8,9)],
    ![(-4913,128), (-389017,294912), (-4913,128)]]

set_option maxHeartbeats 1500000 in
theorem mark_in_point_table (i : Fin 4) (j : Fin 3) :
    (Marks.curve i, toRat (Marks.point i j) 0, toRat (Marks.point i j) 1,
      toRat (Marks.point i j) 2, markedRatio i j) ∈ PointTable := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem known_of_mark (i : Fin 4) (j : Fin 3) (w : Fin 3 → ℤ) {r : ℚ}
    (hr : r ≠ 0) (he : toRat w = r • toRat (Marks.point i j)) :
    KnownPoint (Marks.curve i) (w 0) (w 1) (w 2) := by
  exact ⟨_, _, _, _, mark_in_point_table i j, r, hr,
    congrFun he 0, congrFun he 1, congrFun he 2⟩

end FctCubeSeven.GridFrames

end
