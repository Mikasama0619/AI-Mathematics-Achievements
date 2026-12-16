import Conjectures.Goldbach.FctCube7.PrimeGrid
import Conjectures.Goldbach.FctCube7.Pack0012
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.Rat
import Conjectures.Goldbach.FctCube7.Pack0008

section

/-! Realize the packed generators and their orders on the actual elliptic curve. -/
namespace FctCubeSeven.Grid

open WeierstrassCurve WeierstrassCurve.Affine Cyclic
open scoped Classical

noncomputable section

variable {F : Type} [Field F]
variable {p : ℕ} [CharP F p]

theorem eq_iff_cast (a b : ℕ) : eq p a b = true ↔ (a:F)=(b:F) := by
  simpa only [eq, beq_iff_eq] using
    (CharP.cast_eq_iff_mod_eq (R:=F) (p:=p) (a:=a) (b:=b)).symm

private theorem cast_pred (hp : 0<p) : ((p-1:ℕ):F) = -1 := by
  have hs := congrArg (fun n:ℕ => (n:F)) (Nat.sub_add_cancel (by omega : 1≤p))
  rw [Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero F p] at hs
  linear_combination hs

private theorem elliptic_smooth (h2:(2:F)≠0) (h7:(7:F)≠0) : (E F).Δ≠0 := by
  have h : (E F).Δ= -(2^12*7^3:F) := by
    dsimp only [E,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 3 h7))

private theorem affine_from_eq {x y:F} (h2:(2:F)≠0) (h7:(7:F)≠0)
    (h:y^2=x^3-35*x-98) : (E F).Nonsingular x y := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (elliptic_smooth h2 h7)).mp
  rw [equation_iff]
  dsimp only [E]
  linear_combination h

private theorem add_affine
    {j a b x y u v r t : F}
    (ha : (E F).Nonsingular a (j*b)) (hx : (E F).Nonsingular x (j*y))
    (hn : ¬(a=x ∧ j*b=(E F).negY x (j*y)))
    (hr : r≠0) (ht : (E F).slope a x (j*b) (j*y)=j*t/r)
    (hX : (u+x+a)*r^2=j^2*t^2)
    (hY : r*(v+b)+t*u=t*a) :
    ∃ hu : (E F).Nonsingular u (j*v),
      Point.some _ _ ha+Point.some _ _ hx=Point.some _ _ hu := by
  have hu : (E F).addX a x ((E F).slope a x (j*b) (j*y))=u := by
    rw [ht]
    dsimp only [E,addX]
    field_simp [hr]
    linear_combination -hX
  have hv : (E F).addY a x (j*b) ((E F).slope a x (j*b) (j*y))=j*v := by
    rw [addY,negY,negAddY,hu,ht]
    dsimp only [E]
    field_simp [hr]
    linear_combination -j*hY
  refine ⟨?_,?_⟩
  · rw [←hu,←hv]
    exact nonsingular_add ha hx hn
  rw [Point.add_some hn,Point.some.injEq]
  exact ⟨hu,hv⟩

private theorem packed_step {e w i:ℕ} {j:F} (hp:0<p) (hj:j^2=(e:F))
    (hj0:j≠0) (h2:(2:F)≠0) (hc:step p e w i=true)
    (ha:(E F).Nonsingular (bx w 1:F) (j*(byc w 1:F)))
    (hx:(E F).Nonsingular (bx w i:F) (j*(byc w i:F))) :
    ∃ hu:(E F).Nonsingular (bx w (i+1):F) (j*(byc w (i+1):F)),
      Point.some _ _ ha+Point.some _ _ hx=Point.some _ _ hu := by
  let a := bx w 1
  let b := byc w 1
  let x := bx w i
  let y := byc w i
  let u := bx w (i+1)
  let v := byc w (i+1)
  let r := if i=1 then 2*e*y else x+(p-1)*a
  let t := if i=1 then 3*x*x+35*(p-1) else y+(p-1)*b
  change (!eq p r 0 && eq p ((u+x+a)*r*r) (e*t*t) &&
    eq p (r*(v+b)+t*u) (t*a)) = true at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨hn,hX⟩,hY⟩
  have hn' : (r:F)≠0 := by
    intro hz
    have hh := (eq_iff_cast (F:=F) (p:=p) r 0).mpr (by simpa using hz)
    simp [hh] at hn
  have hX' := (eq_iff_cast (F:=F) (p:=p) _ _).mp hX
  have hY' := (eq_iff_cast (F:=F) (p:=p) _ _).mp hY
  simp only [Nat.cast_mul,Nat.cast_add,←hj] at hX'
  simp only [Nat.cast_mul,Nat.cast_add] at hY'
  have hX'' : ((u:F)+(x:F)+(a:F))*(r:F)^2=j^2*(t:F)^2 := by
    linear_combination hX'
  refine add_affine ha hx ?_ hn' ?_ hX'' hY'
  · by_cases hi : i=1
    · subst i
      intro hz
      have hY0 : j*(b:F)= -(j*(b:F)) := by
        simpa [negY,E,b] using hz.2
      have hy0 : (b:F)=0 := by
        have h0 : (2:F)*(j*(b:F))=0 := by linear_combination hY0
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)).resolve_left hj0
      apply hn'
      have hrr : (r:F)=2*(e:F)*(b:F) := by simp [r,b,y]
      rw [hrr,hy0,mul_zero]
    · intro hz
      apply hn'
      have he : (a:F)=(x:F) := hz.1
      simp only [r,ite_eq_right hi,Nat.cast_add,Nat.cast_mul,cast_pred hp]
      rw [he]
      ring
  · by_cases hi : i=1
    · subst i
      have hr : (r:F)=2*j^2*(b:F) := by simp [r,y,b,hj]
      have ht : (t:F)=3*(a:F)^2-35 := by
        simp [t,x,a,cast_pred hp]
        ring
      have hb : (b:F)≠0 := by
        intro hz
        apply hn'
        rw [hr,hz,mul_zero]
      have hny : j*(b:F)≠(E F).negY (a:F) (j*(b:F)) := by
        intro hz
        have hY0 : j*(b:F)= -(j*(b:F)) := by simpa [negY,E] using hz
        have h0 : (2:F)*(j*(b:F))=0 := by linear_combination hY0
        exact hb ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)).resolve_left hj0)
      rw [slope_of_Y_ne rfl hny,hr,ht]
      dsimp only [E,negY]
      simp only [zero_mul,sub_zero,add_zero,mul_zero]
      have hh : j*(b:F)- -(j*(b:F))=2*j*(b:F) := by ring
      rw [hh]
      field_simp [hj0,h2,hb]
      ring
    · have hr : (r:F) = (x:F)-(a:F) := by
        simp [r,hi,cast_pred hp,sub_eq_add_neg]
      have ht : (t:F) = (y:F)-(b:F) := by
        simp [t,hi,cast_pred hp,sub_eq_add_neg]
      have hx' : (a:F)≠(x:F) := by
        intro he
        apply hn'
        rw [hr,he,sub_self]
      rw [slope_of_X_ne hx',hr,ht]
      have hd := sub_ne_zero.mpr hx'
      have he := sub_ne_zero.mpr (Ne.symm hx')
      field_simp [hd,he]
      ring

/-- Read genuine elliptic scalar multiplication off either companion table. -/
theorem line_points {e w:ℕ} {j:F} (hp:0<p) (hj:j^2=(e:F)) (hj0:j≠0)
    (h2:(2:F)≠0) (h7:(7:F)≠0) (hl:line p e w=true) :
    ∃ B:(E F).Point, addOrderOf B=p+1 ∧ (∀ i : ℕ, (0 < i) → (i ≤ p) →
      ∃ q:(E F).Nonsingular (bx w i:F) (j*(byc w i:F)),
        i • B=Point.some _ _ q) := by
  simp only [line,Bool.and_eq_true] at hl
  have hb := (eq_iff_cast (F:=F) (p:=p) _ _).mp hl.1.1.1
  simp only [Nat.cast_add,Nat.cast_mul,←hj] at hb
  have q₁ : (E F).Nonsingular (bx w 1:F) (j*(byc w 1:F)) := affine_from_eq h2 h7
    (show (j*(byc w 1:F))^2=(bx w 1:F)^3-35*(bx w 1:F)-98 by linear_combination hb)
  let B : (E F).Point := Point.some _ _ q₁
  have hm : ∀ i : ℕ, (0 < i) → (i ≤ p) → ∃ q:(E F).Nonsingular (bx w i:F) (j*(byc w i:F)),
      i • B=Point.some _ _ q := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ hi
      by_cases h0:i=0
      · subst i
        exact ⟨q₁,one_nsmul B⟩
      obtain ⟨q,hq⟩ := ih (by omega) (by omega)
      have hs : step p e w i=true := by
        have hi1 : 1 ≤ i := by omega
        have hmem : i-1 ∈ List.range (p-1) := List.mem_range.mpr (by omega)
        have hh := List.all_eq_true.mp hl.2 (i-1) hmem
        simpa only [Nat.sub_add_cancel hi1] using hh
      obtain ⟨u,hu⟩ := packed_step hp hj hj0 h2 hs q₁ q
      exact ⟨u,by rw [succ_nsmul,hq,add_comm]; exact hu⟩
  obtain ⟨qp,hqp⟩ := hm p hp le_rfl
  have hx := (eq_iff_cast (F:=F) (p:=p) _ _).mp hl.1.1.2
  have hy := (eq_iff_cast (F:=F) (p:=p) _ _).mp hl.1.2
  simp only [Nat.cast_add,Nat.cast_zero] at hy
  have hneg : p • B = -B := by
    rw [hqp]
    change Point.some _ _ qp= -(Point.some _ _ q₁)
    rw [Point.neg_some,Point.some.injEq]
    refine ⟨hx,?_⟩
    dsimp only [negY,E]
    linear_combination j*hy
  have hp1 : 0 < p+1 := by omega
  refine ⟨B,(addOrderOf_eq_iff hp1).mpr ⟨?_,?_⟩,hm⟩
  · rw [add_nsmul,one_nsmul,hneg,neg_add_cancel]
  intro i hi hi' h
  obtain ⟨q,hq⟩ := hm i hi' (by omega)
  exact Point.some_ne_zero q (hq.symm.trans h)

end
end FctCubeSeven.Grid

end

section

/-! Coverage of all projective prime-field points by the packed rows. -/
namespace FctCubeSeven.Grid

open Octic Octic.Flex Cyclic.Family
open scoped Classical

noncomputable section

def rowPoint (F:Type) [Field F] (g:Data) (r:ℕ) : Fin 3 → F :=
  ![(qx r:F),(qy g r:F),(qz g r:F)]

theorem checked_row {g:Data} (hg:check g=true) {r:ℕ} (hr:r≤g.p) :
    shape g r=true ∧ flip g r=true ∧ checkQ g r=true := by
  simp only [check,Bool.and_eq_true] at hg
  have h:= List.all_eq_true.mp hg.2 r (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem small_row {F:Type} [Field F] {g:Data} {r:ℕ}
    (hr:r<3) (hs:shape g r=true) :
    rowPoint F g r = if r=0 then ![1,0,0] else if r=1 then ![0,1,0] else ![0,0,1] := by
  interval_cases r <;>
    simp [shape, Bool.and_eq_true,beq_iff_eq] at hs <;>
    simp [rowPoint,qx,hs.1,hs.2]

theorem big_row {F:Type} [Field F] {g:Data} [CharP F g.p] {r:ℕ}
    (hr:3≤r) (hs:shape g r=true) :
    ((r-2:ℕ):F)*(qy g r:F)^2*(qz g r:F)=1 ∧ Clean (rowPoint F g r) ∧ qx r=1 := by
  have hx : qx r=1 := by
    unfold qx
    rw [ite_eq_right (by omega : ¬(r=1 ∨ r=2))]
  simp only [shape,ite_eq_right (by omega : ¬r<3),hx,Bool.and_eq_true] at hs
  have h₁ := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hs.1
  have h₂ := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hs.2
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h₁ h₂
  refine ⟨?_,?_,hx⟩
  · linear_combination h₁
  · change klein (qx r:F) (qy g r:F) (qz g r:F)=0
    rw [hx,Nat.cast_one]
    unfold klein
    linear_combination h₂

private theorem clean_normal {F:Type} [Field F] (x y:F)
    (h:klein 1 x y=0) : (1+x^2*y)*x^7= -(x^2*y)^3 := by
  unfold klein at h
  linear_combination x^6*h

private theorem prime_pow7 {p:ℕ} [Fact p.Prime] (hd:7∣p+1)
    {y z:ZMod p} (hy:y≠0) (hz:z≠0) (h:y^7=z^7) : y=z := by
  obtain ⟨a,ha⟩ := hd
  have hs : y^(p+1)=z^(p+1) := by rw [ha,pow_mul,pow_mul,h]
  simp only [pow_succ _ p,ZMod.pow_card,←pow_two] at hs
  calc
    y = y^7/(y^2)^3 := by field_simp [hy]
    _ = z^7/(z^2)^3 := by rw [h,hs]
    _ = z := by field_simp [hz]

private theorem clean_axis {F:Type} [Field F] {v:Fin 3 → F}
    (hv:Clean v) (hn:v≠0) (h:v 0*v 1*v 2=0) :
    ∃ d:F, d≠0 ∧ (v=d • ![1,0,0] ∨ v=d • ![0,1,0] ∨ v=d • ![0,0,1]) := by
  unfold Clean at hv
  generalize hx:v 0=x at hv h
  generalize hy:v 1=y at hv h
  generalize hz:v 2=z at hv h
  have hf : klein x y z=0 := hv
  have hneq : ¬ (x=0 ∧ y=0 ∧ z=0) := by
    intro hz'
    apply hn
    funext i
    fin_cases i
    · exact hx.trans hz'.1
    · exact hy.trans hz'.2.1
    · exact hz.trans hz'.2.2
  have he (a b c:F) (h₁:x=a) (h₂:y=b) (h₃:z=c) : v=![a,b,c] := by
    funext i
    fin_cases i
    · exact hx.trans h₁
    · exact hy.trans h₂
    · exact hz.trans h₃
  have hprod := mul_eq_zero.mp h
  rcases hprod with hxy | hz'
  · rcases mul_eq_zero.mp hxy with hx' | hy'
    · rw [hx'] at hf
      have hh : y^3*z=0 := by simpa [klein] using hf
      rcases mul_eq_zero.mp hh with hy' | hz'
      · have hy'' : y=0 := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hy'
        refine ⟨z,fun h0=>hneq ⟨hx',hy'',h0⟩,.inr (.inr ?_)⟩
        rw [he 0 0 z hx' hy'' rfl]
        funext j
        fin_cases j <;> simp
      · refine ⟨y,fun h0=>hneq ⟨hx',h0,hz'⟩,.inr (.inl ?_)⟩
        rw [he 0 y 0 hx' rfl hz']
        funext j
        fin_cases j <;> simp
    · rw [hy'] at hf
      have hh : z^3*x=0 := by simpa [klein] using hf
      rcases mul_eq_zero.mp hh with hz' | hx'
      · have hz'' : z=0 := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hz'
        refine ⟨x,fun h0=>hneq ⟨h0,hy',hz''⟩,.inl ?_⟩
        rw [he x 0 0 rfl hy' hz'']
        funext j
        fin_cases j <;> simp
      · refine ⟨z,fun h0=>hneq ⟨hx',hy',h0⟩,.inr (.inr ?_)⟩
        rw [he 0 0 z hx' hy' rfl]
        funext j
        fin_cases j <;> simp
  · rw [hz'] at hf
    have hh : x^3*y=0 := by simpa [klein] using hf
    rcases mul_eq_zero.mp hh with hx' | hy'
    · have hx'' : x=0 := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hx'
      refine ⟨y,fun h0=>hneq ⟨hx'',h0,hz'⟩,.inr (.inl ?_)⟩
      rw [he 0 y 0 hx'' rfl hz']
      funext j
      fin_cases j <;> simp
    · refine ⟨x,fun h0=>hneq ⟨h0,hy',hz'⟩,.inl ?_⟩
      rw [he x 0 0 rfl hy' hz']
      funext j
      fin_cases j <;> simp

theorem row_complete {g:Data} [Fact g.p.Prime] (hd:7∣g.p+1)
    (hg:check g=true) {v:Fin 3 → ZMod g.p} (hv:Clean v) (hn:v≠0) :
    ∃ r:ℕ, r≤g.p ∧ ∃ a:ZMod g.p, a≠0 ∧ v=a • rowPoint (ZMod g.p) g r := by
  have hp : 2≤g.p := (Fact.out : g.p.Prime).two_le
  by_cases hprod : v 0*v 1*v 2=0
  · obtain ⟨a,ha,he⟩ := clean_axis hv hn hprod
    rcases he with h | h | h
    · have hs := small_row (F:=ZMod g.p) (r:=0) (by decide) (checked_row hg (by omega)).1
      exact ⟨0,by omega,a,ha,by simpa [hs] using h⟩
    · have hs := small_row (F:=ZMod g.p) (r:=1) (by decide) (checked_row hg (by omega)).1
      exact ⟨1,by omega,a,ha,by simpa [hs] using h⟩
    · have hs := small_row (F:=ZMod g.p) (r:=2) (by decide) (checked_row hg hp).1
      exact ⟨2,hp,a,ha,by simpa [hs] using h⟩
  let a := v 0
  have ha : a≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  let v' := a⁻¹ • v
  have h0 : v' 0=1 := inv_mul_cancel₀ ha
  let y := v' 1
  let z := v' 2
  have hy : y≠0 := mul_ne_zero (inv_ne_zero ha) (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
  have hz : z≠0 := mul_ne_zero (inv_ne_zero ha) (mul_ne_zero_iff.mp hprod).2
  let τ := y^2*z
  have hτ : τ≠0 := mul_ne_zero (pow_ne_zero _ hy) hz
  have hc : klein 1 y z=0 := by
    have hh : klein (v' 0) (v' 1) (v' 2)=0 := scale hv a⁻¹
    simpa only [h0] using hh
  have hsum : 1+τ≠0 := by
    intro h
    have hh : (1+τ)*y^7= -(τ^3) := clean_normal y z hc
    rw [h,zero_mul] at hh
    exact pow_ne_zero 3 hτ (neg_eq_zero.mp hh.symm)
  let t := τ⁻¹
  have ht : t≠0 := inv_ne_zero hτ
  have ht' : t≠ -1 := by
    intro he
    apply hsum
    have hh : t*τ=1 := inv_mul_cancel₀ hτ
    rw [he] at hh
    linear_combination -hh
  have htval : 0<t.val := Nat.pos_of_ne_zero (fun h=>ht ((ZMod.val_eq_zero t).mp h))
  have htlt : t.val<g.p-1 := by
    have hlt := ZMod.val_lt t
    by_contra! h
    have he : g.p=(g.p-1)+1 := by omega
    have hval : t.val=g.p-1 := by omega
    apply ht'
    have hneg : ((g.p-1:ℕ):ZMod g.p)=-1 := by
      have hh := congrArg (fun n:ℕ => (n:ZMod g.p)) he
      rw [Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero (ZMod g.p) g.p] at hh
      linear_combination -hh
    rw [←ZMod.natCast_zmod_val t,hval,hneg]
  let r := t.val+2
  have hr : r≤g.p := by omega
  have h3 : 3≤r := by omega
  obtain ⟨hrec,hclean,hqx⟩ := big_row (F:=ZMod g.p) h3 (checked_row hg hr).1
  have hrec' : t*(qy g r:ZMod g.p)^2*(qz g r:ZMod g.p)=1 := by
    have hh : r-2=t.val := by omega
    simpa only [hh,ZMod.natCast_zmod_val] using hrec
  have hrowprod : (qy g r:ZMod g.p)^2*(qz g r:ZMod g.p)=τ := by
    apply mul_left_cancel₀ ht
    rw [←mul_assoc,hrec']
    exact (inv_mul_cancel₀ hτ).symm
  let Y : ZMod g.p := qy g r
  let Z : ZMod g.p := qz g r
  have hyz : Y^2*Z=τ := hrowprod
  have hY : Y≠0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hyz
    exact hτ hyz.symm
  have hcr : klein 1 Y Z=0 := by
    change klein (qx r:ZMod g.p) Y Z=0 at hclean
    simpa only [hqx,Nat.cast_one] using hclean
  have h7 : y^7=Y^7 := by
    apply mul_left_cancel₀ hsum
    have hy7 : (1+τ)*y^7= -(τ^3) := clean_normal y z hc
    have hY7 := clean_normal Y Z hcr
    rw [hyz] at hY7
    exact hy7.trans hY7.symm
  have hey : y=Y := prime_pow7 hd hy hY h7
  have hez : z=Z := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hY)
    change Y^2*z=Y^2*Z
    rw [hyz]
    rw [←hey]
  have hw : v'=rowPoint (ZMod g.p) g r := by
    funext j
    fin_cases j
    · simpa [rowPoint,hqx] using h0
    · exact hey
    · exact hez
  refine ⟨r,hr,a,ha,?_⟩
  rw [←hw]
  change v=a • (a⁻¹ • v)
  rw [←mul_smul,mul_inv_cancel₀ ha,one_smul]

end
end FctCubeSeven.Grid

end

section

/-! The checked secants of conjugate quotient points give both actual traces. -/
namespace FctCubeSeven.Grid

open WeierstrassCurve WeierstrassCurve.Affine Cyclic
open scoped Classical

noncomputable section

variable {F:Type} [Field F]

private theorem sum_eq {x y X Y a b m:F} (P:(E F).Nonsingular x y)
    (Q:(E F).Nonsingular X Y) (R:(E F).Nonsingular a b)
    (hn:x≠X) (hm:(E F).slope x X y Y=m)
    (hx:m^2-(x+X)=a) (hy:m*(x-a)-y=b) :
    Point.some _ _ P+Point.some _ _ Q=Point.some _ _ R := by
  rw [Point.add_of_X_ne hn,Point.some.injEq,hm]
  have hX : (E F).addX x X m=a := by
    dsimp only [E,addX]
    linear_combination hx
  refine ⟨hX,?_⟩
  rw [addY,negY,negAddY,hX]
  dsimp only [E]
  linear_combination hy

/-- Interpret both checked secant equations as equalities of elliptic points.
    The target of the first trace uses y=B, while that of the second uses I*C. -/
theorem secant_traces {I h u v r t a b A B:F} (h2:(2:F)≠0)
    (hI:I≠0) (hh:h≠0) (hv:v≠0)
    (p:(E F).Nonsingular ((u+I*v)/h) ((r+I*t)/h))
    (q:(E F).Nonsingular ((u-I*v)/h) ((r-I*t)/h))
    (b0:(E F).Nonsingular a b) (c0:(E F).Nonsingular A (I*B))
    (hx : v^2*(h*a+2*u)=h*t^2)
    (hy : v*(h*b+r)+t*h*a=t*u)
    (hX : I^2*v^2*(h*A+2*u)=h*r^2)
    (hY : I^2*v*(h*B+t)+r*h*A=r*u) :
    Point.some _ _ p+Point.some _ _ q=Point.some _ _ b0 ∧
    Point.some _ _ p-Point.some _ _ q=Point.some _ _ c0 := by
  let x := (u+I*v)/h
  let X := (u-I*v)/h
  let y := (r+I*t)/h
  let Y := (r-I*t)/h
  have hxx : x+X=2*u/h := by dsimp [x,X]; ring
  have hdiff : x-X=2*I*v/h := by dsimp [x,X]; ring
  have hn : x≠X := by
    intro he
    rw [he,sub_self] at hdiff
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero h2 hI) hv) hh) hdiff.symm
  have hm : (E F).slope x X y Y=t/v := by
    rw [slope_of_X_ne hn,hdiff]
    dsimp [y,Y]
    field_simp [h2,hI,hh,hv] <;> ring
  have hm' : (E F).slope x X y ((E F).negY X Y)=r/(I*v) := by
    rw [slope_of_X_ne hn,hdiff]
    dsimp [y,Y,negY,E]
    field_simp [h2,hI,hh,hv] <;> ring
  have ha : (t/v)^2-(x+X)=a := by
    rw [hxx]
    field_simp [hh,hv]
    linear_combination -hx
  have hb : (t/v)*(x-a)-y=b := by
    calc
      _ = (t*(u-h*a)-v*r)/(v*h) := by
        dsimp [x,y]
        field_simp [hh,hv] <;> ring
      _ = b := (div_eq_iff (mul_ne_zero hv hh)).mpr (by linear_combination -hy)
  have hA : (r/(I*v))^2-(x+X)=A := by
    rw [hxx]
    field_simp [hh,hv,hI]
    linear_combination -hX
  have hB : (r/(I*v))*(x-A)-y=I*B := by
    calc
      _ = (r*(u-h*A)-I^2*v*t)/(I*v*h) := by
        dsimp [x,y]
        field_simp [hh,hv,hI] <;> ring
      _ = I*B := (div_eq_iff (mul_ne_zero (mul_ne_zero hI hv) hh)).mpr
        (by linear_combination -hY)
  refine ⟨sum_eq p q b0 hn hm ha hb,?_⟩
  rw [sub_eq_add_neg,Point.neg_some]
  exact sum_eq p ((nonsingular_neg _ _).mpr q) c0 hn hm' hA hB

/-- When the rational trace is zero only the conjugate pair doubles. -/
theorem opposite_traces {I h u v r t A B:F}
    (hh:h≠0)
    (p:(E F).Nonsingular ((u+I*v)/h) ((r+I*t)/h))
    (q:(E F).Nonsingular ((u-I*v)/h) ((r-I*t)/h))
    (c0:(E F).Nonsingular A (I*B))
    (hv:v=0) (hr:r=0) (ha:u=h*A) (hb:t=h*B) :
    Point.some _ _ p+Point.some _ _ q=0 ∧
    Point.some _ _ p-Point.some _ _ q=(2:ℕ) • Point.some _ _ c0 := by
  have hp : Point.some _ _ p=Point.some _ _ c0 := by
    rw [Point.some.injEq,hv,hr,ha,hb]
    constructor <;> field_simp [hh] <;> ring
  have hq : Point.some _ _ q= -Point.some _ _ c0 := by
    rw [Point.neg_some,Point.some.injEq,hv,hr,ha,hb]
    dsimp only [negY,E]
    constructor <;> field_simp [hh] <;> ring
  rw [hp,hq,add_neg_cancel,sub_neg_eq_add,two_nsmul]
  exact ⟨rfl,rfl⟩

variable {g:Data} [CharP F g.p]

private theorem cast_d (hp:0<g.p) : ((g.p-1:ℕ):F) = -1 := by
  have hs := congrArg (fun n:ℕ => (n:F)) (Nat.sub_add_cancel (by omega : 1≤g.p))
  rw [Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero F g.p] at hs
  linear_combination hs

/-- A boolean trace row binds its two scalar labels to the genuine group
    once the input affine coordinates are supplied. The x/y coordinates of
    both multiples are supplied by the checked companion lines. -/
theorem traces_sound {I:F} (h2:(2:F)≠0) (hI:I≠0) (hD:I^2=(g.D:F))
    {h u v r t a b:ℕ} (hh:(h:F)≠0)
    (hc:traces g h u v r t a b=true)
    {B C:(E F).Point}
    (bline:∀ j:ℕ, 0<j → j≤g.p → ∃ q:(E F).Nonsingular (bx g.B j:F) (byc g.B j:F),
      j • B=Point.some _ _ q)
    (cline:∀ j:ℕ, 0<j → j≤g.p → ∃ q:(E F).Nonsingular (bx g.C j:F) (I*(byc g.C j:F)),
      j • C=Point.some _ _ q)
    (p:(E F).Nonsingular ((u+I*v)/h) ((r+I*t)/h))
    (q:(E F).Nonsingular ((u-I*v)/h) ((r-I*t)/h)) :
    Point.some _ _ p+Point.some _ _ q=a • B ∧
      Point.some _ _ p-Point.some _ _ q=(if a=0 then 2*b else b) • C := by
  simp only [traces,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha,hb0⟩,hb1⟩,ht⟩ := hc
  obtain ⟨cc,hcc⟩ := cline b hb0 hb1
  by_cases h0:a=0
  · rw [ite_eq_left h0] at ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hv,hr⟩,hu⟩,htt⟩ := ht
    have hv' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hv
    have hr' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hr
    have hu' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hu
    have ht' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp htt
    push_cast at hv' hr' hu' ht'
    have he := opposite_traces hh p q cc hv' hr' hu' ht'
    have hd : (2*b) • C = 2 • Point.some _ _ cc := by
      rw [Nat.mul_comm 2 b,mul_nsmul,hcc]
    rw [ite_eq_left h0,h0,zero_nsmul,hd]
    exact he
  rw [ite_eq_right h0] at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hv,hx⟩,hy⟩,hX⟩,hY⟩ := ht
  have hv' : (v:F)≠0 := by
    intro h
    have he := (eq_iff_cast (F:=F) (p:=g.p) v 0).mpr (by simpa using h)
    simp [he] at hv
  have hx' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hx
  have hy' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hy
  have hX' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hX
  have hY' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hY
  push_cast at hx' hy' hX' hY'
  obtain ⟨bb,hbb⟩ := bline a (by omega) ha
  rw [ite_eq_right h0,hbb,hcc]
  refine secant_traces h2 hI hh hv' p q bb cc ?_ hy' ?_ ?_
  · linear_combination hx'
  · rw [hD]
    linear_combination hX'
  · rw [hD]
    linear_combination hY'

end
end FctCubeSeven.Grid

end

section

/-! The checked real/imaginary coefficients are actual seventh-root powers. -/
namespace FctCubeSeven.Grid

open Matrix Octic Octic.Flex Cyclic Cyclic.Family WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {F:Type} [Field F]

structure Powers (g:Data) (I z:F) : Prop where
  seventh : z^7=1
  one : z=(g.a:F)+(g.b:F)*I
  two : z^2=(g.a2:F)+(g.b2:F)*I
  three : z^3=(g.a4:F)-(g.b4:F)*I
  four : z^4=(g.a4:F)+(g.b4:F)*I
  five : z^5=(g.a2:F)-(g.b2:F)*I
  six : z^6=(g.a:F)-(g.b:F)*I

def coeffCheck (g:Data) : Bool :=
  eq g.p (g.a*g.a) (1+g.D*g.b*g.b) &&
  eq g.p (g.a*g.a+g.D*g.b*g.b) g.a2 &&
  eq g.p (2*g.a*g.b) g.b2 &&
  eq g.p (g.a2*g.a2+g.D*g.b2*g.b2) g.a4 &&
  eq g.p (2*g.a2*g.b2) g.b4

theorem coeff13 : coeffCheck g13=true := by decide +kernel
theorem coeff97 : coeffCheck g97=true := by decide +kernel
theorem coeff167 : coeffCheck g167=true := by decide +kernel
theorem coeff251 : coeffCheck g251=true := by decide +kernel
theorem coeff461 : coeffCheck g461=true := by decide +kernel
theorem coeff503 : coeffCheck g503=true := by decide +kernel

variable {g:Data} [CharP F g.p]

private theorem powers_of {I z:F} (hI:I^2=(g.D:F))
    (h0:z=(g.a:F)+(g.b:F)*I) (hz:z^7=1) (hc:coeffCheck g=true) :
    Powers g I z := by
  simp only [coeffCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hn,hr2⟩,hi2⟩,hr4⟩,hi4⟩ := hc
  have hn' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hn
  have hr2' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hr2
  have hi2' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hi2
  have hr4' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hr4
  have hi4' := (eq_iff_cast (F:=F) (p:=g.p) _ _).mp hi4
  push_cast at hn' hr2' hi2' hr4' hi4'
  have h2 : z^2=(g.a2:F)+(g.b2:F)*I := by
    rw [h0]
    linear_combination (g.b:F)^2*hI+hr2'+I*hi2'
  have h4 : z^4=(g.a4:F)+(g.b4:F)*I := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,h2]
    linear_combination (g.b2:F)^2*hI+hr4'+I*hi4'
  have h6 : z^6=(g.a:F)-(g.b:F)*I := by
    have hn0 : z≠0 := by
      intro he
      rw [he,zero_pow (by decide : (7:ℕ)≠0)] at hz
      exact zero_ne_one hz
    apply mul_right_cancel₀ hn0
    rw [←pow_succ,hz]
    conv_rhs => rw [h0]
    linear_combination (g.b:F)^2*hI-hn'
  have h5 : z^5=(g.a2:F)-(g.b2:F)*I := by
    have he : (z^6)^2=z^5 := by rw [←pow_mul,show 6*2=7+5 from rfl,pow_add,hz,one_mul]
    rw [←he,h6]
    linear_combination (g.b:F)^2*hI+hr2'-I*hi2'
  have h3 : z^3=(g.a4:F)-(g.b4:F)*I := by
    have he : (z^5)^2=z^3 := by rw [←pow_mul,show 5*2=7+3 from rfl,pow_add,hz,one_mul]
    rw [←he,h5]
    linear_combination (g.b2:F)^2*hI+hr4'-I*hi4'
  exact ⟨hz,h0,h2,h3,h4,h5,h6⟩

theorem signed_powers {I:F} (hI:I^2=(g.D:F)) (hc:coeffCheck g=true)
    (hz:((g.a:F)+(g.b:F)*I)^7=1) (b:Bool) :
    Powers g (if b then -I else I)
      (if b then ((g.a:F)+(g.b:F)*I)^6 else (g.a:F)+(g.b:F)*I) := by
  let z : F := (g.a:F)+(g.b:F)*I
  have hz' : z^7=1 := hz
  have hp : Powers g I z := powers_of hI rfl hz hc
  cases b
  · exact hp
  have hzz : (z^6)^7=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hz',one_pow]
  apply powers_of _ _ hzz hc
  · simp [hI]
  · change z^6=(g.a:F)+(g.b:F)*(-I)
    rw [hp.six]
    ring

end
end FctCubeSeven.Grid

end

section

/-! The C9 survivor tags and their rational representatives. The two
prime trails below must use the same three integral coefficients. -/
namespace FctCubeSeven.C9.Odd

open Grid Grid.Sieve

abbrev lane : Fin 4 := 2

def mark (s : Bool) : Fin 3 → ℚ := if s then ![1,1,0] else ![0,0,1]
def pivotCoord (s : Bool) : Fin 3 := if s then 0 else 2
def mainRow (s : Bool) : ℕ := if s then 60 else 150
def auxRow (s : Bool) : ℕ := if s then 29 else 111

def markRatio (s : Bool) : ℤ × ℕ :=
  if s then (2136119224668486943257,126521958545506730696) else (8,9)

theorem mark_pivot (s : Bool) : mark s (pivotCoord s) = 1 := by
  cases s <;> decide +kernel

theorem mark_curve (s : Bool) : Quartic 8 (mark s 0) (mark s 1) (mark s 2) = 0 := by
  cases s <;> decide +kernel

theorem mark_table (s : Bool) :
    ((8 : Fin 10),mark s 0,mark s 1,mark s 2,markRatio s) ∈ PointTable := by
  cases s <;> decide +kernel

theorem main_marks (s : Bool) :
    (if s then (main lane).A else (main lane).o) = mainRow s := by
  cases s <;> decide +kernel

theorem aux_marks (s : Bool) :
    (if s then (aux lane).A else (aux lane).o) = auxRow s := by
  cases s <;> decide +kernel

theorem c9_aux_prime : (aux lane).g.p = 167 := by decide +kernel

theorem protected_from_trails {r b : ℕ} {a h k : ℤ}
    (h3 : ¬ 3 ∣ a ∨ ¬ 3 ∣ h ∨ ¬ 3 ∣ k)
    (h7 : ¬ 7 ∣ a ∨ ¬ 7 ∣ h ∨ ¬ 7 ∣ k)
    (hr : r ≤ 251) (hb : b ≤ 167)
    (hm : (main lane).holds lane r a h k)
    (hx : (aux lane).holds lane b a h k) :
    a ≠ 0 ∧ ∃ s : Bool, r = mainRow s := by
  have hb' : b ≤ (aux lane).g.p := by simpa only [c9_aux_prime] using hb
  obtain ⟨ha,hrow⟩ := rows h3 h7 hr hb' hm hx
  refine ⟨ha,?_⟩
  rcases hrow with ho | hp | ⟨hi,_⟩
  · exact ⟨false,ho.trans (main_marks false)⟩
  · exact ⟨true,hp.trans (main_marks true)⟩
  · exact ((by decide : lane ≠ 0) hi).elim

/-- Actual projective proportionality over the comparison field suffices.
The rational multiplier is the already rational pivot coordinate. -/
theorem known_of_field_scale {K : Type} [Field K] [CharZero K]
    (s : Bool) (q : Fin 3 → ℚ) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ i : Fin 3, u * (q i : K) = v * (mark s i : K)) :
    KnownPoint 8 (q 0) (q 1) (q 2) := by
  have hs : u * (q (pivotCoord s) : K) = v := by
    simpa only [mark_pivot,Rat.cast_one,mul_one] using he (pivotCoord s)
  have hq : q (pivotCoord s) ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,mul_zero] at hs
    exact hv hs.symm
  have hloc (i : Fin 3) : (q i : K) = (q (pivotCoord s) : K) * (mark s i : K) := by
    apply mul_left_cancel₀ hu
    rw [←mul_assoc,hs]
    exact he i
  have hrat (i : Fin 3) : q i = q (pivotCoord s) * mark s i := by
    exact_mod_cast hloc i
  exact ⟨mark s 0,mark s 1,mark s 2,markRatio s,mark_table s,
    q (pivotCoord s),hq,hrat 0,hrat 1,hrat 2⟩

end FctCubeSeven.C9.Odd

end
