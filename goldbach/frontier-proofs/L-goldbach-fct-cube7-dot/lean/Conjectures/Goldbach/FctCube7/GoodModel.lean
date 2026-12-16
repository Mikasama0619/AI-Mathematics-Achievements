import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Lifts
import Conjectures.Goldbach.FctCube7.KleinBridge
import Conjectures.Goldbach.FctCube7.ReductionDescent
import Conjectures.Goldbach.FctCube7.ReductionArithmetic
import Conjectures.Goldbach.FctCube7.KleinRootMod
import Conjectures.Goldbach.FctCube7.SmoothPrepared

/-!
Good reduction of elliptic curves at a valuation of arbitrary rank.
Write integral congruences by giving their residue rather than
choosing representatives. For points specializing to infinity use
u = 1/x, v = y/x²; these are both in the maximal ideal. The secant
from an integral point to such a point has a pole, but its products
with u and v are integral with residues zero and one respectively.
-/

namespace FctCubeSeven.Good
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {k F : Type} [Field k] [Field F] {V : ValuationSubring k} {ρ : V →+* F}
    {x y : k} {a b : F}

def Maps {V : ValuationSubring k} (ρ : V →+* F) (x : k) (a : F) :=
  ∃ t:V, V.subtype t=x ∧ ρ t=a

theorem Maps.of_mem (ρ : V →+* F) (h:x∈V) : Maps ρ x (ρ ⟨x,h⟩) :=
  ⟨⟨x,h⟩,rfl,rfl⟩

theorem Maps.mem (h:Maps ρ x a) : x∈V := by
  obtain ⟨u,rfl,_⟩ := h
  exact u.2

theorem Maps.agree (h:Maps ρ x a) (h':Maps ρ x b) : a=b := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨w,e,rfl⟩ := h'
  exact congrArg ρ (V.subtype_injective e).symm

theorem Maps.ne (h:Maps ρ x a) (h':Maps ρ y b) (e:a≠b) : x≠y := by
  rintro rfl
  exact e (h.agree h')

theorem Maps.zero (ρ:V →+* F) : Maps ρ 0 0 :=
  ⟨0,map_zero _,map_zero _⟩

theorem Maps.one (ρ:V →+* F) : Maps ρ 1 1 :=
  ⟨1,map_one _,map_one _⟩

theorem Maps.num (ρ:V →+* F) (n:ℕ) [Nat.AtLeastTwo n] :
    Maps ρ (ofNat(n):k) (ofNat(n):F) :=
  ⟨ofNat(n),map_ofNat _ _,map_ofNat _ _⟩

theorem Maps.int (ρ:V →+* F) (n:ℤ) : Maps ρ (n:k) (n:F) :=
  ⟨n,map_intCast _ _,map_intCast _ _⟩

theorem Maps.add (hx:Maps ρ x a) (hy:Maps ρ y b) : Maps ρ (x+y) (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨t,rfl,rfl⟩ := hy
  exact ⟨u+t,map_add _ _ _,map_add _ _ _⟩

theorem Maps.sub (hx:Maps ρ x a) (hy:Maps ρ y b) : Maps ρ (x-y) (a-b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨t,rfl,rfl⟩ := hy
  exact ⟨u-t,map_sub _ _ _,map_sub _ _ _⟩

theorem Maps.neg (hx:Maps ρ x a) : Maps ρ (-x) (-a) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨-u,map_neg _ _,map_neg _ _⟩

theorem Maps.mul (hx:Maps ρ x a) (hy:Maps ρ y b) : Maps ρ (x*y) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨t,rfl,rfl⟩ := hy
  exact ⟨u*t,map_mul _ _ _,map_mul _ _ _⟩

theorem Maps.pow (hx:Maps ρ x a) (n:ℕ) : Maps ρ (x^n) (a^n) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^n,map_pow _ _ _,map_pow _ _ _⟩

theorem Maps.inv [IsLocalHom ρ] (hx:Maps ρ x a) (h:a≠0) : Maps ρ x⁻¹ a⁻¹ := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := isUnit_of_map_unit ρ u (isUnit_iff_ne_zero.mpr h)
  exact ⟨↑(w⁻¹),by simp,by simp⟩

theorem Maps.div [IsLocalHom ρ] (hx:Maps ρ x a) (hy:Maps ρ y b) (h:b≠0) :
    Maps ρ (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem Maps.inv_zero (ρ : V →+* F) [IsLocalHom ρ] (hx:x∉V) :
    Maps ρ x⁻¹ 0 := by
  have hh := Maps.of_mem ρ ((V.mem_or_inv_mem x).resolve_left hx)
  by_cases he : ρ ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left hx⟩=0
  · rwa [he] at hh
  exact (hx (by simpa only [inv_inv] using (hh.inv he).mem)).elim

private theorem integral_quad (ρ:V →+* F) [IsLocalHom ρ]
    {c d:k} {t u:F} (hc:Maps ρ c t) (hd:Maps ρ d u) (e:y^2+c*y=d) :
    y∈V := by
  by_contra hn
  have hy : y≠0 := fun h => hn (h ▸ V.zero_mem)
  have hm := ((hd.mul (Maps.inv_zero ρ hn)).sub hc).mem
  rw [show d*y⁻¹-c=y by rw [←e];field_simp;ring] at hm
  exact hn hm

structure GoodModel {V : ValuationSubring k} (ρ : V →+* F) (W : Affine k)
    (Z : Affine F) : Prop where
  c1 : Maps ρ W.a₁ Z.a₁
  c2 : Maps ρ W.a₂ Z.a₂
  c3 : Maps ρ W.a₃ Z.a₃
  c4 : Maps ρ W.a₄ Z.a₄
  c6 : Maps ρ W.a₆ Z.a₆
  smooth : Z.Δ≠0

namespace GoodModel
variable {W : Affine k} {Z : Affine F} (h : GoodModel ρ W Z)
include h

theorem equation (he:W.Equation x y) (hx:Maps ρ x a) (hy:Maps ρ y b) :
    Z.Nonsingular a b := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero h.smooth,equation_iff]
  rw [equation_iff] at he
  have hl := ((hy.pow 2).add ((h.c1.mul hx).mul hy)).add (h.c3.mul hy)
  rw [he] at hl
  exact hl.agree ((((hx.pow 3).add (h.c2.mul (hx.pow 2))).add (h.c4.mul hx)).add h.c6)

variable [IsLocalHom ρ]

theorem integral (he:W.Equation x y) (hx:x∈V) : y∈V := by
  have H := Maps.of_mem ρ hx
  apply integral_quad ρ ((h.c1.mul H).add h.c3)
    ((((H.pow 3).add (h.c2.mul (H.pow 2))).add (h.c4.mul H)).add h.c6)
  rw [equation_iff] at he
  linear_combination he

theorem infinite (he:W.Equation x y) (hx:x∉V) : Maps ρ (y*x⁻¹^2) 0 := by
  have hx₀ : x≠0 := fun h => hx (h ▸ V.zero_mem)
  have hu := Maps.inv_zero ρ hx
  let u := x⁻¹
  let v := y*u^2
  have hc : Maps ρ (W.a₁*u+W.a₃*u^2) 0 := by
    simpa [u] using (h.c1.mul hu).add (h.c3.mul (hu.pow 2))
  have hd : Maps ρ (u+W.a₂*u^2+W.a₄*u^3+W.a₆*u^4) 0 := by
    simpa [u] using ((hu.add (h.c2.mul (hu.pow 2))).add (h.c4.mul (hu.pow 3))).add
      (h.c6.mul (hu.pow 4))
  have e : v^2+(W.a₁*u+W.a₃*u^2)*v=u+W.a₂*u^2+W.a₄*u^3+W.a₆*u^4 := by
    rw [equation_iff] at he
    unfold v u
    field_simp
    linear_combination he
  have hv := Maps.of_mem ρ (integral_quad ρ hc hd e)
  have hm := (hv.pow 2).add (hc.mul hv)
  rw [e] at hm
  have hz := hm.agree hd
  rw [zero_mul,add_zero,sq_eq_zero_iff] at hz
  rwa [hz] at hv

set_option maxHeartbeats 800000 in
theorem line (he:W.Equation x y) (hx:x∉V)
    {r s:k} {c d:F} (hr:Maps ρ r c) (hs:Maps ρ s d) :
    Maps ρ (W.addX r x ((s-y)/(r-x))) c ∧ Maps ρ (W.addY r x s ((s-y)/(r-x))) d := by
  have hx₀ : x≠0 := fun h => hx (h ▸ V.zero_mem)
  have hrx : r≠x := fun h => hx (h ▸ hr.mem)
  let u := x⁻¹
  let v := y*u^2
  let L := (s-y)/(r-x)
  have hu : Maps ρ u 0 := Maps.inv_zero ρ hx
  have hv : Maps ρ v 0 := h.infinite he hx
  let D := 1-r*u
  have hD : Maps ρ D 1 := by simpa using (Maps.one ρ).sub (hr.mul hu)
  have hD₀ := hD.ne (Maps.zero ρ) one_ne_zero
  have hL : L*D=(y-s)*u := by
    unfold L D u
    field_simp
    ring
  rw [equation_iff] at he
  have lu : Maps ρ (L*u) 0 := by
    have e : L*u=(v-s*u^2)/D := by
      rw [eq_div_iff hD₀]
      unfold v
      linear_combination u*hL
    rw [e]
    simpa using (hv.sub (hs.mul (hu.pow 2))).div hD one_ne_zero
  have lv : Maps ρ (L*v) 1 := by
    have e : L*v=(1+W.a₂*u+W.a₄*u^2+W.a₆*u^3-
        (W.a₁+W.a₃*u)*v-s*u*v)/D := by
      rw [eq_div_iff hD₀]
      have hh : (y-s)*u*v=1+W.a₂*u+W.a₄*u^2+W.a₆*u^3-
          (W.a₁+W.a₃*u)*v-s*u*v := by
        unfold v u
        field_simp
        linear_combination he
      rw [←hh,show L*v*D=L*D*v by ring,hL]
    rw [e]
    simpa using (((((Maps.one ρ).add (h.c2.mul hu)).add (h.c4.mul (hu.pow 2))).add
      (h.c6.mul (hu.pow 3))).sub ((h.c1.add (h.c3.mul hu)).mul hv) |>.sub
        ((hs.mul hu).mul hv)).div hD one_ne_zero
  let A := W.a₄-W.a₁*s+2*r*W.a₂+3*r^2
  let B := W.a₆+s^2+W.a₁*s*r-r^2*(W.a₂+2*r)
  let C := 2*s+W.a₁*r+W.a₃
  have hA := ((h.c4.sub (h.c1.mul hs)).add (((Maps.num ρ 2).mul hr).mul h.c2)).add
    ((Maps.num ρ 3).mul (hr.pow 2))
  have hB := ((h.c6.add (hs.pow 2)).add ((h.c1.mul hs).mul hr)).sub
    ((hr.pow 2).mul (h.c2.add ((Maps.num ρ 2).mul hr)))
  have hC := (((Maps.num ρ 2).mul hs).add (h.c1.mul hr)).add h.c3
  have eX : (W.addX r x L-r)*D^2=A*u+B*u^2-C*v := by
    have hw : L*(x-r)=y-s := by unfold L;field_simp;ring
    have hq : (W.addX r x L-r)*(x-r)^2=A*x+B-C*y := by
      unfold addX A B C
      linear_combination he+((L+W.a₁)*(x-r)+(y-s))*hw
    rw [show D=(x-r)*u by unfold D u;field_simp,mul_pow,←mul_assoc,hq]
    unfold v u
    field_simp
  have hX : Maps ρ (W.addX r x L) c := by
    have e : W.addX r x L=(A*u+B*u^2-C*v)/D^2+r := by
      rw [← eX,mul_div_cancel_right₀ _ (pow_ne_zero 2 hD₀),sub_add_cancel]
    rw [e]
    simpa using ((((hA.mul hu).add (hB.mul (hu.pow 2))).sub (hC.mul hv)).div
      (hD.pow 2) (pow_ne_zero 2 one_ne_zero)).add hr
  have hY : Maps ρ (L*(W.addX r x L-r)) (-(2*d+Z.a₁*c+Z.a₃)) := by
    have e : L*(W.addX r x L-r)=(A*(L*u)+B*(L*u)*u-C*(L*v))/D^2 := by
      rw [eq_div_iff (pow_ne_zero 2 hD₀),mul_assoc,eX]
      ring
    rw [e]
    simpa using (((hA.mul lu).add ((hB.mul lu).mul hu)).sub (hC.mul lv)).div
      (hD.pow 2) (pow_ne_zero 2 one_ne_zero)
  refine ⟨hX,?_⟩
  have ht := ((((hY.add hs).neg).sub (h.c1.mul hX)).sub h.c3)
  rw [show -(-(2*d+Z.a₁*c+Z.a₃)+d)-Z.a₁*c-Z.a₃=d by ring] at ht
  exact ht

end GoodModel
end
end FctCubeSeven.Good

/-!
An additive reduction homomorphism, with no restriction on the
ramification. The auxiliary point is chosen by avoiding seven residues.
Two points with coincident or vertical reductions are handled by
associativity, never by dividing a slope by a zero residue.
-/

namespace FctCubeSeven.Good
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {k F : Type} [Field k] [Field F] {V : ValuationSubring k} {ρ : V →+* F}

open Polynomial in
theorem closed [IsAlgClosed k] (hs : Function.Surjective ρ) : IsAlgClosed F := by
  apply IsAlgClosed.of_exists_root
  intro f hf hi
  obtain ⟨g,rfl,hd,hm⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective hs f) hf
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero k g
    (by rw [hd];exact (degree_pos_of_irreducible hi).ne')
  have hu : IsIntegral V x := ⟨g,hm,hx⟩
  obtain ⟨t,rfl⟩ := (isIntegrallyClosed_iff k).mp inferInstance hu
  have ht : g.eval t=0 := by
    apply (IsFractionRing.injective V k)
    rw [map_zero]
    rw [aeval_def,eval₂_eq_eval_map,eval_map_apply] at hx
    exact hx
  exact ⟨ρ t,by rw [eval_map_apply,ht,map_zero]⟩

namespace GoodModel
variable {W : Affine k} {Z : Affine F} [IsLocalHom ρ]
    (h:GoodModel ρ W Z)

def point : W.Point → Z.Point
  | .zero => 0
  | .some x _y p =>
    if hx:x∈V then
      .some _ _ (h.equation p.1 (Maps.of_mem ρ hx) (Maps.of_mem ρ (h.integral p.1 hx)))
    else 0

theorem point_zero : h.point 0=0 := rfl

theorem point_some {x y:k} {a b:F} (p:W.Nonsingular x y)
    (hx:Maps ρ x a) (hy:Maps ρ y b) (q:Z.Nonsingular a b) :
    h.point (.some x y p)=.some a b q := by
  rw [point,dite_eq_left hx.mem,Point.some.injEq]
  exact ⟨(Maps.of_mem ρ hx.mem).agree hx,(Maps.of_mem ρ _).agree hy⟩

theorem point_far {x y:k} (p:W.Nonsingular x y) (hx:x∉V) :
    h.point (.some x y p)=0 := by rw [point,dite_eq_right hx]

theorem affine_fibre (P:W.Point) (hn:h.point P≠0) :
    ∃ x y:k, ∃ p:W.Nonsingular x y, ∃ a b:F, ∃ q:Z.Nonsingular a b,
      P=.some x y p ∧ h.point P=.some a b q ∧ Maps ρ x a ∧ Maps ρ y b := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y p =>
    have hx : x∈V := Classical.byContradiction fun hn' => hn (h.point_far p hn')
    have ha := Maps.of_mem ρ hx
    have hb := Maps.of_mem ρ (h.integral p.1 hx)
    have q := h.equation p.1 ha hb
    exact ⟨x,y,p,_,_,q,rfl,h.point_some p ha hb q,ha,hb⟩

theorem secant (R P:W.Point) (hr:h.point R≠0)
    (h₁:h.point R≠h.point P) (h₂:h.point R≠ -h.point P) :
    h.point (R+P)=h.point R+h.point P := by
  obtain ⟨r,s,p,c,d,q,rfl,hrq,hrc,hsd⟩ := h.affine_fibre R hr
  rw [hrq] at h₁ h₂ ⊢
  cases P with
  | zero =>
    change h.point (_+0)=_+h.point 0
    rw [h.point_zero,add_zero,add_zero,hrq]
  | some x y p' =>
    by_cases hx:x∈V
    · have hxa := Maps.of_mem ρ hx
      have hyb := Maps.of_mem ρ (h.integral p'.1 hx)
      have q' := h.equation p'.1 hxa hyb
      have hp := h.point_some p' hxa hyb q'
      rw [hp] at h₁ h₂ ⊢
      have hca := mt (Point.X_eq_iff (h₁:=q) (h₂:=q')).mp (not_or.mpr ⟨h₁,h₂⟩)
      have hrx := hrc.ne hxa hca
      rw [Point.add_of_X_ne hrx,Point.add_of_X_ne hca]
      have hl : Maps ρ (W.slope r x s y)
          (Z.slope c (ρ ⟨x,hx⟩) d (ρ ⟨y,h.integral p'.1 hx⟩)) := by
        rw [slope_of_X_ne hrx,slope_of_X_ne hca]
        exact (hsd.sub hyb).div (hrc.sub hxa) (sub_ne_zero.mpr hca)
      have hX := ((((hl.pow 2).add (h.c1.mul hl)).sub h.c2).sub hrc).sub hxa
      have hY := (((hl.mul (hX.sub hrc)).add hsd).neg.sub (h.c1.mul hX)).sub h.c3
      exact h.point_some _ hX hY _
    have hrx : r≠x := fun he => hx (he ▸ hrc.mem)
    rw [h.point_far p' hx,add_zero,Point.add_of_X_ne hrx]
    obtain ⟨hX,hY⟩ := h.line p'.1 hx hrc hsd
    apply h.point_some
    · rw [slope_of_X_ne hrx]
      exact hX
    · rw [slope_of_X_ne hrx]
      exact hY

private def abscissa : Z.Point → F
  | .zero => 0
  | .some x _ _ => x

variable [CharZero k] [IsAlgClosed k]

theorem avoid (hs : Function.Surjective ρ) (hw : W.Δ≠0) (S:Finset Z.Point) :
    ∃ R:W.Point, h.point R∉S := by
  let : IsAlgClosed F := closed hs
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (S.image abscissa)
  obtain ⟨r,hr⟩ := hs a
  let x := V.subtype r
  let B := W.a₁*x+W.a₃
  let D := x^3+W.a₂*x^2+W.a₄*x+W.a₆
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B^2+4*D) (by decide : 0<(2:ℕ))
  let y := (t-B)/2
  have p : W.Nonsingular x y := by
    rw [← equation_iff_nonsingular_of_Δ_ne_zero hw,equation_iff]
    change y^2+W.a₁*x*y+W.a₃*y=D
    have hq : y^2+B*y=D := by unfold y;linear_combination ht/4
    unfold B at hq
    linear_combination hq
  have hx : Maps ρ x a := ⟨r,rfl,hr⟩
  have hy := Maps.of_mem ρ (h.integral p.1 hx.mem)
  refine ⟨.some x y p,fun hh => ha ?_⟩
  rw [h.point_some p hx hy (h.equation p.1 hx hy)] at hh
  exact Finset.mem_image.mpr ⟨_,hh,rfl⟩

theorem additive (hs:Function.Surjective ρ) (hw:W.Δ≠0) (P Q:W.Point) :
    h.point (P+Q)=h.point P+h.point Q := by
  obtain ⟨R,hr⟩ := h.avoid hs hw
    {0,h.point P,-h.point P,h.point (P+Q),-h.point (P+Q),
      h.point Q-h.point P,-h.point Q-h.point P}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have ht := h.secant R P h₀ h₁ h₂
  have hu := h.secant R (P+Q) h₀ h₃ h₄
  have hv : h.point (R+P)≠0 := by
    rw [ht]
    exact fun he => h₂ (eq_neg_of_add_eq_zero_left he)
  have he := h.secant (R+P) Q hv
    (by rw [ht];exact fun e => h₅ (eq_sub_of_add_eq e))
    (by rw [ht];exact fun e => h₆ (eq_sub_of_add_eq e))
  rw [ht,add_assoc,add_assoc] at he
  exact add_left_cancel (hu.symm.trans he)

def hom (hs:Function.Surjective ρ) (hw:W.Δ≠0) : W.Point →+ Z.Point where
  toFun := h.point
  map_zero' := h.point_zero
  map_add' := h.additive hs hw

theorem hom_some (hs:Function.Surjective ρ) (hw:W.Δ≠0) {x y:k} {a b:F}
    (p:W.Nonsingular x y) (hx:Maps ρ x a) (hy:Maps ρ y b) (q:Z.Nonsingular a b) :
    h.hom hs hw (.some x y p)=.some a b q := h.point_some p hx hy q

theorem hom_far (hs:Function.Surjective ρ) (hw:W.Δ≠0) {x y:k}
    (p:W.Nonsingular x y) (hx:x∉V) : h.hom hs hw (.some x y p)=0 := h.point_far p hx

end GoodModel
end
end FctCubeSeven.Good

/-!
Specialization of the cyclic elliptic quotient at the odd primes
of good reduction. The identity for the square of the cubic label
continues to give the point at infinity at all three flexes.
-/

namespace FctCubeSeven.Good
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Cyclic Cyclic.Family Cyclic.Special Octic Octic.Flex Matrix
open scoped Classical
noncomputable section

variable {k F : Type} [Field k] [Field F] {R : ValuationSubring k} {ρ : R →+* F}

theorem over_prime (k:Type) [Field k] [CharZero k] (p:ℕ) (hp:p.Prime) :
    ∃ R:ValuationSubring k, CharP (ResidueField R) p := by
  let A := (Int.castRingHom k).range
  have hn : Ideal.span {(p:A)}≠⊤ := by
    intro ht
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp ht)
    obtain ⟨n,hn⟩ := u.property
    have h := congrArg A.subtype hu
    rw [map_mul,map_natCast,map_one] at h
    change (p:k)*(u:k)=1 at h
    change (n:k)=(u:k) at hn
    rw [←hn] at h
    have hh : (p:ℤ)*n=1 := by exact_mod_cast h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_iff_exists_inv.mpr ⟨n,hh⟩)
  obtain ⟨R,_,hR⟩ := Ideal.image_subset_nonunits_valuationSubring _ hn
  refine ⟨R,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [←map_natCast (residue R),residue_eq_zero_iff,←R.coe_mem_nonunits_iff]
  change R.subtype (p:R)∈R.nonunits
  rw [map_natCast]
  exact hR ⟨_,Ideal.subset_span (Set.mem_singleton _),map_natCast _ _⟩

theorem root_seven (ρ:R →+* F) (h7:(7:F)≠0) {ζ:k} (hz:IsPrimitiveRoot ζ 7) :
    ∃ η:F, Maps ρ ζ η ∧ IsPrimitiveRoot η 7 := by
  have hζ : ζ∈R := by
    rw [← R.valuation_le_one_iff]
    by_contra! h
    have h' := one_lt_pow₀ h (by decide : (7:ℕ)≠0)
    rw [←map_pow,hz.pow_eq_one,map_one] at h'
    exact (lt_irrefl _ h').elim
  let t : R := ⟨ζ,hζ⟩
  have ht : t^7=1 := by
    apply R.subtype_injective
    rw [map_pow,map_one]
    exact hz.pow_eq_one
  have hu : ∑ i ∈ Finset.range 7, t^i=0 := by
    apply R.subtype_injective
    simp only [map_sum,map_pow,map_zero]
    exact hz.geom_sum_eq_zero (by decide)
  refine ⟨ρ t,⟨t,rfl,rfl⟩,isPrimitiveRoot_of_mem_nthRootsFinset (by decide) ?_ ?_⟩
  · rw [Polynomial.mem_nthRootsFinset (by decide),←map_pow,ht,map_one]
  intro he
  have h := congrArg ρ hu
  simp only [map_sum,map_pow,he,one_pow,map_zero,Finset.sum_const,Finset.card_range] at h
  exact h7 (by simpa using h)

theorem smooth (h2:(2:F)≠0) (h7:(7:F)≠0) : (E F).Δ ≠ 0 := by
  have h : (E F).Δ= -(2^12*7^3:F) := by
    dsimp only [E,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 3 h7))

def minimal (F:Type) [Field F] : Affine F := ⟨1,-1,0,-2,-1⟩

theorem minimal_smooth (h7:(7:F)≠0) : (minimal F).Δ ≠ 0 := by
  have h : (minimal F).Δ= -(7^3:F) := by
    dsimp only [minimal,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [h]
  exact neg_ne_zero.mpr (pow_ne_zero 3 h7)

theorem good (ρ:R →+* F) (h2:(2:F)≠0) (h7:(7:F)≠0) : GoodModel ρ (E k) (E F) :=
  ⟨Maps.zero ρ,Maps.zero ρ,Maps.zero ρ,(Maps.num ρ 35).neg,(Maps.num ρ 98).neg,smooth h2 h7⟩

theorem minimal_good (ρ:R →+* F) (h7:(7:F)≠0) : GoodModel ρ (minimal k) (minimal F) :=
  ⟨Maps.one ρ,(Maps.one ρ).neg,Maps.zero ρ,(Maps.num ρ 2).neg,(Maps.one ρ).neg,minimal_smooth h7⟩

theorem nonsingular (x y z:F) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (hf:klein x y z=0) (hn:x*y*z≠0) : (E F).Nonsingular (X x y z) (Y x y z) := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (smooth h2 h7)).mp
  rw [equation_iff]
  dsimp only [E]
  linear_combination Cyclic.equation hf hn

def finite (x y z:F) (h2:(2:F)≠0) (h7:(7:F)≠0) : (E F).Point :=
  if h:klein x y z=0 ∧ x*y*z≠0 then .some _ _ (nonsingular x y z h2 h7 h.1 h.2) else 0

def cross (η:F) (v:Fin 3 → F) (h2:(2:F)≠0) (h7:(7:F)≠0) : (E F).Point :=
  finite (η*v 0) (η^4*v 1) (η^2*v 2) h2 h7

def model (η:F) (v:Fin 3 → F) (h2:(2:F)≠0) (h7:(7:F)≠0) (b:Bool) :=
  if b then cross η (rawM (η+η^6) *ᵥ v) h2 h7 else cross η v h2 h7

private theorem mul_zero_cubic {x y z:F} (hf:klein x y z=0) (h:x*y*z=0)
    (hn:x≠0 ∨ y≠0 ∨ z≠0) : Flex.cubic x y z≠0 := by
  unfold klein at hf
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · subst x
      simp at hf
      rcases hf with rfl|rfl <;> simp [Flex.cubic] at hn ⊢ <;> assumption
    subst y
    simp at hf
    rcases hf with rfl|rfl <;> simp [Flex.cubic] at hn ⊢ <;> assumption
  subst z
  simp at hf
  rcases hf with rfl|rfl <;> simp [Flex.cubic] at hn ⊢ <;> assumption

def Near (ρ:R →+* F) (v:Fin 3 → k) (w:Fin 3 → F) : Prop := ∀ i,Maps ρ (v i) (w i)

theorem Near.clean {v:Fin 3 → k} {w:Fin 3 → F} (hm:Near ρ v w) (hv:Clean v) :
    Clean w := by
  have h := ((((hm 0).pow 3).mul (hm 1)).add (((hm 1).pow 3).mul (hm 2))).add
    (((hm 2).pow 3).mul (hm 0))
  unfold Clean klein at hv
  rw [hv] at h
  exact h.agree (Maps.zero ρ)

theorem Near.cubic {v:Fin 3 → k} {w:Fin 3 → F} (hm:Near ρ v w) :
    Maps ρ (Flex.cubic (v 0) (v 1) (v 2)) (Flex.cubic (w 0) (w 1) (w 2)) := by
  have x := hm 0
  have y := hm 1
  have z := hm 2
  unfold Flex.cubic
  repeat' first | assumption | apply Maps.add | apply Maps.sub | apply Maps.mul |
    apply Maps.pow | apply Maps.neg | apply Maps.num

theorem Near.diagonal {v:Fin 3 → k} {w:Fin 3 → F} {ζ:k} {η:F}
    (hm:Near ρ v w) (hz:Maps ρ ζ η) :
    Near ρ (diagonalM ζ *ᵥ v) (diagonalM η *ᵥ w) := by
  rw [diagonal_vec,diagonal_vec]
  intro i
  fin_cases i
  · exact hz.mul (hm 0)
  · exact (hz.pow 4).mul (hm 1)
  · exact (hz.pow 2).mul (hm 2)

theorem Near.raw {v:Fin 3 → k} {w:Fin 3 → F} {ζ:k} {η:F}
    (hm:Near ρ v w) (hz:Maps ρ ζ η) :
    Near ρ (rawM ζ *ᵥ v) (rawM η *ᵥ w) := by
  have h (i j l:Fin 3) : Maps ρ (row ζ (v i) (v j) (v l)) (row η (w i) (w j) (w l)) :=
    ((hm i).add (hz.mul (hm j))).add (((Maps.one ρ).sub (hz.pow 2)).mul (hm l))
  rw [raw_vec,raw_vec]
  intro i
  fin_cases i
  · exact h 0 1 2
  · exact h 2 0 1
  · exact h 1 2 0

variable [IsLocalHom ρ] [CharZero k] [IsAlgClosed k]

def red (ρ:R →+* F) [IsLocalHom ρ] (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0) :
    (E k).Point →+ (E F).Point :=
  (good ρ h2 h7).hom hs (smooth (by norm_num) (by norm_num))

def red2 (ρ:R →+* F) [IsLocalHom ρ] (hs:Function.Surjective ρ) (h7:(7:F)≠0) :
    (minimal k).Point →+ (minimal F).Point :=
  (minimal_good ρ h7).hom hs (minimal_smooth (by norm_num))

theorem reduce (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0)
    {v:Fin 3 → k} {w:Fin 3 → F} (hm:Near ρ v w) (hv:Clean v) (hw:w≠0) :
    red ρ hs h2 h7 (value v)=finite (w 0) (w 1) (w 2) h2 h7 := by
  have hf := hm.clean hv
  have x := hm 0
  have y := hm 1
  have z := hm 2
  have hH := (x.mul y).mul z
  rw [value_eq hv]
  by_cases hn:w 0*w 1*w 2≠0
  · rw [image_finite hv (hH.ne (Maps.zero ρ) hn),finite,dite_eq_left ⟨hf,hn⟩]
    apply (good ρ h2 h7).hom_some
    · unfold X U
      apply (Maps.num ρ 7).sub
      apply Maps.div _ hH hn
      repeat' first | assumption | apply Maps.mul | apply Maps.add | apply Maps.pow | apply Maps.num
    · unfold Y W U Cyclic.V
      apply Maps.div _ hH hn
      repeat' first | assumption | apply Maps.mul | apply Maps.add | apply Maps.pow | apply Maps.neg |
        apply Maps.num
  rw [finite,dite_eq_right (fun h => hn h.2)]
  by_cases hz:v 0*v 1*v 2=0
  · rw [image_infty hv hz,map_zero]
  rw [image_finite hv hz]
  apply (good ρ h2 h7).hom_far
  intro hi
  have he : (X (v 0) (v 1) (v 2)-7)^2*(v 0*v 1*v 2)=16*Flex.cubic (v 0) (v 1) (v 2) := by
    have ht : U (v 0) (v 1) (v 2)^2=v 0*v 1*v 2*Flex.cubic (v 0) (v 1) (v 2) := by
      unfold U Flex.cubic
      unfold Clean klein at hv
      linear_combination (v 0*v 1+v 1*v 2+v 2*v 0)*hv
    have core (u h c:k) (hn:h≠0) (hu:u^2=h*c) :
        (7-4*u/h-7)^2*h=16*c := by
      field_simp
      linear_combination 16*hu
    exact core _ _ _ hz ht
  have hz' := (((Maps.of_mem ρ hi).sub (Maps.num ρ 7)).pow 2).mul hH
  rw [he,not_ne_iff.mp hn,mul_zero] at hz'
  have he' := ((Maps.num ρ 16).mul hm.cubic).agree hz'
  have hn' : w 0≠0 ∨ w 1≠0 ∨ w 2≠0 := by
    by_contra! h
    apply hw
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have h16 : (16:F)≠0 := by rw [show (16:F)=2^4 by ring];exact pow_ne_zero 4 h2
  exact mul_ne_zero h16 (mul_zero_cubic hf (not_ne_iff.mp hn) hn') he'

end
end FctCubeSeven.Good

/-!
The two cyclic charts, together with their conjugates. The two
Boolean flags select the sign of the seventh root and the second
coordinate triangle. A projective rescaling and a common word
in the Klein group can be made before taking residues.
-/

namespace FctCubeSeven.Good
open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace
open scoped Classical
noncomputable section

def sign {k : Type} [Field k] (ζ:k) (e:Bool) : k := if e then ζ^6 else ζ

def selected (e s:Bool) : Word :=
  (if e then Step.e else Step.d) :: (if s then [Step.s] else [])

variable {k F : Type} [Field k] [Field F] {R : ValuationSubring k} {ρ : R →+* F}
    {v:Fin 3 → k} {w:Fin 3 → F} {ζ:k} {η:F}

theorem sign_pow (e:Bool) (hz:ζ^7=1) : (sign ζ e)^7=1 := by
  cases e
  · exact hz
  change (ζ^6)^7=1
  rw [←pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]

theorem sign_parameter (e:Bool) (hz:ζ^7=1) : sign ζ e+(sign ζ e)^6=ζ+ζ^6 := by
  cases e
  · rfl
  change ζ^6+(ζ^6)^6=ζ+ζ^6
  rw [←pow_mul,show 6*6=7*5+1 by decide,pow_succ ζ (7*5),pow_mul,hz,one_pow,one_mul,add_comm]

private theorem raw_ne (h7:(7:F)≠0) (hη:IsPrimitiveRoot η 7) (hw:w≠0) :
    rawM (η+η^6) *ᵥ w≠0 := by
  let t := η+η^6
  have ht : t^3+t^2-2*t-1=0 := row_parameter η hη.pow_eq_one (hη.ne_one (by decide))
  have hn : d t≠0 := by
    intro he
    apply h7
    unfold d at he
    linear_combination (6+t-2*t^2)*he-(2*t-5)*ht
  have hi : IsUnit (rawM t).det := by
    rw [raw_det _ ht]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 3 hn))
  intro h
  apply hw
  change rawM t *ᵥ w=0 at h
  rw [← one_mulVec (v:=w),← nonsing_inv_mul _ hi,←mulVec_mulVec,h,mulVec_zero]

private theorem diag_ne (hη:η^7=1) (hw:w≠0) :
    diagonalM η *ᵥ w≠0 := by
  have hn : η≠0 := fun h => zero_ne_one (by simpa only [h,zero_pow (by decide : (7:ℕ)≠0)]
    using hη)
  intro he
  apply hw
  rw [diagonal_vec] at he
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp (show η*w 0=0 from congrFun he 0)).resolve_left hn
  · exact (mul_eq_zero.mp (show η^4*w 1=0 from congrFun he 1)).resolve_left (pow_ne_zero _ hn)
  · exact (mul_eq_zero.mp (show η^2*w 2=0 from congrFun he 2)).resolve_left (pow_ne_zero _ hn)

private theorem diag_clean (hz:ζ^7=1) (hv:Clean v) : Clean (diagonalM ζ *ᵥ v) := by
  rw [diagonal_vec]
  exact (Flex.diagonal ζ hz _ _ _).1.trans hv

private theorem raw_clean (hz:IsPrimitiveRoot ζ 7) (hv:Clean v) :
    Clean (rawM (ζ+ζ^6) *ᵥ v) := by
  rw [raw_vec]
  have ht := row_parameter ζ hz.pow_eq_one (hz.ne_one (by decide))
  exact (klein_row _ ht _ _ _).trans (by rw [show klein (v 0) (v 1) (v 2)=0 from hv,mul_zero])

variable [IsLocalHom ρ] [CharZero k] [IsAlgClosed k]

private theorem marked (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (hz:ζ^7=1) (hn:η^7=1) (ht:Maps ρ ζ η) (hm:Near ρ v w)
    (hv:Clean v) (hw:w≠0) :
    red ρ hs h2 h7 (value (diagonalM ζ *ᵥ v))=cross η w h2 h7 := by
  rw [reduce hs h2 h7 (hm.diagonal ht) (diag_clean hz hv) (diag_ne hn hw),diagonal_vec]
  rfl

theorem reduce_selected (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (hz:IsPrimitiveRoot ζ 7) (hn:IsPrimitiveRoot η 7) (ht:Maps ρ ζ η)
    (hm:Near ρ v w) (hv:Clean v) (hw:w≠0) (e s:Bool) :
    red ρ hs h2 h7 (value (mat ζ (selected e s) *ᵥ v))=
      model (sign η e) w h2 h7 s := by
  have ha : Maps ρ (sign ζ e) (sign η e) := by
    cases e
    · exact ht
    · exact ht.pow 6
  have hd : gen ζ (if e then Step.e else Step.d)=diagonalM (sign ζ e) := by
    cases e
    · change diagonalM (ζ^1)=diagonalM ζ
      rw [pow_one]
    · rfl
  have h₁ := sign_pow e hz.pow_eq_one
  have h₂ := sign_pow e hn.pow_eq_one
  cases s
  · simp only [selected,Bool.false_eq_true,ite_false,mat,hd,Matrix.mul_one,model]
    exact marked hs h2 h7 h₁ h₂ ha hm hv hw
  have h₃ := d_ne _ (row_parameter ζ hz.pow_eq_one (hz.ne_one (by decide)))
  simp only [selected,ite_true,mat,hd,Matrix.mul_one,model,sign_parameter e hn.pow_eq_one]
  change red ρ hs h2 h7 (value ((diagonalM (sign ζ e) * reflectionM (ζ+ζ^6)) *ᵥ v))=_
  rw [←mulVec_mulVec,reflectionM,smul_mulVec,mulVec_smul,value_invariant _ (inv_ne_zero h₃)]
  exact marked hs h2 h7 h₁ h₂ ha (hm.raw (ht.add (ht.pow 6))) (raw_clean hz hv) (raw_ne h7 hn hw)

def entry (e s:Bool) (a:Word) := selected e s ++ a

theorem reduce_project (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (hz:IsPrimitiveRoot ζ 7) (hn:IsPrimitiveRoot η 7) (ht:Maps ρ ζ η)
    {z:Fin 3 → k} {j:k} (hv:Above z j) (a:Word) (hv':Clean v)
    (hw:w≠0) (b:k) (hb:b≠0) (hm:Near ρ (b • (mat ζ a *ᵥ v)) w) (e s:Bool) :
    red ρ hs h2 h7 (projection ζ v (act (entry e s a) none) (act (entry e s a) (some 0)))=
      model (sign η e) w h2 h7 s := by
  have h : Clean (mat ζ a *ᵥ v) := ((compatible hz a).quartic v).trans hv'
  have he := reduce_selected hs h2 h7 hz hn ht hm (scale h b) hw e s
  rw [mulVec_smul,value_invariant b hb] at he
  rw [recorded hz hv hv',entry,mat_append,←mulVec_mulVec]
  exact he

end
end FctCubeSeven.Good

/-!
The chart and seventh root used for computing residues need not
be the ones used in the global descent. Transport along the common
Klein orbit gives one pair of labels valid on the entire curve.
-/

namespace FctCubeSeven.Good
open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace
open scoped Classical

variable {k F : Type} [Field k] [Field F] {R : ValuationSubring k} {ρ : R →+* F}
    {ζ:k} {η:F} [IsLocalHom ρ] [CharZero k] [IsAlgClosed k]

theorem reduce_models (hs:Function.Surjective ρ) (h2:(2:F)≠0) (h7:(7:F)≠0)
    (hz:IsPrimitiveRoot ζ 7) (hn:IsPrimitiveRoot η 7) {i:Fin 10} {N M:Pull.M k}
    (hN : Pull.Compatible i N 1) (hM : Pull.Compatible i M 1) (hd : M.det≠0)
    (p:Pull.V ℚ) {j:k} (hv:Above (N *ᵥ Pull.incl p) j) (hw:Above (M *ᵥ Pull.incl p) j) :
    ∃ J : Bool → Bool → Idx × Idx, ∀ e s:Bool, ∀ q:Pull.V ℚ, Pull.fi i q=0 →
      ∀ b:k, b≠0 → ∀ w:Fin 3 → F, w≠0 → Near ρ (b • (M *ᵥ Pull.incl q)) w →
      red ρ hs h2 h7 (projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2)=
        model (sign η e) w h2 h7 s := by
  obtain ⟨ξ,hξ,hx⟩ := root_seven ρ h7 hz
  obtain ⟨n,h7n,hcop,he⟩ := hx.isPrimitiveRoot_iff.mp hn
  let r : ZMod 7 := n
  have hrn : r.val=n := ZMod.val_natCast_of_lt h7n
  have hr : r≠0 := by
    intro h
    have h0 : n=0 := hrn.symm.trans (by rw [h,ZMod.val_zero])
    apply hn.ne_one (by decide)
    rw [←he,h0,pow_zero]
  have hz' : IsPrimitiveRoot (ζ^r.val) 7 := by rw [hrn]; exact hz.pow_of_coprime n hcop
  have hη : Maps ρ (ζ^r.val) η := by rw [hrn,←he]; exact hξ.pow n
  obtain ⟨a,d,hd',hM'⟩ := Passport.transport_word hz' hN hM hd p hv hw
  refine ⟨fun e s => (act (changeWord r (entry e s a)) none,
    act (changeWord r (entry e s a)) (some 0)),?_⟩
  intro e s q hq b hb w hw' hm
  have hv' : Clean (N *ᵥ Pull.incl q) := by
    have hf := hN q
    rw [hq,Rat.cast_zero,one_mul] at hf
    exact hf.symm
  have hm' : Near ρ ((b*d) • (mat (ζ^r.val) a *ᵥ (N *ᵥ Pull.incl q))) w := by
    rw [hM',smul_mulVec,←mulVec_mulVec,smul_smul] at hm
    exact hm
  have ha := reduce_project hs h2 h7 hz' hn hη hv a hv' hw' (b*d) (mul_ne_zero hb hd') hm' e s
  rw [recorded hz' hv hv'] at ha
  change red ρ hs h2 h7 (projection ζ _ (act (changeWord r (entry e s a)) none)
    (act (changeWord r (entry e s a)) (some 0)))=_
  rw [recorded hz hv hv',change_mat ζ hz r hr]
  exact ha

end FctCubeSeven.Good

/-!
Choose the prescribed cube and seventh roots in the standard
Klein model. This is the scalar form of the cyclic normalization
for the explicit Poonen, Schaefer and Stoll twists.
-/

namespace FctCubeSeven.KleinTensor.Entry
open Matrix Octic Octic.Pull Octic.Flex C5.Octic

variable {k : Type} [Field k] {e : Entry} {t : k}

private theorem newdiag_vec (u v w : k) (N : M k) (X : V k) :
    (Matrix.diagonal ![u,v,w]*N) *ᵥ X = ![u*(N *ᵥ X) 0,v*(N *ᵥ X) 1,w*(N *ᵥ X) 2] := by
  rw [← mulVec_mulVec]
  funext i
  fin_cases i <;> simp [mulVec,Matrix.diagonal,dotProduct,Fin.sum_univ_three]

private theorem newdiag_prod (u v w : k) (N : M k) (X : V k) :
    coords ((Matrix.diagonal ![u,v,w]*N) *ᵥ X) = (u*v*w)*coords (N *ᵥ X) := by
  rw [newdiag_vec]
  simp [coords]
  ring

private theorem newdiag_det (u v w : k) (N : M k) :
    (Matrix.diagonal ![u,v,w]*N).det = (u*v*w)*N.det := by
  rw [det_mul,det_diagonal,Fin.prod_univ_three]
  rfl

variable [CharZero k]


theorem Checked.rep_scaled [IsAlgClosed k] (h : e.Checked) (ht : t^8=Row.value t e.T)
    {r l b₀:k} (hr : r^3=Tri.value t r e.A)
    (hl : l^7=(Tri.value t r e.b)^3/((Tri.value t r e.a)^2*Tri.value t r e.c))
    (hb₀ : b₀=Tri.value t r e.b/(Tri.value t r e.a*l^2)) :
    ∃ d:k, d≠0 ∧ Represents e t (d • (Matrix.diagonal ![(1:k),l,b₀] * e.model t r)) := by
  let a := Tri.value t r e.a
  let b := Tri.value t r e.b
  let c := Tri.value t r e.c
  let B := e.model t r
  let d : k := e.W
  have hd : d≠0 := Int.cast_ne_zero.mpr h.nz.1
  have hlabel : (e.h:k)*(a*b*c*B.det^2*coords (B *ᵥ KleinTensor.embed e.p)^2)=d^15*Row.value t e.L :=
    h.label ht hr
  have hk := mul_ne_zero (pow_ne_zero 15 hd) (h.label_ne ht)
  rw [← hlabel] at hk
  have h0 : a≠0 ∧ b≠0 ∧ c≠0 ∧ B.det≠0 := by
    refine ⟨fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_,fun hx => hk ?_⟩ <;> simp [hx]
  obtain ⟨ha,hb,hc,hdB⟩ := h0
  have hd5 := pow_ne_zero 5 hd

  change l^7=b^3/(a^2*c) at hl
  change b₀=b/(a*l^2) at hb₀
  have hl0 : l≠0 := by
    intro he
    rw [he,zero_pow (by decide : (7:ℕ)≠0)] at hl
    exact div_ne_zero (pow_ne_zero 3 hb) (mul_ne_zero (pow_ne_zero 2 ha) hc) hl.symm
  obtain ⟨u,hU⟩ := IsAlgClosed.exists_pow_nat_eq (a/(d^5*l)) (by decide : 0<(4:ℕ))
  have hu0 : u≠0 := by
    intro he
    rw [he,zero_pow (by decide : (4:ℕ)≠0)] at hU
    exact div_ne_zero ha (mul_ne_zero hd5 hl0) hU.symm
  let v := u*l
  let w := u*b₀
  have hu : u^3*v=a/d^5 := by
    change u^3*(u*l)=_
    rw [←mul_assoc,←pow_succ,hU]
    field_simp
  have hv : v^3*w=b/d^5 := by
    calc
      v^3*w = u^4*l^3*b₀ := by unfold v w; ring
      _ = _ := by rw [hU,hb₀]; field_simp
  have hw : w^3*u=c/d^5 := by
    calc
      w^3*u = u^4*b₀^3 := by unfold w; ring
      _ = _ := by
        rw [hU,hb₀]
        have he := (eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) hc)).mp hl
        field_simp
        linear_combination -he
  have heq : u • (Matrix.diagonal ![(1:k),l,b₀] * e.model t r)=
      Matrix.diagonal ![u,v,w]*B := by
    rw [← Matrix.smul_mul]
    apply congrArg (fun D : M k => D*B)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,v,w]
  refine ⟨u,hu0,?_⟩
  rw [heq]
  have ha' := (eq_div_iff hd5).mp hu
  have hb' := (eq_div_iff hd5).mp hv
  have hc' := (eq_div_iff hd5).mp hw
  have hq : (u*v*w)^4*d^15=a*b*c := by rw [←ha',←hb',←hc'];ring
  have hn : u*v*w≠0 := by
    intro hx
    rw [hx,zero_pow (by decide : (4:ℕ)≠0),zero_mul] at hq
    exact mul_ne_zero (mul_ne_zero ha hb) hc hq.symm
  refine ⟨?_,?_,?_,?_⟩
  · rw [newdiag_det]
    exact mul_ne_zero hn hdB
  · intro X
    have hF : a*(B *ᵥ X) 0^3*(B *ᵥ X) 1+b*(B *ᵥ X) 1^3*(B *ᵥ X) 2+
        c*(B *ᵥ X) 2^3*(B *ᵥ X) 0=d^5*e.form X := h.model ht hr X
    rw [newdiag_vec]
    apply mul_left_cancel₀ hd5
    rw [←hF,←ha',←hb',←hc']
    change d^5 * klein (u*(B *ᵥ X) 0) (v*(B *ᵥ X) 1) (w*(B *ᵥ X) 2) = _
    unfold klein
    ring
  · rw [newdiag_det,newdiag_prod]
    apply mul_left_cancel₀ (pow_ne_zero 15 hd)
    rw [←hlabel,←hq]
    ring
  · refine ⟨u*v*w*d^3,mul_ne_zero hn (pow_ne_zero 3 hd),?_⟩
    intro X hx
    rw [newdiag_prod]
    have hX : d^3*(e.cub t X)^2=e.scale X*coords (B *ᵥ X) := h.touch ht hr X hx
    linear_combination -(u*v*w)*hX


end FctCubeSeven.KleinTensor.Entry

/-!
Lifting the explicit cyclic factors for reduction modulo the square
of a good prime. We use the derivative criteria in the residue field
only to get units in the valuation ring. Each selected root is
specified modulo the square, rather than just by the special fibre.
-/

namespace FctCubeSeven.Good.Seeds
open KleinTensor C5.Octic Polynomial Matrix
noncomputable section

def slope {A:Type} [CommRing A] (x:A) (u:Row) : A :=
  8*x^7-((u.b:A)+2*u.c*x+3*u.d*x^2+4*u.e*x^3+5*u.f*x^4+6*u.g*x^5+7*u.h*x^6)

def cubicSlope {A:Type} [CommRing A] (t x:A) (f:Tri) : A :=
  3*x^2-(Row.value t f.b+2*Row.value t f.c*x)

def cubic {A:Type} [CommRing A] (t:A) (f:Tri) : A[X] :=
  X^3-(C (Row.value t f.a)+C (Row.value t f.b)*X+C (Row.value t f.c)*X^2)

theorem cubic_monic {A:Type} [CommRing A] (t:A) (f:Tri) : (cubic t f).Monic := by
  unfold cubic
  monicity!

theorem octic_deriv {A:Type} [CommRing A] (x:A) (u:Row) :
    (Smooth.form A u).derivative.eval x=slope x u := by
  simp only [Smooth.form,Row.value,map_sub,map_add,derivative_mul,derivative_intCast,
    derivative_X_pow,eval_sub,eval_add,eval_mul,eval_intCast,eval_C,eval_X,eval_zero,
    eval_pow,slope]
  norm_num
  ring

theorem cubic_deriv {A:Type} [CommRing A] (t x:A) (f:Tri) :
    (cubic t f).derivative.eval x=cubicSlope t x f := by
  simp only [cubic,map_sub,map_add,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_zero,eval_one,eval_pow,cubicSlope]
  norm_num
  ring

theorem tri_map {A B:Type} [CommRing A] [CommRing B] (g:A →+* B) (t r:A) (f:Tri) :
    g (Tri.value t r f)=Tri.value (g t) (g r) f := by
  simp only [Tri.value,map_add,map_mul,map_pow,Row.value_map]

theorem model_map {A B:Type} [CommRing A] [CommRing B] (g:A →+* B) (e:Entry)
    (t r:A) (i j:Fin 3) : g (e.model t r i j)=e.model (g t) (g r) i j := by
  fin_cases i <;> fin_cases j <;> simp [Entry.model,rows,line,tri_map]

def normFactor {A:Type} [CommRing A] (e:Entry) (t r:A) :=
  Tri.value t r e.a ^ 2 * Tri.value t r e.c

def adjFactor {A:Type} [CommRing A] (e:Entry) (t r l:A) :=
  Tri.value t r e.a * l ^ 2

def rowMul {A:Type} [CommRing A] (l b:A) (i:Fin 3) := ![1,l,b] i

theorem row_map {A B:Type} [CommRing A] [CommRing B] (g:A →+* B) (l b:A)
    (i:Fin 3) : g (rowMul l b i)=rowMul (g l) (g b) i := by
  fin_cases i <;> simp [rowMul]

def vol (A:Octic.Pull.M ℤ) : ℤ :=
  A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1-A 0 1*A 1 0*A 2 2+
    A 0 1*A 1 2*A 2 0+A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0

theorem vol_eq (A:Octic.Pull.M ℤ) : vol A=A.det := by
  rw [vol,Matrix.det_fin_three]

def Matches (e:Entry) (p:ℕ) (t r l b:ℤ) (D:Octic.Pull.M ℤ) : Prop :=
  (↑p:ℤ)^2 ∣ t^8-Row.value t e.T ∧ ¬(↑p:ℤ) ∣ slope t e.T ∧
  (↑p:ℤ)^2 ∣ r^3-Tri.value t r e.A ∧ ¬(↑p:ℤ) ∣ cubicSlope t r e.A ∧
  (↑p:ℤ)^2 ∣ l^7*normFactor e t r-(Tri.value t r e.b)^3 ∧
  ¬(↑p:ℤ) ∣ 7*l^6 ∧ ¬(↑p:ℤ) ∣ normFactor e t r ∧
  (↑p:ℤ)^2 ∣ b*adjFactor e t r l-Tri.value t r e.b ∧
  ¬(↑p:ℤ) ∣ adjFactor e t r l ∧ ¬(↑p:ℤ) ∣ e.W ∧ ¬(↑p:ℤ) ∣ vol D ∧
  ∀ i j:Fin 3, (↑p:ℤ)^2 ∣ rowMul l b i*e.model t r i j-e.W*D i j

instance (e:Entry) (p:ℕ) (t r l b:ℤ) (D:Octic.Pull.M ℤ) :
    Decidable (Matches e p t r l b D) := by unfold Matches; infer_instance

variable {k F S:Type} [Field k] [Field F] [CommRing S] {V:ValuationSubring k}
    (ρ:V→+*F) [IsLocalHom ρ] {p:ℕ} [CharP F p] (π:V→+*S)
    (hk : ∀ x:V, π x=0 ↔ (p:V)^2∣x)

include hk in
theorem modular {a:ℤ} (h:(p:ℤ)^2 ∣ a) : (a:S)=0 := by
  rw [← map_intCast π, hk]
  obtain ⟨b,rfl⟩ := h
  exact ⟨(b:V),by push_cast; rfl⟩

omit [IsLocalHom ρ] in
include hk in
theorem down {x:V} {a:ℤ} (h : π x=(a:S)) : ρ x=(a:F) := by
  rw [←map_intCast ρ,←sub_eq_zero,←map_sub]
  obtain ⟨b,hb⟩ := (hk (x-a)).mp (by rw [map_sub,map_intCast,h,sub_self])
  rw [hb,map_mul,map_pow,map_natCast,CharP.cast_eq_zero F p,zero_pow (by decide : (2:ℕ)≠0),zero_mul]

omit [CharP F p] in
include hk in
theorem lift [IsAlgClosed k] (f:V[X]) (hf:f.Monic) (a:ℤ)
    (hd:ρ (f.derivative.eval (a:V))≠0) (he:π (f.eval (a:V))=0) :
    ∃ x:V, f.eval x=0 ∧ π x=(a:S) := by
  have hu := isUnit_of_map_unit ρ _ (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨q,hq⟩ := (hk _).mp he
  have hm : (p:V)^2*f.derivative.eval (a:V) ∣ f.eval (a:V) := by
    obtain ⟨s,hs⟩ := (hu.dvd : _ ∣ q)
    exact ⟨s,by rw [hq,hs,mul_assoc]⟩
  obtain ⟨x,hx,hx'⟩ := Cyclic.Local.root_mod V f hf a ((p:V)^2) hu.ne_zero hm
  have ha := (hk _).mpr hx'
  rw [map_sub,map_intCast,sub_eq_zero] at ha
  exact ⟨x,hx,ha.symm⟩

variable [IsAlgClosed k] {e:Entry} {t r l b:ℤ} {D:Octic.Pull.M ℤ}

include ρ hk in
theorem lift_t (h: Matches e p t r l b D) :
    ∃ x:V, x^8=Row.value x e.T ∧ π x=(t:S) := by
  have hu : ((slope t e.T:ℤ):F)≠0 := mt (CharP.intCast_eq_zero_iff F p _).mp h.2.1
  have hc := modular π hk h.1
  have hd : ρ ((Smooth.form V e.T).derivative.eval (t:V))≠0 := by
    rw [octic_deriv]
    unfold slope at hu ⊢
    push_cast at hu
    simpa only [map_sub,map_add,map_mul,map_pow,map_intCast,map_ofNat] using hu
  have he : π ((Smooth.form V e.T).eval (t:V))=0 := by
    simp only [Smooth.form,Row.value,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_intCast,
      map_sub,map_add,map_mul,map_pow,map_intCast]
    unfold Row.value at hc
    push_cast at hc
    exact hc
  obtain ⟨x,hx,hx'⟩ := lift ρ π hk _ (Smooth.form_monic V e.T) t hd he
  exact ⟨x,by simpa only [Smooth.form,Row.value,eval_sub,eval_mul,eval_add,eval_pow,eval_X,
    eval_intCast,sub_eq_zero] using hx,hx'⟩

include ρ hk in
theorem lift_r (h: Matches e p t r l b D) {x:V} (hx:π x=(t:S)) :
    ∃ y:V, y^3=Tri.value x y e.A ∧ π y=(r:S) := by
  have hu : ((cubicSlope t r e.A:ℤ):F)≠0 := mt (CharP.intCast_eq_zero_iff F p _).mp h.2.2.2.1
  have hc := modular π hk h.2.2.1
  have hd : ρ ((cubic x e.A).derivative.eval (r:V))≠0 := by
    rw [cubic_deriv]
    unfold cubicSlope at hu ⊢
    simp only [map_sub,map_add,map_mul,map_pow,map_intCast,map_ofNat,Row.value_map,
      down ρ π hk hx]
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      show ∀ q:Row,((Row.value t q:ℤ):F)=Row.value (t:F) q from
        fun q => Row.value_map (Int.castRingHom F) t q] using hu
  have he : π ((cubic x e.A).eval (r:V))=0 := by
    simp only [cubic,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    simp only [map_sub,map_add,map_mul,map_pow,map_intCast,Row.value_map,hx]
    unfold Tri.value Row.value at hc
    push_cast at hc
    exact hc
  obtain ⟨y,hy,hy'⟩ := lift ρ π hk _ (cubic_monic x e.A) r hd he
  exact ⟨y,by simpa only [cubic,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow,
    sub_eq_zero,Tri.value] using hy,hy'⟩

end
end FctCubeSeven.Good.Seeds

/-!
Finish the integral lift of the cyclic model: divide only by
parameters whose residues are certified to be nonzero.
-/

namespace FctCubeSeven.Good.Seeds
open KleinTensor C5.Octic Polynomial Matrix
noncomputable section

variable {k F S:Type} [Field k] [Field F] [CommRing S] {V:ValuationSubring k}
    (ρ:V→+*F) [IsLocalHom ρ] {p:ℕ} [CharP F p] (π:V→+*S)
    (hk : ∀ x:V, π x=0 ↔ (p:V)^2∣x)
    {e:Entry} {t r l b:ℤ} {D:Octic.Pull.M ℤ}

theorem modTri (f:Tri) {x y:V} (hx:π x=(t:S)) (hy:π y=(r:S)) :
    π (Tri.value x y f)=((Tri.value t r f:ℤ):S) := by
  rw [tri_map,hx,hy]
  exact (tri_map (Int.castRingHom S) t r f).symm

theorem modNorm (u:Entry) {x y:V} (hx:π x=(t:S)) (hy:π y=(r:S)) :
    π (normFactor u x y)=((normFactor u t r:ℤ):S) := by
  simp only [normFactor,map_mul,map_pow,modTri π _ hx hy,Int.cast_mul,Int.cast_pow]

theorem modAdj (u:Entry) {x y z:V} (hx:π x=(t:S)) (hy:π y=(r:S)) (hz:π z=(l:S)) :
    π (adjFactor u x y z)=((adjFactor u t r l:ℤ):S) := by
  simp only [adjFactor,map_mul,map_pow,modTri π _ hx hy,hz,Int.cast_mul,Int.cast_pow]

include ρ hk in
theorem unit {x:V} {a:ℤ} (hx:π x=(a:S)) (hu:¬(p:ℤ)∣a) : IsUnit x := by
  apply isUnit_of_map_unit ρ
  rw [down ρ π hk hx,isUnit_iff_ne_zero]
  exact mt (CharP.intCast_eq_zero_iff F p a).mp hu

include ρ hk in
theorem lift_l [IsAlgClosed k] (h: Matches e p t r l b D) {x y:V}
    (hx:π x=(t:S)) (hy:π y=(r:S)) :
    ∃ z:V, z^7*normFactor e x y=Tri.value x y e.b ^ 3 ∧ π z=(l:S) ∧
      IsUnit (normFactor e x y) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,_⟩ := h
  have hN := modNorm π e hx hy
  have hn := unit ρ π hk hN h₃
  obtain ⟨u,hu⟩ := (hn.dvd : _ ∣ Tri.value x y e.b ^ 3)
  let f : V[X] := X^7-C u
  have hf : f.Monic := by unfold f; monicity!
  have hd : ρ (f.derivative.eval (l:V))≠0 := by
    have hb : (((7*l^6:ℤ):F))≠0 := mt (CharP.intCast_eq_zero_iff F p _).mp h₂
    push_cast at hb
    simp only [f,map_sub,derivative_C,derivative_X_pow,eval_sub,eval_zero,
      eval_mul,eval_pow,eval_X,map_mul,map_pow,map_zero,map_natCast,map_intCast]
    norm_num [map_ofNat] at hb ⊢
    exact hb
  have he : π (f.eval (l:V))=0 := by
    simp only [f,eval_sub,eval_C,eval_pow,eval_X,map_sub,map_pow,map_intCast,sub_eq_zero]
    apply (hn.map π).mul_left_cancel
    have hu' := congrArg π hu
    rw [map_pow,modTri π _ hx hy,map_mul] at hu'
    rw [←hu',hN,mul_comm]
    have ha := modular π hk h₁
    rw [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_pow] at ha
    exact sub_eq_zero.mp ha
  obtain ⟨z,hz,hz'⟩ := lift ρ π hk _ hf l hd he
  simp only [f,eval_sub,eval_C,eval_pow,eval_X,sub_eq_zero] at hz
  exact ⟨z,by rw [hz,hu,mul_comm],hz',hn⟩

include ρ hk in
theorem lift_b (h: Matches e p t r l b D) {x y z:V}
    (hx:π x=(t:S)) (hy:π y=(r:S)) (hz:π z=(l:S)) :
    ∃ u:V, u*adjFactor e x y z=Tri.value x y e.b ∧ π u=(b:S) ∧
      IsUnit (adjFactor e x y z) := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂,_⟩ := h
  have hN := modAdj π e hx hy hz
  have hn := unit ρ π hk hN h₂
  obtain ⟨u,hu⟩ := (hn.dvd : _ ∣ Tri.value x y e.b)
  refine ⟨u,by rw [hu,mul_comm],?_,hn⟩
  apply (hn.map π).mul_left_cancel
  have hu' := congrArg π hu
  rw [modTri π _ hx hy,map_mul] at hu'
  rw [←hu',hN,mul_comm]
  have ha := modular π hk h₁
  rw [Int.cast_sub,Int.cast_mul] at ha
  exact (sub_eq_zero.mp ha).symm

include ρ hk in
theorem lift_matrix (h: Matches e p t r l b D) {x y z u:V}
    (hx:π x=(t:S)) (hy:π y=(r:S)) (hz:π z=(l:S)) (hu:π u=(b:S)) :
    ∃ A:Octic.Pull.M V,
      (∀ i j, π (A i j)=(D i j:S)) ∧
      ∀ i j, (e.W:V)*A i j=rowMul z u i*e.model x y i j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hw,_,he⟩ := h
  have hn := unit ρ π hk (map_intCast π e.W) hw
  choose B hB using (fun i j:Fin 3 => (hn.dvd : _ ∣ rowMul z u i*e.model x y i j))
  refine ⟨Matrix.of B,?_,fun i j => (hB i j).symm⟩
  intro i j
  apply (hn.map π).mul_left_cancel
  rw [Matrix.of_apply,←map_mul,←hB,map_mul,row_map,hz,hu,model_map,hx,hy,map_intCast]
  have ha := modular π hk (he i j)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_eq_zero] at ha
  rw [←ha,show ((rowMul l b i:ℤ):S)=rowMul (l:S) (b:S) i from row_map (Int.castRingHom S) l b i,
    show ((e.model t r i j:ℤ):S)=e.model (t:S) (r:S) i j from
      model_map (Int.castRingHom S) e t r i j]

include ρ in
theorem lift_model [CharZero k] [IsAlgClosed k] (h:Matches e p t r l b D) (he:e.Checked) :
    ∃ (x:V) (A:Octic.Pull.M V) (d:k), d≠0 ∧
      e.Represents (V.subtype x) (d • A.map V.subtype) ∧
      ∀ i j, (p:V)^2 ∣ A i j - (D i j:V) := by
  let I : Ideal V := Ideal.span {(p:V)^2}
  let φ := Ideal.Quotient.mk I
  have heq (a:V) : φ a=0 ↔ (p:V)^2 ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  obtain ⟨x,ht,hx⟩ := lift_t ρ φ heq h
  obtain ⟨y,hr,hy⟩ := lift_r ρ φ heq h hx
  obtain ⟨z,hl,hz,hn⟩ := lift_l ρ φ heq h hx hy
  obtain ⟨u,hb,hu,ha⟩ := lift_b ρ φ heq h hx hy hz
  obtain ⟨A,hA,hm⟩ := lift_matrix ρ φ heq h hx hy hz hu
  have ht' := congrArg V.subtype ht
  have hr' := congrArg V.subtype hr
  have hl' := congrArg V.subtype hl
  have hb' := congrArg V.subtype hb
  have hn' := (hn.map V.subtype).ne_zero
  have ha' := (ha.map V.subtype).ne_zero
  simp only [normFactor,adjFactor,map_mul,map_pow,Row.value_map,tri_map] at ht' hr' hl' hb' hn' ha'
  obtain ⟨d,hd,hd'⟩ := he.rep_scaled ht' hr' ((eq_div_iff hn').mpr hl') ((eq_div_iff ha').mpr hb')
  have hw : (e.W:k)≠0 := Int.cast_ne_zero.mpr he.nz.1
  have hmat : (e.W:k) • (A.map V.subtype)=
      Matrix.diagonal ![(1:k),V.subtype z,V.subtype u]*e.model (V.subtype x) (V.subtype y) := by
    ext i j
    have h₀ := congrArg V.subtype (hm i j)
    rw [map_mul,map_intCast,map_mul,row_map,model_map] at h₀
    rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.diagonal_mul]
    exact h₀
  refine ⟨x,A,d*(e.W:k),mul_ne_zero hd hw,?_,?_⟩
  · rw [←smul_smul,hmat]
    exact hd'
  · intro i j
    rw [←heq,map_sub,hA,map_intCast,sub_self]

end
end FctCubeSeven.Good.Seeds

/-!
Quadratic residue coordinates and the chosen seventh root for
the ordinary primes. The main prime needs second order agreement
in the valuation ring, not just equality of the residue.
-/
namespace FctCubeSeven.Good.Seeds
open Polynomial
noncomputable section

variable {k F:Type} [Field k] [Field F] {V:ValuationSubring k} {ρ:V→+*F}

theorem quadratic [IsAlgClosed k] (V:ValuationSubring k) (d:ℤ) :
    ∃ I:V, I^2=(d:V) := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (d:k) (by decide : 0<(2:ℕ))
  have hi' : i∈V := by
    rw [←V.valuation_le_one_iff]
    by_contra! h
    have h' := one_lt_pow₀ h (by decide : (2:ℕ)≠0)
    rw [←map_pow,hi] at h'
    apply h'.not_ge
    rw [V.valuation_le_one_iff,←map_intCast V.subtype]
    exact (d:V).2
  refine ⟨⟨i,hi'⟩,V.subtype_injective ?_⟩
  rw [map_pow,map_intCast]
  exact hi

private theorem prim (x:F) (h7:(7:F)≠0)
    (h:x^6+x^5+x^4+x^3+x^2+x+1=0) : IsPrimitiveRoot x 7 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
  · rw [mem_nthRootsFinset (by decide)]
    linear_combination (x-1)*h
  intro e
  rw [e] at h
  apply h7
  linear_combination h

theorem root97 [CharP F 97] {I:F} (h:I^2=5) :
    IsPrimitiveRoot (61+29*I) 7 := by
  have hp : (97:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 97
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 97 7).mp (by decide : ¬97∣(7:ℕ))
  apply prim _ h7
  linear_combination (594823321*I^4 + 7527591683*I^3 + 42667433606*I^2 + 149268240590*I + 389930293365)*h + (9230260447*I + 20639489836)*hp

theorem root251 [CharP F 251] {I:F} (h:I^2= -1) :
    IsPrimitiveRoot (53+63*I) 7 := by
  have hp : (251:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 251
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 251 7).mp (by decide : ¬251∣(7:ℕ))
  apply prim _ h7
  linear_combination (62523502209*I^4 + 316587257217*I^3 + 605417797152*I^2 + 435014767404*I - 129681554121)*h + (606661964 - 1093280139*I)*hp

theorem root13 [CharP F 13] {I:F} (h:I^2= -2) :
    IsPrimitiveRoot (4+5*I) 7 := by
  have hp : (13:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 13
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 13 7).mp (by decide : ¬13∣(7:ℕ))
  apply prim _ h7
  linear_combination (15625*I^4 + 78125*I^3 + 131875*I^2 + 25875*I - 149025)*h + (23347 - 1005*I)*hp

theorem root503 [CharP F 503] {I:F} (h:I^2= -1) :
    IsPrimitiveRoot (72+83*I) 7 := by
  have hp : (503:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 503
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 503 7).mp (by decide : ¬503∣(7:ℕ))
  apply prim _ h7
  linear_combination (326940373369*I^4 + 1705604598419*I^3 + 3380551121472*I^2 + 2592569169624*I - 577612386623)*h + (1429202040 - 3216107987*I)*hp

theorem root167 [CharP F 167] {I:F} (h:I^2= -1) :
    IsPrimitiveRoot (61+11*I) 7 := by
  have hp : (167:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 167
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 167 7).mp (by decide : ¬167∣(7:ℕ))
  apply prim _ h7
  linear_combination (1771561*I^4 + 59105717*I^3 + 819896000*I^2 + 6032981108*I + 24587676135)*h + (302287469*I + 166415396)*hp

theorem root461 [CharP F 461] {I:F} (h:I^2= -2) :
    IsPrimitiveRoot (133+225*I) 7 := by
  have hp : (461:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 461
  have h7 : (7:F)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff F 461 7).mp (by decide : ¬461∣(7:ℕ))
  apply prim _ h7
  linear_combination (129746337890625*I^4 + 460743662109375*I^3 + 422238793359375*I^2 - 383506248796875*I - 605672185944375)*h + (1786438101375*I + 2639742307613)*hp


theorem root_lift [CharP F 251] [IsLocalHom ρ] {I ξ:V} (hI:I^2= -1)
    (hz:IsPrimitiveRoot (V.subtype ξ) 7) (hξ:ρ ξ=53+63*ρ I) :
    (251:V)^2∣ξ-(32432+52271*I) := by
  let w := 32432+52271*I
  have h : ξ^7=1 := by
    apply V.subtype_injective
    rw [map_pow,map_one]
    exact hz.pow_eq_one
  have hw : w^7-1=251^2*(38866777472289959453335022681*I+
      35896980660963346685007277191) := by
    unfold w
    linear_combination (1066168042720792684124100300531791*I^5+
      4630593134446351482095038293277904*I^4+
      7553108221538399101032465400961713*I^3+
      4282582680137072978128212930499376*I^2-
      2022850181352261049455864920971953*I-
      2223804442575325592900469362168624)*hI
  have hp : (251:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 251
  have hr : ρ w=ρ ξ := by
    rw [hξ]
    simp only [w,map_add,map_mul,map_ofNat]
    linear_combination (129+208*ρ I)*hp
  let a := ∑ i ∈ Finset.range 7, ξ^i*w^(7-1-i)
  have hu : IsUnit a := by
    apply isUnit_of_map_unit ρ
    simp only [a,map_sum,map_mul,map_pow,hr,geom_sum₂_self]
    have h7 : ((7:ℕ):F)≠0 := mt (CharP.cast_eq_zero_iff F 251 7).mp (by decide)
    have hn : (ρ ξ)^7=1 := by rw [←map_pow,h,map_one]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero h7 (pow_ne_zero _
      (fun e => zero_ne_one (by simpa only [e,zero_pow (by decide : (7:ℕ)≠0)] using hn))))
  have hh : (251:V)^2 ∣ a*(ξ-w) := by
    unfold a
    rw [geom_sum₂_mul,h,←neg_sub,hw]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := (hu.dvd : a ∣ 1)
  have he : ξ-w=a*(ξ-w)*b := by rw [mul_right_comm,←hb,one_mul]
  change (251:V)^2 ∣ ξ-w
  rw [he]
  exact dvd_mul_of_dvd_left hh _

end
end FctCubeSeven.Good.Seeds

/-!
Reduction of a monic polynomial over an algebraically closed
valued field. Every root of the reduced polynomial lifts,
independently of its multiplicity. Apply this to the three
successive choices of cyclic factors.
-/

namespace FctCubeSeven.Good.Seeds
open Matrix Polynomial C5.Octic KleinTensor
noncomputable section

variable {k F:Type} [Field k] [Field F] [IsAlgClosed k] {V:ValuationSubring k} {ρ:V→+*F}

theorem lift_any (f:V[X]) (hf:f.Monic) (a:F) (ha:(f.map ρ).eval a=0) :
    ∃ x:V, f.eval x=0 ∧ ρ x=a := by
  induction f using WellFounded.induction (measure (fun g:V[X] => g.natDegree)).wf with
  | h f ih =>
    have hd : f.natDegree≠0 := by
      intro h0
      obtain ⟨c,hc⟩ : ∃ c:V, f=C c := ⟨_,eq_C_of_natDegree_eq_zero h0⟩
      rw [hc,Monic.def,leadingCoeff_C] at hf
      rw [hc,hf,C_1,Polynomial.map_one,eval_one] at ha
      exact one_ne_zero ha
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero k f (degree_ne_of_natDegree_ne hd)
    have hu : IsIntegral V x := ⟨f,hf,hx⟩
    obtain ⟨t,rfl⟩ := (isIntegrallyClosed_iff k).mp inferInstance hu
    have ht : f.eval t=0 := by
      apply IsFractionRing.injective V k
      rw [map_zero]
      rw [aeval_def,eval₂_eq_eval_map,eval_map_apply] at hx
      exact hx
    by_cases he : ρ t=a
    · exact ⟨t,ht,he⟩
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot t from ht)
    have hm : g.Monic := (monic_X_sub_C t).of_mul_monic_left (by rwa [←hg])
    have hh : g.natDegree<f.natDegree := by
      rw [hg,natDegree_mul (monic_X_sub_C t).ne_zero hm.ne_zero,natDegree_X_sub_C]
      omega
    rw [hg,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      eval_mul,eval_sub,eval_X,eval_C] at ha
    obtain ⟨u,hu,hu'⟩ := ih g hh hm ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr (Ne.symm he)))
    exact ⟨u,by rw [hg,eval_mul,hu,mul_zero],hu'⟩

theorem residue_model {e:Entry} {t r l b:F} {D:Octic.Pull.M F} (he:e.Checked)
    (ht:t^8=Row.value t e.T) (hr:r^3=Tri.value t r e.A)
    (hl:l^7*normFactor e t r=Tri.value t r e.b ^ 3) (hn:normFactor e t r≠0)
    (hb:b*adjFactor e t r l=Tri.value t r e.b) (ha:adjFactor e t r l≠0)
    (hw:(e.W:F)≠0) (hD:∀ i j,rowMul l b i*e.model t r i j=(e.W:F)*D i j)
    [CharZero k] (ρ:V→+*F) [IsLocalHom ρ] :
    ∃ (x:V) (A:Octic.Pull.M V) (d:k), d≠0 ∧
      e.Represents (V.subtype x) (d • A.map V.subtype) ∧ ∀ i j,ρ (A i j)=D i j := by
  obtain ⟨x,hx,hx'⟩ := lift_any (ρ:=ρ) (Smooth.form V e.T) (Smooth.form_monic _ _) t
    (by
      simp only [Smooth.form,Row.value,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_intCast,Polynomial.map_X,
      eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_intCast]
      exact sub_eq_zero.mpr ht)
  simp only [Smooth.form,Row.value,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_intCast,
    sub_eq_zero] at hx
  change x^8=Row.value x e.T at hx
  obtain ⟨y,hy,hy'⟩ := lift_any (ρ:=ρ) (cubic x e.A) (cubic_monic _ _) r (by
    simp only [cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    simp only [eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    simp only [Row.value_map,hx']
    exact sub_eq_zero.mpr hr)
  simp only [cubic,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow,sub_eq_zero] at hy
  change y^3=Tri.value x y e.A at hy
  have hN : IsUnit (normFactor e x y) := by
    apply isUnit_of_map_unit ρ
    simpa only [normFactor,map_mul,map_pow,tri_map,hx',hy',isUnit_iff_ne_zero] using hn
  obtain ⟨L,hL⟩ := (hN.dvd : _ ∣ Tri.value x y e.b^3)
  have hL' : ρ L=l^7 := by
    have h := congrArg ρ hL
    simp only [normFactor,map_mul,map_pow,tri_map,hx',hy'] at h
    apply mul_left_cancel₀ hn
    rw [←show Tri.value t r e.b ^ 3=normFactor e t r*ρ L from h,←hl,mul_comm]
  obtain ⟨z,hz,hz'⟩ := lift_any (ρ:=ρ) (X^7-C L) (by monicity!) l (by
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_sub,
      eval_pow,eval_X,eval_C,hL',sub_self])
  rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hz
  have hQ : IsUnit (adjFactor e x y z) := by
    apply isUnit_of_map_unit ρ
    simpa only [adjFactor,map_mul,map_pow,tri_map,hx',hy',hz',isUnit_iff_ne_zero] using ha
  obtain ⟨u,hu⟩ := (hQ.dvd : _ ∣ Tri.value x y e.b)
  have hu' : ρ u=b := by
    have h := congrArg ρ hu
    simp only [adjFactor,map_mul,map_pow,tri_map,hx',hy',hz'] at h
    apply mul_left_cancel₀ ha
    rw [←show Tri.value t r e.b=adjFactor e t r l*ρ u from h,←hb,mul_comm]
  have hw' := isUnit_of_map_unit ρ (e.W:V) (by rw [map_intCast,isUnit_iff_ne_zero];exact hw)
  choose B hB using (fun i j:Fin 3 => (hw'.dvd : _ ∣ rowMul z u i*e.model x y i j))
  let A : Octic.Pull.M V := Matrix.of B
  have hB' (i j:Fin 3) : (e.W:V)*A i j=rowMul z u i*e.model x y i j := (hB i j).symm
  have ht' := congrArg V.subtype hx
  have hr' := congrArg V.subtype hy
  have hl' := congrArg V.subtype (show z^7*normFactor e x y=Tri.value x y e.b^3 by
    rw [hz,hL,mul_comm])
  have hb' := congrArg V.subtype (show u*adjFactor e x y z=Tri.value x y e.b by rw [hu,mul_comm])
  have hn' := (hN.map V.subtype).ne_zero
  have ha' := (hQ.map V.subtype).ne_zero
  simp only [normFactor,adjFactor,map_mul,map_pow,Row.value_map,tri_map] at ht' hr' hl' hb' hn' ha'
  obtain ⟨d,hd,hd'⟩ := he.rep_scaled ht' hr' ((eq_div_iff hn').mpr hl') ((eq_div_iff ha').mpr hb')
  have hw₀ : (e.W:k)≠0 := Int.cast_ne_zero.mpr he.nz.1
  have hmat : (e.W:k) • (A.map V.subtype)=
      Matrix.diagonal ![(1:k),V.subtype z,V.subtype u]*e.model (V.subtype x) (V.subtype y) := by
    ext i j
    have h₀ := congrArg V.subtype (hB' i j)
    rw [map_mul,map_intCast,map_mul,row_map,model_map] at h₀
    rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.diagonal_mul]
    exact h₀
  refine ⟨x,A,d*(e.W:k),mul_ne_zero hd hw₀,?_,?_⟩
  · rw [←smul_smul,hmat]
    exact hd'
  · intro i j
    have h := congrArg ρ (hB' i j)
    rw [map_mul,map_intCast,map_mul,row_map,model_map,hx',hy',hz',hu',hD] at h
    exact mul_left_cancel₀ hw h

end
end FctCubeSeven.Good.Seeds
