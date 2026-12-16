import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Conjectures.Goldbach.FctCube7.FiveModel
import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.RegularSeven
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.FctCube7.KleinRankResult

section JoinFiveDyadicKit

/-!
The short cyclic quotient and its integral Weierstrass model agree
by an explicit additive change of coordinates.  This identity is
needed before taking the good reduction at two.
-/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {k : Type} [Field k]

/-- The short model used for the cyclic periods. -/
def short (k : Type) [Field k] : Affine k := ⟨0, 0, 0, -35, -98⟩

/-- An integral model of discriminant (-7^3). -/
def model (k : Type) [Field k] : Affine k := ⟨1, -1, 0, -2, -1⟩

def toX (x : k) : k := (x + 1) / 4
def toY (x y : k) : k := (y - x - 1) / 8

variable [CharZero k]

theorem nonsingular {x y : k} (h : (short k).Nonsingular x y) :
    (model k).Nonsingular (toX x) (toY x y) := by
  have hd : (model k).Δ ≠ 0 := by norm_num [model, Δ, b₂, b₄, b₆, b₈]
  apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  have he := h.1
  rw [equation_iff] at he ⊢
  dsimp only [short, model, toX, toY] at he ⊢
  linear_combination (1 / 64 : k) * he

private theorem sameX {x₁ x₂ : k} : toX x₁ = toX x₂ ↔ x₁ = x₂ := by
  constructor
  · intro h
    unfold toX at h
    linear_combination (4 : k) * h
  · rintro rfl
    rfl

private theorem opposite {x₁ x₂ y₁ y₂ : k} (hx : x₁ = x₂) :
    toY x₁ y₁ = (model k).negY (toX x₂) (toY x₂ y₂) ↔
      y₁ = (short k).negY x₂ y₂ := by
  subst x₂
  simp only [toX, toY, negY, model, short, one_mul, zero_mul, sub_zero]
  constructor
  · intro h
    linear_combination (8 : k) * h
  · intro h
    linear_combination (1 / 8 : k) * h

private theorem secant {x₁ x₂ y₁ y₂ : k} (hx : x₁ ≠ x₂) :
    (model k).slope (toX x₁) (toX x₂) (toY x₁ y₁) (toY x₂ y₂) =
      ((short k).slope x₁ x₂ y₁ y₂ - 1) / 2 := by
  rw [slope_of_X_ne (fun h => hx (sameX.mp h)), slope_of_X_ne hx]
  have he : toX x₁ - toX x₂ = (x₁ - x₂) / 4 := by unfold toX; ring
  rw [he]
  unfold toY
  field_simp [sub_ne_zero.mpr hx]
  ring

private theorem tangent {x y₁ y₂ : k} (h₁ : (short k).Nonsingular x y₁)
    (h₂ : (short k).Nonsingular x y₂) (hy : y₁ ≠ (short k).negY x y₂) :
    (model k).slope (toX x) (toX x) (toY x y₁) (toY x y₂) =
      ((short k).slope x x y₁ y₂ - 1) / 2 := by
  have hy' : toY x y₁ ≠ (model k).negY (toX x) (toY x y₂) :=
    fun h => hy (opposite rfl |>.mp h)
  have hey : y₁ = y₂ := (Y_eq_of_X_eq h₁.1 h₂.1 rfl).resolve_right hy
  have hn : y₁ ≠ 0 := by
    intro hz
    apply hy
    rw [← hey, hz]
    simp [short, negY]
  rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
  have he : toY x y₁ - (model k).negY (toX x) (toY x y₁) = y₁ / 4 := by
    simp only [model, negY, toX, toY, one_mul, sub_zero]
    ring
  rw [he]
  simp only [model, short, negY, toX, toY, one_mul, zero_mul, sub_zero]
  field_simp [hn]
  ring

private theorem addedX (x₁ x₂ l : k) :
    toX ((short k).addX x₁ x₂ l) =
      (model k).addX (toX x₁) (toX x₂) ((l - 1) / 2) := by
  simp only [toX, addX, short, model, zero_mul, one_mul, sub_zero, add_zero]
  ring

private theorem addedY (x₁ x₂ y₁ l : k) :
    toY ((short k).addX x₁ x₂ l) ((short k).addY x₁ x₂ y₁ l) =
      (model k).addY (toX x₁) (toX x₂) (toY x₁ y₁) ((l - 1) / 2) := by
  simp only [toX, toY, addX, addY, negAddY, negY, short, model,
    zero_mul, one_mul, sub_zero, add_zero]
  ring

private def point : (short k).Point → (model k).Point
  | .zero => 0
  | .some x y h => .some (toX x) (toY x y) (nonsingular h)

private theorem additive (P Q : (short k).Point) : point (P + Q) = point P + point Q := by
  cases P with
  | zero =>
    change point ((0 : (short k).Point) + Q) = 0 + point Q
    rw [zero_add,zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change point (Point.some x₁ y₁ h₁ + (0 : (short k).Point)) = point (.some x₁ y₁ h₁) + 0
      rw [add_zero,add_zero]
    | some x₂ y₂ h₂ =>
      by_cases h : x₁ = x₂ ∧ y₁ = (short k).negY x₂ y₂
      · rw [Point.add_of_Y_eq h.1 h.2]
        simp only [point]
        rw [Point.add_of_Y_eq (sameX.mpr h.1) ((opposite h.1).mpr h.2)]
      · have hh :
          ¬(toX x₁ = toX x₂ ∧ toY x₁ y₁ = (model k).negY (toX x₂) (toY x₂ y₂)) := by
          rintro ⟨hx,hy⟩
          exact h ⟨sameX.mp hx, (opposite (sameX.mp hx)).mp hy⟩
        have hs : (model k).slope (toX x₁) (toX x₂) (toY x₁ y₁) (toY x₂ y₂) =
            ((short k).slope x₁ x₂ y₁ y₂ - 1) / 2 := by
          by_cases hx : x₁ = x₂
          · subst x₂
            exact tangent h₁ h₂ (fun hy => h ⟨rfl,hy⟩)
          · exact secant hx
        rw [Point.add_some h]
        simp only [point]
        rw [Point.add_some hh, Point.some.injEq, hs]
        exact ⟨addedX _ _ _, addedY _ _ _ _⟩

/-- The change of coordinates preserves the affine elliptic curve group law. -/
def hom : (short k).Point →+ (model k).Point where
  toFun := point
  map_zero' := rfl
  map_add' := additive

theorem hom_some {x y : k} (h : (short k).Nonsingular x y) :
    hom (.some x y h) = .some (toX x) (toY x y) (nonsingular h) := rfl

end FctCubeSeven.C5.Minimal

/-!
In characteristic two the two affine residues of the fifth curve
differ by an element of exact order four on the minimal quotient.
-/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {F : Type} [Field F] [CharP F 2]

private theorem twoF : (2:F)=0 := CharP.cast_eq_zero F 2

private theorem smF : (model F).Δ≠0 := by
  have hs : (model F).Δ= -(7^3:F) := by
    dsimp only [model,Δ,b₂,b₄,b₆,b₈]
    ring
  have h7 : (7:F)=1 := by linear_combination 3*(twoF (F:=F))
  rw [hs,h7,one_pow]
  exact neg_ne_zero.mpr one_ne_zero

private theorem pointOne (t : F) (ht : t^2+t+1=0) : (model F).Nonsingular 1 t := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero smF).mp
  rw [equation_iff]
  dsimp only [model]
  linear_combination ht+(twoF (F:=F))

private theorem pointT : (model F).Nonsingular 0 (1:F) := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero smF).mp
  rw [equation_iff]
  dsimp only [model]
  linear_combination (twoF (F:=F))

omit [CharP F 2] in
private theorem secantX (t : F) (ht : t^2+t+1=0) :
    (model F).addX (t+1) t ((t+1))=1 := by
  dsimp only [model,addX]
  linear_combination ht

private theorem secantY (t : F) (ht : t^2+t+1=0) :
    (model F).addY (t+1) t t (t+1)=t := by
  rw [addY,negY,negAddY,secantX t ht]
  dsimp only [model]
  linear_combination ht-(t+1)*(twoF (F:=F))

private theorem doubleX (t : F) (ht : t^2+t+1=0) :
    (model F).addX 1 1 (t+1)=0 := by
  dsimp only [model,addX]
  linear_combination ht+t*(twoF (F:=F))

private theorem doubleY (t : F) (ht : t^2+t+1=0) :
    (model F).addY 1 1 t (t+1)=1 := by
  rw [addY,negY,negAddY,doubleX t ht]
  dsimp only [model]
  ring

/-- Exact order of the difference, independent of a choice of finite field presentation. -/
theorem order_four {t : F} (ht : t^2+t+1=0)
    (p : (model F).Nonsingular t (t+1)) (q : (model F).Nonsingular (t+1) t) :
    addOrderOf ((Point.some (t+1) t q) - (Point.some t (t+1) p))=4 := by
  let D := (Point.some (t+1) t q) - (Point.some t (t+1) p)
  let T := Point.some 0 (1:F) pointT
  have hx : t+1≠t := by
    intro h
    exact one_ne_zero (by linear_combination h)
  have hy : (model F).negY t (t+1)=1 := by
    dsimp only [model,negY]
    linear_combination -(t+1)*(twoF (F:=F))
  have hs : (model F).slope (t+1) t t ((model F).negY t (t+1))=t+1 := by
    rw [slope_of_X_ne hx,hy]
    have hh : t+1-t=1 := by ring
    rw [hh,div_one]
    linear_combination -(twoF (F:=F))
  have he : D=Point.some 1 t (pointOne t ht) := by
    change Point.some (t+1) t q - Point.some t (t+1) p = _
    rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hx,Point.some.injEq,hs]
    exact ⟨secantX t ht,secantY t ht⟩
  have hdY : t≠(model F).negY 1 t := by
    intro h
    dsimp only [model,negY] at h
    exact one_ne_zero (by linear_combination h-t*(twoF (F:=F)))
  have hdS : (model F).slope 1 1 t t=t+1 := by
    rw [slope_of_Y_ne rfl hdY]
    have hd : t-(model F).negY 1 t=1 := by
      dsimp only [model,negY]
      linear_combination t*(twoF (F:=F))
    rw [hd,div_one]
    dsimp only [model]
    linear_combination -(t+1)*(twoF (F:=F))
  have h2 : (2:ℕ) • D=T := by
    rw [two_nsmul,he,Point.add_self_of_Y_ne hdY]
    change Point.some _ _ _=Point.some 0 (1:F) _
    rw [Point.some.injEq,hdS]
    exact ⟨doubleX t ht,doubleY t ht⟩
  have hT : (2:ℕ) • T=0 := by
    rw [two_nsmul]
    change Point.some 0 (1:F) pointT + Point.some 0 (1:F) pointT=0
    apply Point.add_self_of_Y_eq
    dsimp only [model,negY]
    linear_combination (twoF (F:=F))
  change addOrderOf D=4
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
  · rw [show (4:ℕ)=2*2 by decide,mul_nsmul,h2,hT]
  · intro s hp hdiv
    have hs' : s=2 := by
      have h := hp.dvd_mul.mp (show s∣2*2 from hdiv)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h.elim id id)
    subst s
    change (2:ℕ) • D≠0
    rw [h2]
    exact Point.some_ne_zero _

end FctCubeSeven.C5.Minimal

/-!
A secant with unit numerator in the slope gives the actual infinity
parameter of a difference of two integral points.  The remainder is
controlled modulo the square of the specified element, without
identifying its ideal with the maximal ideal.
-/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k]

def tParam : (model k).Point → k
  | .zero => 0
  | .some x y _ => -x/y

def wParam : (model k).Point → k
  | .zero => 0
  | .some _ y _ => -1/y

def quotient {R : Type} [CommRing R] (x y : R) (h : IsUnit y) : R := x*(↑h.unit⁻¹:R)

theorem quotient_mul {R : Type} [CommRing R] (x y : R) (h : IsUnit y) :
    quotient x y h*y=x := by
  rw [quotient,mul_assoc]
  exact congrArg (x*·) h.val_inv_mul |>.trans (mul_one x)

theorem quotient_coe (V : ValuationSubring k) (x y : V) (h : IsUnit y) :
    ((quotient x y h : V):k)=(x:k)/(y:k) := by
  apply (eq_div_iff (h.map V.subtype).ne_zero).mpr
  simpa only [map_mul,ValuationSubring.subtype_apply] using congrArg V.subtype (quotient_mul x y h)

variable [CharZero k]

private theorem secant_over_field {x y u v : k} {p : (model k).Nonsingular x y}
    {q : (model k).Nonsingular u v} (hxu : x≠u) (hn : y+v+u≠0) :
    let s := (x-u)/(y+v+u)
    let A := 1+s-(-1+x+u)*s^2
    let B := (1+s)*A-s^2*x+s^3*y
    B≠0 →
      tParam (Point.some x y p - Point.some u v q)=s*A/B ∧
      wParam (Point.some x y p - Point.some u v q)=s^3/B := by
  intro s A B hB
  have hs : s≠0 := div_ne_zero (sub_ne_zero.mpr hxu) hn
  let l := (model k).slope x u y ((model k).negY u v)
  have hl : l=s⁻¹ := by
    change (model k).slope x u y ((model k).negY u v)=s⁻¹
    rw [slope_of_X_ne hxu,negY]
    have he : y-(-v-(model k).a₁*u-(model k).a₃)=y+v+u := by
      dsimp only [model]
      ring
    rw [he]
    exact (inv_div (x-u) (y+v+u)).symm
  have hA : (model k).addX x u l=A/s^2 := by
    rw [hl]
    dsimp only [addX,model,A]
    field_simp
    ring
  have hY : (model k).addY x u y l= -B/s^3 := by
    rw [addY,negY,negAddY,hA,hl]
    dsimp only [model,B]
    field_simp
    ring
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hxu]
  change -((model k).addX x u l)/((model k).addY x u y l)=s*A/B ∧
    -1/((model k).addY x u y l)=s^3/B
  rw [hA,hY]
  constructor <;> field_simp <;> ring

/-- The first jet of the difference is the inverse secant slope. -/
theorem difference_jet (V : ValuationSubring k) {π x y u v : V}
    (hπ : residue V π=0) (hxu : π∣x-u) (hunit : IsUnit (y+v+u))
    (p : (model k).Nonsingular (x:k) (y:k))
    (q : (model k).Nonsingular (u:k) (v:k)) :
    let s := quotient (x-u) (y+v+u) hunit
    (Point.some (x:k) (y:k) p - Point.some (u:k) (v:k) q=0 ∨
      wParam (Point.some (x:k) (y:k) p - Point.some (u:k) (v:k) q)≠0) ∧ ∃ a d : V,
      tParam (Point.some (x:k) (y:k) p - Point.some (u:k) (v:k) q)=(a:k) ∧
      wParam (Point.some (x:k) (y:k) p - Point.some (u:k) (v:k) q)=(d:k) ∧
      π∣a ∧ π^3∣d ∧ π^2∣a-s := by
  intro s
  have hs : π∣s := dvd_mul_of_dvd_left hxu _
  have hs0 : residue V s=0 := by
    obtain ⟨a,ha⟩ := hs
    rw [ha,map_mul,hπ,zero_mul]
  by_cases h : (x:k)=(u:k)
  · have h' : x=u := V.subtype_injective h
    have hn : (y:k)≠(model k).negY (u:k) (v:k) := by
      intro e
      apply (hunit.map V.subtype).ne_zero
      change V.subtype (y+v+u)=0
      simp only [map_add,ValuationSubring.subtype_apply]
      dsimp only [model,negY] at e
      linear_combination e
    have hy : (y:k)=(v:k) := Y_eq_of_Y_ne p.1 q.1 h hn
    have hP : Point.some (x:k) (y:k) p = Point.some (u:k) (v:k) q :=
      by rw [Point.some.injEq]; exact ⟨h,hy⟩
    have hh : s=0 := by change quotient (x-u) (y+v+u) hunit=0; simp [h',quotient]
    refine ⟨.inl (by rw [hP,sub_self]),0,0,?_,?_,dvd_zero _,dvd_zero _,?_⟩
    · rw [hP,sub_self]
      rfl
    · rw [hP,sub_self]
      rfl
    · rw [hh,sub_zero]
      exact dvd_zero _
  let A : V := 1+s-(-1+x+u)*s^2
  let B : V := (1+s)*A-s^2*x+s^3*y
  have hA : residue V A=1 := by simp [A,hs0]
  have hB : residue V B=1 := by simp [B,hs0,hA]
  have hBu := (residue_ne_zero_iff_isUnit _).mp (hB.trans_ne one_ne_zero)
  let a := quotient (s*A) B hBu
  let d := quotient (s^3) B hBu
  have hat : π∣a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _
  have hdt : π^3∣d := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hs 3) _
  have ha : π^2∣a-s := by
    apply hBu.dvd_mul_right.mp
    rw [sub_mul,quotient_mul]
    have he : s*A-s*B=s^2*(-A+s*x-s^2*y) := by unfold B; ring
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hs 2) _
  have hn : (y:k)+(v:k)+(u:k)≠0 := by
    simpa only [map_add,ValuationSubring.subtype_apply] using (hunit.map V.subtype).ne_zero
  have es : (s:k)=((x:k)-(u:k))/((y:k)+(v:k)+(u:k)) := by
    have hh := quotient_coe V (x-u) (y+v+u) hunit
    change (s:k)=V.subtype (x-u)/V.subtype (y+v+u) at hh
    simpa only [map_add,map_sub,ValuationSubring.subtype_apply] using hh
  have eA : (A:k)=1+(s:k)-(-1+(x:k)+(u:k))*(s:k)^2 := by
    change V.subtype (1+s-(-1+x+u)*s^2)=_
    simp only [map_sub,map_add,map_mul,map_pow,map_neg,map_one,ValuationSubring.subtype_apply]
  have eB : (B:k)=(1+(s:k))*(A:k)-(s:k)^2*(x:k)+(s:k)^3*(y:k) := by
    change V.subtype ((1+s)*A-s^2*x+s^3*y)=_
    simp only [map_sub,map_add,map_mul,map_pow,map_one,ValuationSubring.subtype_apply]
  have hh := secant_over_field (p:=p) (q:=q) h hn
  dsimp only at hh
  rw [←es,←eA,←eB] at hh
  obtain ⟨hh₁,hh₂⟩ := hh (hBu.map V.subtype).ne_zero
  refine ⟨.inr ?_,a,d,?_,?_,hat,hdt,ha⟩
  · rw [hh₂]
    exact div_ne_zero (pow_ne_zero _ (by rw [es]; exact div_ne_zero (sub_ne_zero.mpr h) hn))
      (hBu.map V.subtype).ne_zero
  · have hq₁ := quotient_coe V (s*A) B hBu
    change (a:k)=V.subtype (s*A)/V.subtype B at hq₁
    simp only [map_mul,ValuationSubring.subtype_apply] at hq₁
    exact hh₁.trans hq₁.symm
  · have hq₂ := quotient_coe V (s^3) B hBu
    change (d:k)=V.subtype (s^3)/V.subtype B at hq₂
    simp only [map_pow,ValuationSubring.subtype_apply] at hq₂
    exact hh₂.trans hq₂.symm

end

end FctCubeSeven.C5.Minimal

/-!
The tangent formula in the infinity chart of the minimal quotient.
The error terms are divisible by the square of the local parameter.
-/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k]

def chartDen {R : Type} [CommRing R] (a d e : R) :=
  1-a+a^2+2*a*(d+e)+d^2+d*e+e^2

def chartNum {R : Type} [CommRing R] (a b e : R) :=
  a^2+a*b+b^2+(1-a-b)*e-2*e^2

def thirdDen {R : Type} [CommRing R] (α : R) :=
  1-α-2*α^2-α^3

def thirdNum {R : Type} [CommRing R] (α γ : R) :=
  α-γ*(1+4*α+3*α^2)

omit [CharZero k] in
private theorem affine_eq {x y : k} (h : (model k).Equation x y) :
    y^2+x*y=x^3-x^2-2*x-1 := by
  rw [equation_iff] at h
  dsimp only [model] at h
  linear_combination h

omit [CharZero k] in
private theorem at_infinity {x y : k} (h : (model k).Equation x y) (hy : y≠0) :
    let a := -x/y
    let d := -1/y
    d=a^3+(a-a^2)*d-2*a*d^2-d^3 := by
  dsimp only
  field_simp [hy]
  linear_combination -(affine_eq h)

omit [CharZero k] in
private theorem slope_data {x y u v : k} (p : (model k).Nonsingular x y)
    (q : (model k).Nonsingular u v) (hxy : ¬(x=u ∧ y=(model k).negY u v)) :
    let m := (model k).slope x u y v
    let h := y-m*x
    m*(x-u)=y-v ∧
      x^2+x*u+u^2=(m^2+m+1)*(x+u)+(2*m*h+h+2) := by
  intro m h
  have hm : m*(x-u)=y-v := by
    by_cases hx : x=u
    · have hy := Y_eq_of_Y_ne p.1 q.1 hx (fun he => hxy ⟨hx,he⟩)
      simp [hx,hy]
    · change (model k).slope x u y v*(x-u)=y-v
      rw [slope_of_X_ne hx,div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  refine ⟨hm,?_⟩
  have hy : y=m*x+h := by unfold h; ring
  have hv : v=m*u+h := by unfold h; linear_combination hm
  by_cases hx : x=u
  · have hn : y≠(model k).negY x y := by
      intro he
      have hv' := Y_eq_of_Y_ne p.1 q.1 hx (fun hg => hxy ⟨hx,hg⟩)
      exact hxy ⟨hx,by rwa [← hx,←hv']⟩
    have he : m*(2*y+x)=3*x^2-2*x-2-y := by
      have hh := sub_ne_zero.mpr hn
      change (model k).slope x u y v*(2*y+x)=3*x^2-2*x-2-y
      rw [←hx,←(Y_eq_of_Y_ne p.1 q.1 hx (fun hg => hxy ⟨hx,hg⟩)),slope_of_Y_ne rfl hn]
      have hh' : 2*y+x = y-(model k).negY x y := by
        dsimp only [negY,model]
        ring
      rw [hh',div_mul_cancel₀ _ hh]
      dsimp only [model]
      ring
    rw [←hx]
    linear_combination -he+(2*m+1)*hy
  · have hP := affine_eq p.1
    have hQ := affine_eq q.1
    rw [hy] at hP
    rw [hv] at hQ
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination hQ-hP

private theorem line_data {x y u v : k} (p : (model k).Nonsingular x y)
    (q : (model k).Nonsingular u v) (hxy : ¬(x=u ∧ y=(model k).negY u v))
    (hy : y≠0) (hv : v≠0) (α γ : k)
    (hD : chartDen (-x/y) (-1/y) (-1/v)≠0)
    (hα : chartDen (-x/y) (-1/y) (-1/v)*α=chartNum (-x/y) (-u/v) (-1/v))
    (hγ : γ= -1/y-α*(-x/y)) :
    let m := (model k).slope x u y v
    m*γ=α ∧ (y-m*x)*γ= -1 := by
  intro m
  let a := -x/y
  let b := -u/v
  let d := -1/y
  let e := -1/v
  let D := chartDen a d e
  let N := chartNum a b e
  have hleft : γ*y=α*x-1 := by
    rw [hγ]
    field_simp [hy]
    ring
  have hm : m*γ=α := by
    by_cases hx : x=u
    · have hne : y≠(model k).negY u v := fun h => hxy ⟨hx,h⟩
      have hyv := Y_eq_of_Y_ne p.1 q.1 hx hne
      subst u
      subst v
      have hN : N*y^2=3*x^2-2*x-2-y := by
        dsimp only [N,chartNum,a,b,e]
        field_simp [hy]
        ring
      have hDd : D*y^2=y^2+x*y+x^2+4*x+3 := by
        dsimp only [D,chartDen,a,d,e]
        field_simp [hy]
        ring
      have hY : D*γ*y^2=2*y+x := by
        apply mul_left_cancel₀ hy
        calc
          y*(D*γ*y^2)=(D*y^2)*(γ*y) := by ring
          _=x*(N*y^2)-D*y^2 := by
            rw [hleft]
            change D*α=N at hα
            linear_combination (x*y^2)*hα
          _=y*(2*y+x) := by
            rw [hN,hDd]
            linear_combination -3*(affine_eq p.1)
      have hS : m*(2*y+x)=N*y^2 := by
        change (model k).slope x x y y*(2*y+x)=N*y^2
        rw [slope_of_Y_ne rfl hne,hN]
        have he : 2*y+x=y-(model k).negY x y := by dsimp only [model,negY]; ring
        rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
        dsimp only [model]
        ring
      apply mul_left_cancel₀ (mul_ne_zero hD (pow_ne_zero _ hy))
      calc
        D*y^2*(m*γ)=m*(D*γ*y^2) := by ring
        _=m*(2*y+x) := by rw [hY]
        _=N*y^2 := hS
        _=D*y^2*α := by
          change D*α=N at hα
          linear_combination -(y^2)*hα
    · have hd : D*(d-e)=(a-b)*N := by
        dsimp only [D,N,chartDen,chartNum]
        exact (show _ from by
          have h₁ : d=a^3+(a-a^2)*d-2*a*d^2-d^3 := at_infinity p.1 hy
          have h₂ : e=b^3+(b-b^2)*e-2*b*e^2-e^3 := at_infinity q.1 hv
          linear_combination h₁-h₂)
      have he : d-e=α*(a-b) := by
        apply mul_left_cancel₀ hD
        change D*α=N at hα
        linear_combination hd-(a-b)*hα
      have hg : γ=e-α*b := by
        change γ=d-α*a at hγ
        linear_combination hγ+he
      have hright : γ*v=α*u-1 := by
        rw [hg]
        dsimp only [e,b]
        field_simp [hv]
        ring
      change (model k).slope x u y v*γ=α
      rw [slope_of_X_ne hx]
      apply (div_mul_eq_mul_div _ _ _).trans
      apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
      linear_combination hleft-hright
  refine ⟨hm,?_⟩
  linear_combination hleft-x*hm

/-- The exact Vieta formula for addition near the point at infinity. -/
theorem infinity_sum {x y u v : k} (p : (model k).Nonsingular x y)
    (q : (model k).Nonsingular u v) (hxy : ¬(x=u ∧ y=(model k).negY u v))
    (hy : y≠0) (hv : v≠0) (α γ : k)
    (hD : chartDen (-x/y) (-1/y) (-1/v)≠0)
    (hα : chartDen (-x/y) (-1/y) (-1/v)*α=chartNum (-x/y) (-u/v) (-1/v))
    (hγ : γ= -1/y-α*(-x/y)) (hA : thirdDen α≠0) :
    let c := -(-x/y)-(-u/v)-thirdNum α γ/thirdDen α
    c≠1 →
      wParam (Point.some x y p + Point.some u v q)≠0 ∧
      tParam (Point.some x y p + Point.some u v q)= -c/(1-c) ∧
      wParam (Point.some x y p + Point.some u v q)= -(α*c+γ)/(1-c) := by
  intro c hc
  let m := (model k).slope x u y v
  let h := y-m*x
  obtain ⟨hm,hγh⟩ := line_data p q hxy hy hv α γ hD hα hγ
  change m*γ=α at hm
  change h*γ= -1 at hγh
  have hh : h≠0 := left_ne_zero_of_mul (hγh.trans_ne (neg_ne_zero.mpr one_ne_zero))
  have hM : m= -h*α := by linear_combination -h*hm+m*hγh
  obtain ⟨hm',hd⟩ := slope_data p q hxy
  change m*(x-u)=y-v at hm'
  change x^2+x*u+u^2=(m^2+m+1)*(x+u)+(2*m*h+h+2) at hd
  have hy' : y=m*x+h := by unfold h; ring
  have hv' : v=m*u+h := by unfold h; linear_combination hm'
  let X := (model k).addX x u m
  let l := m*X+h
  have hsum : x+u+X=m^2+m+1 := by dsimp only [X,addX,model]; ring
  have hpairs : x*u+x*X+u*X= -(2*m*h+h+2) := by
    dsimp only [X,addX,model]
    linear_combination -hd
  have hprod : x*u*X=h^2+1 := by
    have hp := affine_eq p.1
    rw [hy'] at hp
    dsimp only [X,addX,model]
    linear_combination -hp-x*hd
  have hvals : y*v*l=h^3*thirdDen α := by
    calc
      y*v*l=m^3*(x*u*X)+m^2*h*(x*u+x*X+u*X)+m*h^2*(x+u+X)+h^3 := by
        rw [hy',hv']; unfold l
        ring
      _=h^3*thirdDen α := by rw [hprod,hpairs,hsum,hM,thirdDen]; ring
  have hl : l≠0 :=
    right_ne_zero_of_mul (hvals.trans_ne (mul_ne_zero (pow_ne_zero _ hh) hA))
  have hnum : x*v*l+u*y*l+X*y*v=h^3*thirdNum α γ := by
    calc
      x*v*l+u*y*l+X*y*v=3*m^2*(x*u*X)+2*m*h*(x*u+x*X+u*X)+h^2*(x+u+X) := by
        rw [hy',hv']; unfold l
        ring
      _=h^3*thirdNum α γ := by
        rw [hprod,hpairs,hsum,hM,thirdNum]
        linear_combination (h^2*(1+4*α+3*α^2))*hγh
  have ht : (-x/y)+(-u/v)+(-X/l)= -(thirdNum α γ/thirdDen α) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hy hv) hl)
    calc
      y*v*l*((-x/y)+(-u/v)+(-X/l))=-(x*v*l+u*y*l+X*y*v) := by
        field_simp [hy,hv,hl]
        ring
      _=y*v*l*(-(thirdNum α γ/thirdDen α)) := by
        rw [hnum,hvals]
        field_simp [hA]
  have hcx : c= -X/l := by
    change -(-x/y)-(-u/v)-thirdNum α γ/thirdDen α= -X/l
    linear_combination -ht
  have hcl : c*l= -X := by rw [hcx,div_mul_cancel₀ _ hl]
  have hγl : γ*l=α*X-1 := by unfold l; linear_combination X*hm+hγh
  have hws : α*c+γ= -1/l := by
    apply (eq_div_iff hl).mpr
    rw [add_mul,mul_assoc,hcl,hγl]
    ring
  have hY : (model k).addY x u y m= -l*(1-c) := by
    dsimp only [addY,negAddY,negY,model]
    change -(m*(X-x)+y)-1*X-0=_
    unfold l h
    linear_combination -hcl
  have hc' : 1-c≠0 := sub_ne_zero.mpr (Ne.symm hc)
  rw [Point.add_some hxy]
  change -1/((model k).addY x u y m)≠0 ∧
    -(X)/((model k).addY x u y m)= -c/(1-c) ∧
    -1/((model k).addY x u y m)= -(α*c+γ)/(1-c)
  rw [hY,hws]
  refine ⟨div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (neg_ne_zero.mpr hl) hc'),?_,?_⟩
  · apply (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hl) hc') hc').mpr
    linear_combination -(1-c)*hcl
  · field_simp [hl,hc']

end

end FctCubeSeven.C5.Minimal

/-!
The infinity chart gives a linear character modulo the square of
any chosen parameter in the maximal ideal.
-/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

structure Near (π : V) (P : (model k).Point) : Prop where
  finite : P=0 ∨ wParam P≠0
  coords : ∃ a d : V, tParam P=(a:k) ∧ wParam P=(d:k) ∧ π∣a ∧ π^3∣d

private theorem vanish {π a : V} (hπ : residue V π=0) (h : π∣a) :
    residue V a=0 := by
  obtain ⟨t,rfl⟩ := h
  rw [map_mul,hπ,zero_mul]

private theorem coe_eq {a b : V} (h : (a:k)=(b:k)) : a=b := V.subtype_injective h

private theorem less_power {π x : V} {m n : ℕ} (hm : m≤n) (h : π^n∣x) : π^m∣x :=
  (pow_dvd_pow π hm).trans h

private theorem less_power_one {π x : V} {n : ℕ} (h : 1≤n) (e : π^n∣x) : π∣x := by
  simpa only [pow_one] using less_power V h e

private theorem zero_near (π : V) : Near V π 0 :=
  ⟨.inl rfl,0,0,rfl,rfl,dvd_zero _,dvd_zero _⟩

private theorem neg_param {P : (model k).Point} (hP : P=0 ∨ wParam P≠0)
    (h1 : 1-tParam P≠0) :
    tParam (-P) = -(tParam P)/(1-tParam P) ∧
    wParam (-P) = -(wParam P)/(1-tParam P) := by
  cases P with
  | zero =>
    change tParam (-(0:(model k).Point))=_ ∧ wParam (-(0:(model k).Point))=_
    rw [neg_zero]
    simp [tParam,wParam]
  | some x y p =>
    have hy : y≠0 := by
      intro h
      rcases hP with e|e
      · exact Point.some_ne_zero _ e
      · apply e
        simp [wParam,h]
    have hxy : y+x≠0 := by
      intro he
      apply h1
      change 1-(-x/y)=0
      rw [show 1-(-x/y)=(y+x)/y by field_simp [hy] <;> ring,he,zero_div]
    rw [Point.neg_some]
    change -x/((model k).negY x y)= -(-x/y)/(1-(-x/y)) ∧
      -1/((model k).negY x y)= -(-1/y)/(1-(-x/y))
    rw [show (model k).negY x y= -(y+x) by dsimp only [model,negY];ring,
      show 1-(-x/y)=(y+x)/y by field_simp [hy] <;> ring]
    constructor <;> field_simp [hy,hxy] <;> ring

private theorem neg_reps {π a d : V} (hπ : residue V π=0) (P : (model k).Point)
    (hP : P=0 ∨ wParam P≠0)
    (ha : tParam P=(a:k)) (hd : wParam P=(d:k)) (haπ : π∣a) (hdπ : π^3∣d) :
    ∃ a' d' : V, tParam (-P)=(a':k) ∧ wParam (-P)=(d':k) ∧
      π∣a' ∧ π^3∣d' ∧ π^2∣a'+a := by
  have hU : IsUnit (1-a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub,map_one,vanish V hπ haπ,sub_zero]
    exact one_ne_zero
  let a' := quotient (-a) (1-a) hU
  let d' := quotient (-d) (1-a) hU
  have h : 1-tParam P≠0 := by
    rw [ha]
    have e : 1-(a:k)=V.subtype (1-a) := by simp only [map_sub,map_one,ValuationSubring.subtype_apply]
    rw [e]
    exact (hU.map V.subtype).ne_zero
  obtain ⟨ht,hw⟩ := neg_param hP h
  rw [ha] at ht hw
  rw [hd] at hw
  have ht' : (a':k)= -(a:k)/(1-(a:k)) := by
    have he := quotient_coe V (-a) (1-a) hU
    change (a':k)=V.subtype (-a)/V.subtype (1-a) at he
    simpa only [map_sub,map_neg,map_one,ValuationSubring.subtype_apply] using he
  have hw' : (d':k)= -(d:k)/(1-(a:k)) := by
    have he := quotient_coe V (-d) (1-a) hU
    change (d':k)=V.subtype (-d)/V.subtype (1-a) at he
    simpa only [map_sub,map_neg,map_one,ValuationSubring.subtype_apply] using he
  refine ⟨a',d',ht.trans ht'.symm,hw.trans hw'.symm,
    dvd_mul_of_dvd_left (dvd_neg.mpr haπ) _,
    dvd_mul_of_dvd_left (dvd_neg.mpr hdπ) _,?_⟩
  apply hU.dvd_mul_right.mp
  rw [add_mul,quotient_mul,show -a+a*(1-a)= -a^2 by ring]
  exact dvd_neg.mpr (pow_dvd_pow_of_dvd haπ 2)

private theorem near_neg {π : V} (hπ : residue V π=0) {P : (model k).Point} (h : Near V π P) :
    Near V π (-P) := by
  obtain ⟨a,d,ha,hd,haπ,hdπ⟩ := h.coords
  obtain ⟨a',d',ha',hd',ha'π,hd'π,_⟩ := neg_reps V hπ P h.finite ha hd haπ hdπ
  refine ⟨?_,a',d',ha',hd',ha'π,hd'π⟩
  rcases h.finite with h0|hn
  · exact .inl (by rw [h0,neg_zero])
  · right
    have h1 : 1-tParam P≠0 := by
      rw [ha]
      have hu : IsUnit (1-a) := by
        apply (residue_ne_zero_iff_isUnit _).mp
        rw [map_sub,map_one,vanish V hπ haπ,sub_zero]
        exact one_ne_zero
      have e : 1-(a:k)=V.subtype (1-a) := by simp only [map_sub,map_one,ValuationSubring.subtype_apply]
      rw [e]
      exact (hu.map V.subtype).ne_zero
    rw [(neg_param h.finite h1).2]
    exact div_ne_zero (neg_ne_zero.mpr hn) h1

/-- Additivity of the infinity parameter to first order. -/
theorem addition_jet {π a b d e : V} (hπ : residue V π=0) {P Q : (model k).Point}
    (hP : P=0 ∨ wParam P≠0) (hQ : Q=0 ∨ wParam Q≠0)
    (ha : tParam P=(a:k)) (hb : tParam Q=(b:k))
    (hd : wParam P=(d:k)) (he : wParam Q=(e:k))
    (haπ : π∣a) (hbπ : π∣b) (hdπ : π^3∣d) (heπ : π^3∣e) :
    (P+Q=0 ∨ wParam (P+Q)≠0) ∧ ∃ u v : V,
      tParam (P+Q)=(u:k) ∧ wParam (P+Q)=(v:k) ∧
      π∣u ∧ π^3∣v ∧ π^2∣u-a-b := by
  by_cases h0 : P=0
  · subst P
    have hza : a=0 := coe_eq V (by simpa [tParam] using ha.symm)
    subst a
    rw [zero_add]
    exact ⟨hQ,b,e,hb,he,hbπ,heπ,by simp⟩
  by_cases h0' : Q=0
  · subst Q
    have hzb : b=0 := coe_eq V (by simpa [tParam] using hb.symm)
    subst b
    rw [add_zero]
    exact ⟨hP,a,d,ha,hd,haπ,hdπ,by simp⟩
  have hpn := hP.resolve_left h0
  have hqn := hQ.resolve_left h0'
  by_cases h0s : P+Q=0
  · have hnq : Q= -P := by
      calc
        Q=(-P+P)+Q := by simp
        _=(-P)+(P+Q) := by rw [add_assoc]
        _=-P := by rw [h0s,add_zero]
    obtain ⟨b',_,hb',_,_,_,hh⟩ := neg_reps V hπ P hP ha hd haπ hdπ
    have hbQ : tParam Q=(b':k) := by rw [hnq]; exact hb'
    have heb : b=b' := coe_eq V (hb.symm.trans hbQ)
    subst b'
    refine ⟨.inl h0s,0,0,?_,?_,dvd_zero _,dvd_zero _,?_⟩
    · rw [h0s]; rfl
    · rw [h0s]; rfl
    · rw [show (0:V)-a-b= -(b+a) by ring]
      exact dvd_neg.mpr hh
  rcases P with (_|⟨x,y,p⟩)
  · exact (h0 rfl).elim
  rcases Q with (_|⟨u,v,q⟩)
  · exact (h0' rfl).elim
  have hy : y≠0 := by
    intro e
    exact hpn (by simp [wParam,e])
  have hv : v≠0 := by
    intro e
    exact hqn (by simp [wParam,e])
  have hxy : ¬(x=u ∧ y=(model k).negY u v) := fun h =>
    h0s (Point.add_of_Y_eq h.1 h.2)
  let D := chartDen a d e
  let N := chartNum a b e
  have hd₂ := less_power V (by decide : 2≤3) hdπ
  have he₂ := less_power V (by decide : 2≤3) heπ
  have he₂sq : π^2∣e^2 := by
    simpa only [pow_two] using (dvd_mul_of_dvd_left he₂ e : π^2∣e*e)
  have hN : π^2∣N := by
    refine dvd_sub (dvd_add (dvd_add (dvd_add (pow_dvd_pow_of_dvd haπ 2) ?_)
      (pow_dvd_pow_of_dvd hbπ 2)) (dvd_mul_of_dvd_right he₂ _))
      (dvd_mul_of_dvd_right he₂sq _)
    simpa only [pow_two] using mul_dvd_mul haπ hbπ
  have hD : IsUnit D := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [D,chartDen,map_sub,map_add,map_mul,map_pow,map_one,vanish V hπ haπ,
      vanish V hπ (less_power_one V (by decide : 1≤3) hdπ),
      vanish V hπ (less_power_one V (by decide : 1≤3) heπ),zero_pow (by decide : (2:ℕ)≠0),
      zero_mul,mul_zero,add_zero,sub_zero] using (one_ne_zero : (1:ResidueField V)≠0)
  let α := quotient N D hD
  let γ := d-α*a
  have hα : π^2∣α := dvd_mul_of_dvd_left hN _
  have hγ : π^3∣γ := by
    refine dvd_sub hdπ ?_
    rw [pow_succ]
    exact mul_dvd_mul hα haπ
  have ha0 : residue V α=0 := vanish V hπ (less_power_one V (by decide : 1≤2) hα)
  have hg0 : residue V γ=0 := vanish V hπ (less_power_one V (by decide : 1≤3) hγ)
  let A := thirdDen α
  let B := thirdNum α γ
  have hA : IsUnit A := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp [A,thirdDen,ha0]
  have hB : π^2∣B := dvd_sub hα (dvd_mul_of_dvd_left (less_power V (by decide : 2≤3) hγ) _)
  let s := -a-b-quotient B A hA
  have hs : π∣s := dvd_sub (dvd_sub (dvd_neg.mpr haπ) hbπ)
    (dvd_mul_of_dvd_left (less_power_one V (by decide : 1≤2) hB) _)
  have hU : IsUnit (1-s) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub,map_one,vanish V hπ hs,sub_zero]
    exact one_ne_zero
  let t₂ := quotient (-s) (1-s) hU
  let w₂ := quotient (-(α*s+γ)) (1-s) hU
  change -x/y=(a:k) at ha
  change -u/v=(b:k) at hb
  change -1/y=(d:k) at hd
  change -1/v=(e:k) at he
  have eD : (D:k)=chartDen (-x/y) (-1/y) (-1/v) := by
    rw [ha,hd,he]
    change V.subtype (chartDen a d e)=_
    simp only [chartDen,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,ValuationSubring.subtype_apply]
  have eN : (N:k)=chartNum (-x/y) (-u/v) (-1/v) := by
    rw [ha,hb,he]
    change V.subtype (chartNum a b e)=_
    simp only [chartNum,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,ValuationSubring.subtype_apply]
  have ecA : (A:k)=thirdDen (α:k) := by
    change V.subtype (thirdDen α)=_
    simp only [thirdDen,map_sub,map_mul,map_pow,map_one,map_ofNat,ValuationSubring.subtype_apply]
  have ecB : (B:k)=thirdNum (α:k) (γ:k) := by
    change V.subtype (thirdNum α γ)=_
    simp only [thirdNum,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,ValuationSubring.subtype_apply]
  have hα' : (D:k)*(α:k)=(N:k) := by
    change V.subtype D*V.subtype α=V.subtype N
    rw [mul_comm,←map_mul]
    exact congrArg V.subtype (quotient_mul N D hD)
  have hγ' : (γ:k)= -1/y-(α:k)*(-x/y) := by
    rw [ha,hd]
    change V.subtype (d-α*a)=_
    simp only [map_sub,map_mul,ValuationSubring.subtype_apply]
  have es : (s:k)= -(-x/y)-(-u/v)-thirdNum (α:k) (γ:k)/thirdDen (α:k) := by
    rw [ha,hb,←ecA,←ecB]
    change V.subtype (-a-b-quotient B A hA)=_
    rw [map_sub,map_sub,map_neg,show V.subtype (quotient B A hA)=(B:k)/(A:k) from quotient_coe V B A hA]
    rfl
  have hs1 : (s:k)≠1 := by
    intro h
    apply (hU.map V.subtype).ne_zero
    rw [map_sub,map_one,ValuationSubring.subtype_apply,h,sub_self]
  have hsum := infinity_sum p q hxy hy hv (α:k) (γ:k)
    (by rw [←eD]; exact (hD.map V.subtype).ne_zero)
    (by rwa [←eD,←eN]) hγ' (by rw [←ecA]; exact (hA.map V.subtype).ne_zero)
  have hactual := hsum (by rwa [←es])
  rw [←es] at hactual
  have eT : (t₂:k)= -(s:k)/(1-(s:k)) := by
    have he := quotient_coe V (-s) (1-s) hU
    change (t₂:k)=V.subtype (-s)/V.subtype (1-s) at he
    simpa only [map_sub,map_neg,map_one,ValuationSubring.subtype_apply] using he
  have eW : (w₂:k)= -((α:k)*(s:k)+(γ:k))/(1-(s:k)) := by
    have he := quotient_coe V (-(α*s+γ)) (1-s) hU
    change (w₂:k)=V.subtype (-(α*s+γ))/V.subtype (1-s) at he
    simpa only [map_sub,map_add,map_mul,map_neg,map_one,ValuationSubring.subtype_apply] using he
  refine ⟨.inr hactual.1,t₂,w₂,hactual.2.1.trans eT.symm,hactual.2.2.trans eW.symm,
    dvd_mul_of_dvd_left (dvd_neg.mpr hs) _,?_,?_⟩
  · refine dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_add ?_ hγ)) _
    rw [pow_succ]
    exact mul_dvd_mul hα hs
  · have hts : π^2∣t₂+s := by
      apply hU.dvd_mul_right.mp
      rw [add_mul,quotient_mul,show -s+s*(1-s)= -s^2 by ring]
      exact dvd_neg.mpr (pow_dvd_pow_of_dvd hs 2)
    have hBA : π^2∣quotient B A hA := dvd_mul_of_dvd_left hB _
    convert dvd_add hts hBA using 1
    unfold s
    ring

private theorem near_add {π : V} (hπ : residue V π=0) {P Q : (model k).Point}
    (hP : Near V π P) (hQ : Near V π Q) : Near V π (P+Q) := by
  obtain ⟨a,d,ha,hd,haπ,hdπ⟩ := hP.coords
  obtain ⟨b,e,hb,he,hbπ,heπ⟩ := hQ.coords
  obtain ⟨hn,u,v,hu,hv,huπ,hvπ,_⟩ :=
    addition_jet V hπ hP.finite hQ.finite ha hb hd he haπ hbπ hdπ heπ
  exact ⟨hn,u,v,hu,hv,huπ,hvπ⟩

def nearGroup (π : V) (hπ : residue V π=0) : AddSubgroup (model k).Point :=
  AddSubgroup.mk (AddSubmonoid.mk (AddSubsemigroup.mk {P | Near V π P} (near_add V hπ))
    (zero_near V π)) (near_neg V hπ)

abbrev JetRing (π : V) := V ⧸ Ideal.span ({π^2} : Set V)

def jetQuot (π : V) : V →+* JetRing V π := Ideal.Quotient.mk _

private def tLift {π : V} {hπ : residue V π=0}
    (P : nearGroup V π hπ) : V := Classical.choose P.property.coords

private theorem tLift_eq {π : V} {hπ : residue V π=0}
    (P : nearGroup V π hπ) {a : V} (h : tParam P.val=(a:k)) : tLift V P=a := by
  obtain ⟨d,hd,_,_,_⟩ := Classical.choose_spec P.property.coords
  exact coe_eq V (hd.symm.trans h)

/-- The first-order infinity parameter is an additive character. -/
def jetHom {π : V} (hπ : residue V π=0) : nearGroup V π hπ →+ JetRing V π where
  toFun P := jetQuot V π (tLift V P)
  map_zero' := by
    have h := tLift_eq V (0 : nearGroup V π hπ) (a:=0) rfl
    rw [h,map_zero]
  map_add' P Q := by
    obtain ⟨a,d,ha,hd,haπ,hdπ⟩ := P.property.coords
    obtain ⟨b,e,hb,he,hbπ,heπ⟩ := Q.property.coords
    obtain ⟨_,u,_,hu,_,_,_,h⟩ :=
      addition_jet V hπ P.property.finite Q.property.finite ha hb hd he haπ hbπ hdπ heπ
    have hu' : tParam (P+Q).val=(u:k) := hu
    rw [tLift_eq V (P+Q) hu',tLift_eq V P ha,tLift_eq V Q hb,←map_add]
    change Ideal.Quotient.mk _ u=Ideal.Quotient.mk _ (a+b)
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
    simpa only [sub_add_eq_sub_sub] using h

theorem jetHom_parameter {π : V} (hπ : residue V π=0)
    (P : nearGroup V π hπ) {a : V} (h : tParam P.val=(a:k)) :
    jetHom V hπ P=jetQuot V π a := by
  change jetQuot V π (tLift V P)=_
  rw [tLift_eq V P h]

/-- A nonzero multiple of the uniformizer is detected modulo the square:
multiplication by an ordinary integer kills that jet exactly when the
integer is even.  Only the forward implication is needed here. -/
theorem even_of_jet_zero [CharP (ResidueField V) 2] {π κ : V}
    (hπ : residue V π=0) (hπ' : π≠0) (hκ : IsUnit κ) (n : ℤ)
    (h : jetQuot V π ((n:V)*π*κ)=0) : (2:ℤ)∣n := by
  have hd : π^2∣(n:V)*π*κ :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he : π∣κ*(n:V) := by
    apply (mul_dvd_mul_iff_left hπ').mp
    rw [show (n:V)*π*κ=π*(κ*(n:V)) by ring,pow_two] at hd
    exact hd
  have hf := vanish V hπ he
  rw [map_mul,map_intCast] at hf
  have hn := (mul_eq_zero.mp hf).resolve_left (hκ.map (residue V)).ne_zero
  exact (CharP.intCast_eq_zero_iff (ResidueField V) 2 n).mp hn

end

end FctCubeSeven.C5.Minimal

/-!
At the special point (0, 1) in characteristic two, the integral
equation forces the x-coordinate to vanish to second order. Its
double therefore has zero first-order parameter at infinity.
-/
namespace FctCubeSeven.C5.Minimal
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

private theorem affine_transfer {x y : V} (p : (model k).Nonsingular (x:k) (y:k)) :
    y^2+x*y=x^3-x^2-2*x-1 := by
  have e := p.1
  rw [equation_iff] at e
  dsimp only [model] at e
  apply V.subtype_injective
  rw [map_add,map_pow,map_mul,map_sub,map_sub,map_sub,map_pow,map_pow,map_mul,map_ofNat,map_one]
  simp only [ValuationSubring.subtype_apply]
  linear_combination e

private theorem residue_zero {π a : V} (hπ : residue V π=0) (ha : π∣a) :
    residue V a=0 := by
  obtain ⟨b,rfl⟩ := ha
  rw [map_mul,hπ,zero_mul]

/-- No root choices or structure theorem are needed for this second-order implication. -/
theorem x_div_square {π x y : V} (hπ : residue V π=0)
    (h2 : π^2∣(2:V)) (hx : π∣x) (hy : π∣y-1)
    (p : (model k).Nonsingular (x:k) (y:k)) : π^2∣x := by
  have hyr : residue V y=1 := by
    have he := residue_zero V hπ hy
    rw [map_sub,map_one] at he
    exact sub_eq_zero.mp he
  have hyu : IsUnit y := (residue_ne_zero_iff_isUnit _).mp (hyr.trans_ne one_ne_zero)
  apply hyu.dvd_mul_right.mp
  have e := affine_transfer V p
  have hx2 : π^2∣x^2 := pow_dvd_pow_of_dvd hx 2
  have hx3 : π^2∣x^3 := by
    rw [show x^3=x^2*x from pow_succ x 2]
    exact dvd_mul_of_dvd_left hx2 _
  have hy2 : π^2∣y^2-1 := by
    rw [show y^2-1=(y-1)^2+2*(y-1) by ring]
    exact dvd_add (pow_dvd_pow_of_dvd hy 2) (dvd_mul_of_dvd_left h2 _)
  rw [show x*y=x^3-x^2-2*x-(y^2-1)-2 by linear_combination e]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_sub hx3 hx2) (dvd_mul_of_dvd_left h2 _)) hy2) h2

private theorem quo_cast (x y : V) (h : IsUnit y) :
    ((quotient x y h:V):k)=(x:k)/(y:k) := by
  apply (eq_div_iff (h.map V.subtype).ne_zero).mpr
  simpa only [map_mul,ValuationSubring.subtype_apply] using congrArg V.subtype (quotient_mul x y h)

private theorem double_formula {x y : k} (p : (model k).Nonsingular x y)
    (hn : 2*y+x≠0) {s : k} (hs : s≠0)
    (h_s : (model k).slope x x y y=s⁻¹) :
    let A := 1+s-(-1+2*x)*s^2
    let B := (1+s)*A-s^2*x+s^3*y
    B≠0 →
    tParam ((2:ℕ) • Point.some x y p)=s*A/B ∧
      wParam ((2:ℕ) • Point.some x y p)=s^3/B := by
  intro A B hB
  have hy : y≠(model k).negY x y := by
    intro e
    apply hn
    dsimp only [model,negY] at e
    linear_combination e
  let l := (model k).slope x x y y
  have ex : (model k).addX x x l=A/s^2 := by
    rw [show l=s⁻¹ from h_s]
    dsimp only [addX,model,A]
    field_simp [hs]
    ring
  have ey : (model k).addY x x y l= -B/s^3 := by
    rw [addY,negY,negAddY,ex,show l=s⁻¹ from h_s]
    dsimp only [model,B]
    field_simp [hs]
    ring
  rw [two_nsmul,Point.add_self_of_Y_ne hy]
  change -((model k).addX x x l)/((model k).addY x x y l)=s*A/B ∧
    -1/((model k).addY x x y l)=s^3/B
  rw [ex,ey]
  constructor <;> field_simp [hs,hB]

/-- Twice a point reducing to (0, 1) has no first-order term. -/
theorem double_torsion_jet {π x y : V} (hπ : residue V π=0)
    (h2 : π^2∣(2:V)) (hx : π∣x) (hy : π∣y-1)
    (p : (model k).Nonsingular (x:k) (y:k)) :
    (((2:ℕ) • Point.some (x:k) (y:k) p)=0 ∨
      wParam ((2:ℕ) • Point.some (x:k) (y:k) p)≠0) ∧
    ∃ a d : V, tParam ((2:ℕ) • Point.some (x:k) (y:k) p)=(a:k) ∧
      wParam ((2:ℕ) • Point.some (x:k) (y:k) p)=(d:k) ∧ π^2∣a ∧ π^6∣d := by
  have hxp := x_div_square V hπ h2 hx hy p
  let n : V := 3*x^2-2*x-2-y
  let m : V := 2*y+x
  have hm : π^2∣m := dvd_add (dvd_mul_of_dvd_left h2 _) hxp
  have hrx := residue_zero V hπ hx
  have h2r : (2:ResidueField V)=0 := by
    have hh := residue_zero V hπ ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans h2)
    simpa only [map_ofNat] using hh
  have hyr : residue V y=1 := by
    have he := residue_zero V hπ hy
    rw [map_sub,map_one] at he
    exact sub_eq_zero.mp he
  have hn : IsUnit n := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have h : residue V n= -1 := by
      simp only [n,map_sub,map_mul,map_pow,map_ofNat,hrx,hyr,h2r]
      ring
    rw [h]
    exact neg_ne_zero.mpr one_ne_zero
  by_cases hnz : (m:k)=0
  · have hneg : (y:k)=(model k).negY (x:k) (y:k) := by
      have he : 2*(y:k)+(x:k)=0 := by
        change V.subtype m=0 at hnz
        simpa only [m,map_add,map_mul,map_ofNat,ValuationSubring.subtype_apply] using hnz
      dsimp only [model,negY]
      linear_combination he
    rw [two_nsmul,Point.add_self_of_Y_eq hneg]
    exact ⟨.inl rfl,0,0,rfl,rfl,dvd_zero _,dvd_zero _⟩
  let s := quotient m n hn
  let A : V := 1+s-(-1+2*x)*s^2
  let B : V := (1+s)*A-s^2*x+s^3*y
  have hsp : π^2∣s := dvd_mul_of_dvd_left hm _
  have hsr := residue_zero V hπ ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans hsp)
  have hB : IsUnit B := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp [B,A,hsr]
  have es : (s:k)=(m:k)/(n:k) := quo_cast V m n hn
  have es0 : (s:k)≠0 := by rw [es]; exact div_ne_zero hnz (hn.map V.subtype).ne_zero
  have em : (m:k)=2*(y:k)+(x:k) := by
    change V.subtype (2*y+x)=_
    simp only [map_add,map_mul,map_ofNat,ValuationSubring.subtype_apply]
  have en : (n:k)=3*(x:k)^2-2*(x:k)-2-(y:k) := by
    change V.subtype (3*x^2-2*x-2-y)=_
    simp only [map_sub,map_mul,map_pow,map_ofNat,ValuationSubring.subtype_apply]
  have hS :
      (model k).slope (x:k) (x:k) (y:k) (y:k) = (s:k)⁻¹ := by
    have hne : (y:k)≠(model k).negY (x:k) (y:k) := by
      intro h
      apply hnz
      rw [em]
      dsimp only [model,negY] at h
      linear_combination h
    rw [slope_of_Y_ne rfl hne,es,inv_div,en,em]
    dsimp only [model,negY]
    congr 1 <;> ring
  have eA : (A:k)=1+(s:k)-(-1+2*(x:k))*(s:k)^2 := by
    change V.subtype (1+s-(-1+2*x)*s^2)=_
    simp only [map_sub,map_add,map_mul,map_pow,map_neg,map_one,map_ofNat,ValuationSubring.subtype_apply]
  have eB : (B:k)=(1+(s:k))*(A:k)-(s:k)^2*(x:k)+(s:k)^3*(y:k) := by
    change V.subtype ((1+s)*A-s^2*x+s^3*y)=_
    simp only [map_sub,map_add,map_mul,map_pow,map_one,ValuationSubring.subtype_apply]
  have he := double_formula p (by rwa [←em]) es0 hS
  dsimp only at he
  rw [←eA,←eB] at he
  obtain ⟨et,ew⟩ := he (hB.map V.subtype).ne_zero
  refine ⟨.inr ?_,quotient (s*A) B hB,quotient (s^3) B hB,?_,?_,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsp _) _,?_⟩
  · rw [ew]
    exact div_ne_zero (pow_ne_zero _ es0) (hB.map V.subtype).ne_zero
  · rw [et]
    have hh := quo_cast V (s*A) B hB
    change ((quotient (s*A) B hB:V):k)=V.subtype (s*A)/(B:k) at hh
    simpa only [map_mul,ValuationSubring.subtype_apply] using hh.symm
  · rw [ew]
    have hh := quo_cast V (s^3) B hB
    change ((quotient (s^3) B hB:V):k)=V.subtype (s^3)/(B:k) at hh
    simpa only [map_pow,ValuationSubring.subtype_apply] using hh.symm
  · have h6 : π^6∣s^3 := by
      rw [show (6:ℕ)=2*3 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd hsp 3
    exact dvd_mul_of_dvd_left h6 _

end
end FctCubeSeven.C5.Minimal

/-! Compare the actual group-law secants and tangents in the stronger
quotient by (π), not just the residue field. -/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

abbrev CutRing (π : V) := V ⧸ Ideal.span ({π} : Set V)
def cutQuot (π : V) : V →+* CutRing V π := Ideal.Quotient.mk _

theorem cutQuot_eq {π x y : V} : cutQuot V π x=cutQuot V π y ↔ π∣x-y := by
  rw [cutQuot,Ideal.Quotient.eq,Ideal.mem_span_singleton]

private theorem residue_cut_eq {π x y : V} (hπ : residue V π=0)
    (h : cutQuot V π x=cutQuot V π y) : residue V x=residue V y := by
  obtain ⟨w,hw⟩ := (cutQuot_eq V).mp h
  have hh := congrArg (residue V) hw
  simp only [map_sub,map_mul,hπ,zero_mul] at hh
  exact sub_eq_zero.mp hh

private theorem unit_of_cut_one {π x : V} (hπ : residue V π=0)
    (h : cutQuot V π x=1) : IsUnit x := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [residue_cut_eq V hπ (y:=1) (by simpa only [map_one] using h),map_one]
  exact one_ne_zero

private theorem quotient_cut {π x y : V} (h : IsUnit y) (hy : cutQuot V π y=1) :
    cutQuot V π (quotient x y h)=cutQuot V π x := by
  have e := congrArg (cutQuot V π) (quotient_mul x y h)
  simpa only [map_mul,hy,mul_one] using e

private def addX' {R : Type} [CommRing R] (x u l : R) := l^2+l+1-x-u
private def addY' {R : Type} [CommRing R] (x u y l : R) :=
  -y-l*(addX' x u l-x)-addX' x u l

private theorem addX'_cast (x u l : V) :
    ((addX' x u l:V):k)=(model k).addX (x:k) (u:k) (l:k) := by
  change V.subtype (l^2+l+1-x-u)=_
  simp only [map_add,map_sub,map_pow,map_one,ValuationSubring.subtype_apply,
    addX,model,one_mul]
  ring

private theorem addY'_cast (x u y l : V) :
    ((addY' x u y l:V):k)=(model k).addY (x:k) (u:k) (y:k) (l:k) := by
  change V.subtype (-y-l*(addX' x u l-x)-addX' x u l)=_
  simp only [map_add,map_sub,map_mul,map_neg,ValuationSubring.subtype_apply,
    addX'_cast V,addY,negAddY,negY,model,one_mul]
  ring

private theorem integral_sub {x y u v : V} (h : IsUnit (x-u))
    (p : (model k).Nonsingular (x:k) (y:k)) (q : (model k).Nonsingular (u:k) (v:k)) :
    let l := quotient (y+v+u) (x-u) h
    ∃ p' : (model k).Nonsingular ((addX' x u l:V):k) ((addY' x u y l:V):k),
      Point.some (x:k) (y:k) p - Point.some (u:k) (v:k) q =
        Point.some ((addX' x u l:V):k) ((addY' x u y l:V):k) p' := by
  intro l
  have hn : (x:k)-(u:k)≠0 := by
    simpa only [map_sub,ValuationSubring.subtype_apply] using (h.map V.subtype).ne_zero
  have hl : (model k).slope (x:k) (u:k) (y:k) ((model k).negY (u:k) (v:k))=(l:k) := by
    rw [slope_of_X_ne (sub_ne_zero.mp hn)]
    have e := quotient_coe V (y+v+u) (x-u) h
    change (l:k)=V.subtype (y+v+u)/(V.subtype (x-u)) at e
    simp only [map_add,map_sub,ValuationSubring.subtype_apply] at e
    rw [e,negY]
    dsimp only [model]
    congr 1
    ring
  have nq := (nonsingular_neg ..).mpr q
  have p' := nonsingular_add p nq
    (fun e => sub_ne_zero.mp hn e.1)
  rw [hl,←addX'_cast V,←addY'_cast V] at p'
  refine ⟨p',?_⟩
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne (sub_ne_zero.mp hn),Point.some.injEq,hl]
  exact ⟨(addX'_cast V _ _ _).symm,(addY'_cast V _ _ _ _).symm⟩

private theorem integral_double {x y : V} (h : IsUnit (2*y+x))
    (p : (model k).Nonsingular (x:k) (y:k)) :
    let l := quotient (3*x^2-2*x-2-y) (2*y+x) h
    ∃ p' : (model k).Nonsingular ((addX' x x l:V):k) ((addY' x x y l:V):k),
      (2:ℕ) • Point.some (x:k) (y:k) p =
        Point.some ((addX' x x l:V):k) ((addY' x x y l:V):k) p' := by
  intro l
  have hn : 2*(y:k)+(x:k)≠0 := by
    simpa only [map_add,map_mul,map_ofNat,ValuationSubring.subtype_apply] using (h.map V.subtype).ne_zero
  have hy : (y:k)≠(model k).negY (x:k) (y:k) := by
    intro e
    apply hn
    dsimp only [negY,model] at e
    linear_combination e
  have hl : (model k).slope (x:k) (x:k) (y:k) (y:k)=(l:k) := by
    rw [slope_of_Y_ne rfl hy]
    have e := quotient_coe V (3*x^2-2*x-2-y) (2*y+x) h
    change (l:k)=V.subtype (3*x^2-2*x-2-y)/(V.subtype (2*y+x)) at e
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,ValuationSubring.subtype_apply] at e
    rw [e,negY]
    dsimp only [model]
    congr 1 <;> ring
  have p' := nonsingular_add p p (fun e => hy e.2)
  rw [hl,←addX'_cast V,←addY'_cast V] at p'
  refine ⟨p',?_⟩
  rw [two_nsmul,Point.add_self_of_Y_ne hy,Point.some.injEq,hl]
  exact ⟨(addX'_cast V _ _ _).symm,(addY'_cast V _ _ _ _).symm⟩

/-- The fourth multiple of the chart change vanishes to first order in
the group, with no need for discreteness of the valuation. -/
theorem four_near {π x₀ y₀ x₃ y₃ t : V} (hπ : residue V π=0)
    (h2 : π^2∣(2:V))
    (ht : (cutQuot V π t)^2+cutQuot V π t+1=0)
    (hx₀ : cutQuot V π x₀=cutQuot V π t) (hy₀ : cutQuot V π y₀=cutQuot V π t+1)
    (hx₃ : cutQuot V π x₃=cutQuot V π t+1) (hy₃ : cutQuot V π y₃=cutQuot V π t)
    (p : (model k).Nonsingular (x₀:k) (y₀:k))
    (q : (model k).Nonsingular (x₃:k) (y₃:k)) :
    let D := Point.some (x₃:k) (y₃:k) q-Point.some (x₀:k) (y₀:k) p
    ∃ a d : V,
      ((4:ℕ) • D=0 ∨ wParam ((4:ℕ) • D)≠0) ∧
      tParam ((4:ℕ) • D)=(a:k) ∧ wParam ((4:ℕ) • D)=(d:k) ∧ π^2∣a ∧ π^6∣d := by
  intro D
  let f := cutQuot V π
  let r := f t
  change r^2+r+1=0 at ht
  have h02 : (2:CutRing V π)=0 := by
    have hp : π∣(2:V)-0 := by
      rw [sub_zero]
      exact (dvd_pow_self π (by decide : (2:ℕ)≠0)).trans h2
    have h := (cutQuot_eq V).mpr hp
    simpa only [map_ofNat,map_zero] using h
  have h01 : f (x₃-x₀)=1 := by
    change cutQuot V π (x₃-x₀)=_
    rw [map_sub,hx₃,hx₀]
    ring
  let hU := unit_of_cut_one V hπ h01
  let l := quotient (y₃+y₀+x₀) (x₃-x₀) hU
  let x := addX' x₃ x₀ l
  let y := addY' x₃ x₀ y₃ l
  obtain ⟨p',hp'⟩ := integral_sub V hU q p
  have hl : f l=r+1 := by
    change cutQuot V π (quotient _ _ hU)=_
    rw [quotient_cut V hU h01,map_add,map_add,hy₃,hy₀,hx₀]
    change r+(r+1)+r=r+1
    linear_combination r*h02
  have hx : f x=1 := by
    change f (l^2+l+1-x₃-x₀)=_
    rw [map_sub,map_sub,map_add,map_add,map_pow,map_one,hl]
    change (r+1)^2+(r+1)+1-cutQuot V π x₃-cutQuot V π x₀=_
    rw [hx₃,hx₀]
    change (r+1)^2+(r+1)+1-(r+1)-r=1
    linear_combination ht
  have hy : f y=r := by
    change f (-y₃-l*(x-x₃)-x)=_
    rw [map_sub,map_sub,map_neg,map_mul,map_sub,hl,hx]
    change -cutQuot V π y₃-(r+1)*(1-cutQuot V π x₃)-1=_
    rw [hy₃,hx₃]
    change -r-(r+1)*(1-(r+1))-1=r
    linear_combination ht-(r+1)*h02
  have h1 : f (2*y+x)=1 := by rw [map_add,map_mul,map_ofNat,h02,hx,zero_mul,zero_add]
  let hU1 := unit_of_cut_one V hπ h1
  let l' := quotient (3*x^2-2*x-2-y) (2*y+x) hU1
  let x' := addX' x x l'
  let y' := addY' x x y l'
  obtain ⟨p'',hp''⟩ := integral_double V hU1 p'
  have hl' : f l'=r+1 := by
    change cutQuot V π (quotient _ _ hU1)=_
    rw [quotient_cut V hU1 h1]
    change f (3*x^2-2*x-2-y)=_
    simp only [map_sub,map_mul,map_pow,map_ofNat,hx,hy]
    linear_combination -(r+1)*h02
  have hx' : f x'=0 := by
    change f (l'^2+l'+1-x-x)=_
    rw [map_sub,map_sub,map_add,map_add,map_pow,map_one,hl',hx]
    linear_combination ht+r*h02
  have hy' : f y'=1 := by
    change f (-y-l'*(x'-x)-x')=_
    rw [map_sub,map_sub,map_neg,map_mul,map_sub,hl',hx',hx,hy]
    ring
  have hxπ : π∣x' := by
    have hf : cutQuot V π x'=cutQuot V π 0 := by rw [map_zero]; exact hx'
    simpa only [sub_zero] using (cutQuot_eq V).mp hf
  have hyπ : π∣y'-1 := by
    apply (cutQuot_eq V).mp
    rw [map_one]
    exact hy'
  have eq₂ : (2:ℕ) • D=Point.some (x':k) (y':k) p'' := by
    change (2:ℕ) • (Point.some (x₃:k) (y₃:k) q-Point.some (x₀:k) (y₀:k) p)=_
    rw [hp']; exact hp''
  obtain ⟨h,a,d,ha,hd,hap,hdp⟩ := double_torsion_jet V hπ h2 hxπ hyπ p''
  rw [show (4:ℕ)=2*2 by decide,mul_nsmul,eq₂]
  exact ⟨a,d,h,ha,hd,hap,hdp⟩

end
end FctCubeSeven.C5.Minimal

/-! The two equal nonzero first-order differences detect the sum of
their integer coefficients in a genuine elliptic group relation. -/
namespace FctCubeSeven.C5.Minimal

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

private theorem jet_eq {π x y : V} :
    jetQuot V π x=jetQuot V π y ↔ π^2∣x-y := by
  rw [jetQuot,Ideal.Quotient.eq,Ideal.mem_span_singleton]

private theorem weak_dvd {π x : V} (h : π^2∣x) : π∣x :=
  (dvd_pow_self π (by decide : (2:ℕ)≠0)).trans h

/-- Translate a jet in the affine x-coordinate into the actual near-origin character. -/
theorem difference_in_near {π x y u v κ : V} (hπ : residue V π=0)
    (h2 : π^2∣(2:V)) (hU : IsUnit u) (hy : π∣y-v)
    (hx : π^2∣x-u-π*κ)
    (p : (model k).Nonsingular (x:k) (y:k))
    (q : (model k).Nonsingular (u:k) (v:k)) :
    ∃ P : nearGroup V π hπ,
      P.val=Point.some (x:k) (y:k) p-Point.some (u:k) (v:k) q ∧
      jetHom V hπ P=jetQuot V π (π*quotient κ u hU) := by
  let H := y+v+u
  have hδ : π∣H-u := by
    rw [show H-u=(y-v)+2*v by dsimp [H];ring]
    exact dvd_add hy (dvd_mul_of_dvd_left (weak_dvd V h2) _)
  have hr : residue V H=residue V u := by
    obtain ⟨w,hw⟩ := hδ
    have he := congrArg (residue V) hw
    simp only [map_sub,map_mul,hπ,zero_mul] at he
    exact sub_eq_zero.mp he
  have hH : IsUnit H := (residue_ne_zero_iff_isUnit _).mp
    (hr.trans_ne (hU.map (residue V)).ne_zero)
  have h1 : π∣x-u := by
    rw [show x-u=(x-u-π*κ)+π*κ by ring]
    exact dvd_add (weak_dvd V hx) (dvd_mul_right _ _)
  let s := quotient (x-u) H hH
  let κ' := quotient κ u hU
  obtain ⟨hn,a,d,ha,hd,hap,hdp,hs⟩ := difference_jet V hπ h1 hH p q
  let P : nearGroup V π hπ := ⟨_,hn,a,d,ha,hd,hap,hdp⟩
  refine ⟨P,rfl,?_⟩
  rw [jetHom_parameter V hπ P ha,jet_eq V]
  have h_s : π^2∣s-π*κ' := by
    apply hH.dvd_mul_right.mp
    apply hU.dvd_mul_right.mp
    rw [show (s-π*κ')*H*u=(x-u-π*κ)*u-π*κ*(H-u) by
      linear_combination u*(quotient_mul (x-u) H hH)-
        (π*H)*(quotient_mul κ u hU)]
    refine dvd_sub (dvd_mul_of_dvd_left hx _) ?_
    rw [show π*κ*(H-u)=(π*(H-u))*κ by ring,pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl hδ) _
  rw [show a-π*κ'=(a-s)+(s-π*κ') by ring]
  exact dvd_add hs h_s

theorem fourth_zero {π : V} (hπ : residue V π=0)
    {D : (model k).Point} {a d : V}
    (h : (4:ℕ) • D=0 ∨ wParam ((4:ℕ) • D)≠0)
    (ha : tParam ((4:ℕ) • D)=(a:k)) (hd : wParam ((4:ℕ) • D)=(d:k))
    (hpa : π^2∣a) (hpd : π^6∣d) :
    ∃ P : nearGroup V π hπ, P.val=(4:ℤ) • D ∧ jetHom V hπ P=0 := by
  let P : nearGroup V π hπ := ⟨(4:ℕ) • D,h,a,d,ha,hd,weak_dvd V hpa,
    (pow_dvd_pow π (by decide : (3:ℕ)≤6)).trans hpd⟩
  refine ⟨P,?_ , ?_⟩
  · change (4:ℕ) • D=(4:ℤ) • D
    exact (natCast_zsmul D 4).symm
  · rw [jetHom_parameter V hπ P ha,←map_zero (jetQuot V π),jet_eq V,sub_zero]
    exact hpa

theorem quotient_isUnit {κ u : V} (hκ : IsUnit κ) (hU : IsUnit u) :
    IsUnit (quotient κ u hU) := by
  unfold quotient
  exact hκ.mul (Units.isUnit _)

/-- Apply the actual first jet to the signed relation after removing the
fourth mark using its divisibility by four. -/
theorem relation_jet_even [CharP (ResidueField V) 2]
    {π κ : V} (hπ : residue V π=0) (hπ' : π≠0) (hκ : IsUnit κ)
    (P A B E : nearGroup V π hπ) (D : (model k).Point)
    (hP : jetHom V hπ P=0)
    (hA : jetHom V hπ A=jetQuot V π (π*κ))
    (hB : jetHom V hπ B=jetQuot V π (π*κ))
    (hE : jetHom V hπ E=0) (hED : E.val=(4:ℤ) • D)
    {m a b c : ℤ} (hc : (4:ℤ)∣c)
    (h : m • P.val+a • A.val+b • B.val+c • D=0) : (2:ℤ)∣a+b := by
  obtain ⟨j,rfl⟩ := hc
  have hs : m • P+a • A+b • B+j • E=0 := by
    apply Subtype.ext
    change m • P.val+a • A.val+b • B.val+j • E.val=0
    rw [hED,smul_smul,mul_comm j]
    exact h
  have hh := congrArg (jetHom V hπ) hs
  simp only [map_add,map_zsmul,map_zero,hP,hA,hB,hE,zsmul_zero,zero_add,add_zero] at hh
  have hJ : jetQuot V π ((a+b) • (π*κ))=0 := by
    rwa [map_zsmul,add_zsmul]
  apply even_of_jet_zero V hπ hπ' hκ (a+b)
  simpa only [zsmul_eq_mul,mul_assoc] using hJ

end
end FctCubeSeven.C5.Minimal

end JoinFiveDyadicKit

section JoinFiveProjection

/-!
Specialization of the actual elliptic period at two.  One pair of
period labels works for every point in the chosen local chart.
-/
namespace FctCubeSeven.C5.First

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Octic.Flex Matrix KleinTensor
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] (V : ValuationSubring k)

private theorem normalized_coordinates {a s y z : k} (ha : a^7 = 1)
    (hs : s ≠ 0) (hyz : y*z ≠ 0) :
    let b := a*s
    let c := a^4*(y*s)
    let d := a^2*(z*s)
    b*c*d = s^3*(y*z) ∧
      Minimal.toX (Cyclic.X b c d) = topX a y z / (y*z) ∧
      Minimal.toY (Cyclic.X b c d) (Cyclic.Y b c d) = topY a y z / (y*z) := by
  intro b c d
  obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp hyz
  have h : b*c*d=s^3*(y*z) := by
    change a*s*(a^4*(y*s))*(a^2*(z*s))=s^3*(y*z)
    linear_combination (s^3*y*z)*ha
  have hu : Cyclic.U b c d = s^3*(lead a y z+y*z) := by
    dsimp only [b,c,d,Cyclic.U,lead]
    linear_combination (s^3*(a^3*y^2*z+y*z))*ha
  have hv : Cyclic.V b c d = s^3*trail a y z := by
    dsimp only [b,c,d,Cyclic.V,trail]
    linear_combination (s^3*(a^2*y^2+a*y*z^2))*ha
  refine ⟨h, ?_, ?_⟩
  · rw [Minimal.toX,Cyclic.X,hu,h,topX]
    field_simp [hs,hy,hz] <;> ring
  · rw [Minimal.toY,Cyclic.X,Cyclic.Y,Cyclic.W,hu,hv,h,topY]
    field_simp [hs,hy,hz] <;> linear_combination 16*h

private theorem local_coordinates (a : V) (q : Screen V) (hu : IsUnit (q.y*q.z)) :
    ∃ x y : V, Coord a q x y :=
  ⟨fraction (topX a q.y q.z) (q.y*q.z) hu,
    fraction (topY a q.y q.z) (q.y*q.z) hu,
    fraction_mul _ _ _, fraction_mul _ _ _⟩

/-- A normalized screen gives integral affine coordinates on the minimal quotient. -/
theorem projected_coordinates
    {a : V} (ha : IsPrimitiveRoot (a:k) 7) {q : Screen V} {v : Fin 3 → k}
    (hm : Matches V q v) (hu : IsUnit (q.y*q.z)) (hv : Cyclic.Family.Clean v) :
    ∃ x y : V, ∃ p : (Minimal.model k).Nonsingular (x:k) (y:k),
      Coord a q x y ∧
      Minimal.hom (Cyclic.Family.value (diagonalM (a:k) *ᵥ v)) =
        Point.some (x:k) (y:k) p := by
  obtain ⟨x,y,hxy⟩ := local_coordinates V a q hu
  let w := diagonalM (a:k) *ᵥ v
  have hw : Cyclic.Family.Clean w := by
    have h := Cyclic.Family.word_ok ha hv [.d]
    simpa only [TripleTrace.mat,TripleTrace.gen,mul_one,show (1 : ZMod 7).val=1 by decide,
      pow_one] using h
  have huv : (q.y:k)*(q.z:k) ≠ 0 := by
    have h := (hu.map V.subtype).ne_zero
    simpa only [map_mul,ValuationSubring.subtype_apply] using h
  have h₀ : w 0=(a:k)*v 0 := by simp [w,diagonal_vec]
  have h₁ : w 1=(a:k)^4*((q.y:k)*v 0) := by
    change (diagonalM (a:k) *ᵥ v) 1 = _
    rw [diagonal_vec]
    simp [hm.2.1]
  have h₂ : w 2=(a:k)^2*((q.z:k)*v 0) := by
    change (diagonalM (a:k) *ᵥ v) 2 = _
    rw [diagonal_vec]
    simp [hm.2.2]
  have he := normalized_coordinates ha.pow_eq_one hm.1 huv
  dsimp only at he
  rw [←h₀,←h₁,←h₂] at he
  have hp : w 0*w 1*w 2 ≠ 0 := by
    rw [he.1]
    exact mul_ne_zero (pow_ne_zero _ hm.1) huv
  have ex : Minimal.toX (Cyclic.X (w 0) (w 1) (w 2)) = (x:k) := by
    rw [he.2.1,div_eq_iff huv]
    simpa only [Coord,topX,lead,map_sub,map_add,map_mul,map_pow,ValuationSubring.subtype_apply]
      using (congrArg V.subtype hxy.1).symm
  have ey : Minimal.toY (Cyclic.X (w 0) (w 1) (w 2)) (Cyclic.Y (w 0) (w 1) (w 2)) = (y:k) := by
    rw [he.2.2,div_eq_iff huv]
    simpa only [Coord,topY,lead,trail,map_sub,map_add,map_mul,map_pow,ValuationSubring.subtype_apply]
      using (congrArg V.subtype hxy.2).symm
  have hk : FctCubeSeven.Octic.klein (w 0) (w 1) (w 2) = 0 := hw
  have hfin : (Minimal.short k).Nonsingular (Cyclic.X (w 0) (w 1) (w 2))
      (Cyclic.Y (w 0) (w 1) (w 2)) := Cyclic.finite_lift hk hp
  have hmin : (Minimal.model k).Nonsingular (x:k) (y:k) := by
    rw [←ex,←ey]
    exact Minimal.nonsingular hfin
  refine ⟨x,y,hmin,hxy,?_⟩
  change Minimal.hom (Cyclic.Family.value w) = _
  have hvalue : Cyclic.Family.value w =
      (Point.some _ _ hfin : (Cyclic.E k).Point) :=
    (Cyclic.Family.value_eq hw).trans (Cyclic.image_finite hk hp)
  calc
    _ = Minimal.hom (Point.some _ _ hfin) :=
      congrArg (fun p : (Cyclic.E k).Point => Minimal.hom p) hvalue
    _ = Point.some _ _ (Minimal.nonsingular hfin) := Minimal.hom_some hfin
    _ = _ := by rw [Point.some.injEq]; exact ⟨ex,ey⟩

private theorem cut_same {t d : V} {q r : Screen V} (h : Diff t d q r) :
    cut t q.y=cut t r.y ∧ cut t q.z=cut t r.z := by
  have f : ∀ a b : V, pi t^2∣a-b-pi t*d → cut t a=cut t b := by
    intro a b h'
    have he : cut t a=cut t (b+pi t*d) :=
      cut_eq.mpr ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans (by
        simpa only [sub_add_eq_sub_sub] using h'))
    simpa only [map_add,map_mul,cut_pi,zero_mul,add_zero] using he
  exact ⟨f _ _ h.1,f _ _ h.2⟩

theorem Diff.small {t d : V} {q r : Screen V} (h : Diff t d q r) (hr : Small t r) :
    Small t q := ⟨(cut_same V h).1.trans hr.1,(cut_same V h).2.trans hr.2⟩

theorem Diff.big {t d : V} {q r : Screen V} (h : Diff t d q r) (hr : Big t r) :
    Big t q := ⟨(cut_same V h).1.trans hr.1,(cut_same V h).2.trans hr.2⟩

variable [CharP (ResidueField V) 2]

private theorem seven_ne_zero : (7 : ResidueField V) ≠ 0 := by
  have h : (7:ResidueField V)=1 := by linear_combination 3*residue_two V
  rw [h]
  exact one_ne_zero

private theorem res_cut {t a b : V} (ht : Octic.Rel t) (h : cut t a=cut t b) :
    residue V a=residue V b :=
  res_congr V (res_pi V ht) (cut_eq.mp h)

variable [IsAlgClosed k]

/-- The actual good reduction homomorphism after the change of Weierstrass variables. -/
def dyadicProjection : (Cyclic.E k).Point →+ (Good.minimal (ResidueField V)).Point :=
  (Good.red2 (residue V) residue_surjective (seven_ne_zero V)).comp Minimal.hom

theorem dyadic_some {x y : V} (p : (Good.minimal k).Nonsingular (x:k) (y:k))
    (P : (Cyclic.E k).Point) (h : Minimal.hom P=Point.some (x:k) (y:k) p) :
    ∃ q, dyadicProjection V P = Point.some (residue V x) (residue V y) q := by
  let A := Good.minimal_good (residue V) (seven_ne_zero V)
  have hx : Good.Maps (residue V) (x:k) (residue V x) := ⟨x,rfl,rfl⟩
  have hy : Good.Maps (residue V) (y:k) (residue V y) := ⟨y,rfl,rfl⟩
  let q := A.equation p.1 hx hy
  refine ⟨q,?_⟩
  change Good.red2 (residue V) residue_surjective (seven_ne_zero V) (Minimal.hom P)=_
  rw [h]
  exact A.hom_some residue_surjective (Good.minimal_smooth (by norm_num)) p hx hy q

theorem small_image {t : V} (g : Configuration V t) {q : Screen V}
    {v : Fin 3 → k} (hm : Matches V q v) (hs : Small t q) (hv : Cyclic.Family.Clean v) :
    ∃ p, dyadicProjection V (Cyclic.Family.value (diagonalM (g.ζ:k) *ᵥ v)) =
      Point.some (residue V t) (residue V t+1) p := by
  obtain ⟨x,y,p,hq,he⟩ :=
    projected_coordinates V g.primitive hm (pair_unit V g.layer.rel (.inl hs)) hv
  obtain ⟨hx,hy,_⟩ := small_coord hs hq (cut_two g.layer.rel (g.layer.etaUnit V))
    (g.cut_seven V)
  have hx' := res_cut V g.layer.rel hx
  have hy0 : cut t y=cut t (t+1) := by simpa only [map_add,map_one] using hy
  have hy' : residue V y=residue V t+1 := by
    simpa only [map_add,map_one] using res_cut V g.layer.rel hy0
  obtain ⟨h,hh⟩ := dyadic_some V p _ he
  have h' : (Good.minimal (ResidueField V)).Nonsingular (residue V t) (residue V t+1) := by
    simpa only [hx',hy'] using h
  refine ⟨h',hh.trans ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx',hy'⟩

theorem big_image {t : V} (g : Configuration V t) {q : Screen V}
    {v : Fin 3 → k} (hm : Matches V q v) (hs : Big t q) (hv : Cyclic.Family.Clean v) :
    ∃ p, dyadicProjection V (Cyclic.Family.value (diagonalM (g.ζ:k) *ᵥ v)) =
      Point.some (residue V t+1) (residue V t) p := by
  obtain ⟨x,y,p,hq,he⟩ :=
    projected_coordinates V g.primitive hm (pair_unit V g.layer.rel (.inr hs)) hv
  obtain ⟨hx,hy⟩ := big_coord hs hq (cut_two g.layer.rel (g.layer.etaUnit V))
    (g.cut_seven V)
  have hx0 : cut t x=cut t (t+1) := by simpa only [map_add,map_one] using hx
  have hx' : residue V x=residue V t+1 := by
    simpa only [map_add,map_one] using res_cut V g.layer.rel hx0
  have hy' := res_cut V g.layer.rel hy
  obtain ⟨h,hh⟩ := dyadic_some V p _ he
  have h' : (Good.minimal (ResidueField V)).Nonsingular (residue V t+1) (residue V t) := by
    simpa only [hx',hy'] using h
  refine ⟨h',hh.trans ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx',hy'⟩

end

section
open FctCubeSeven.Octic FctCubeSeven.Octic.Pull TripleTrace Cyclic Cyclic.Family
open FctCubeSeven.C5.Realization

variable {k : Type} [Field k] [CharZero k]
    {V : ValuationSubring k} [CharP (ResidueField V) 2] {t : V}

/-- Use the same labels on the globally chosen frame for every local screen. -/
theorem Configuration.transport (g : Configuration V t)
    {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hv : Above (N *ᵥ incl record5.anchor) (97336/81:k)) :
    ∃ i l : Idx, ∀ q : V0, Two.F (q 0) (q 1) (q 2)=0 →
      projection ζ (N *ᵥ incl q) i l =
        value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q)) := by
  obtain ⟨n,hn,hcp,he⟩ := hz.isPrimitiveRoot_iff.mp g.primitive
  let r : ZMod 7 := n
  have hrn : r.val=n := ZMod.val_natCast_of_lt hn
  have hr : r≠0 := by
    intro h
    have h0 : n=0 := hrn.symm.trans (by rw [h,ZMod.val_zero])
    apply g.primitive.ne_one (by decide)
    rw [←he,h0,pow_zero]
  have hpow : ζ^r.val=(g.ζ:k) := by rw [hrn,he]
  have hg : Above (g.N *ᵥ incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above g.model
  obtain ⟨a,d,hd,hm⟩ :=
    Cyclic.Passport.transport_word g.primitive hN (g.model.compatible record5_base.1)
      g.model.unit record5.anchor hv hg
  let w : Word := .d::a
  let b := changeWord r w
  refine ⟨act b none, act b (some 0),?_⟩
  intro q hq
  have hc : Clean (N *ᵥ incl q) := by
    have h := hN q
    have hq' : fi 4 q=0 := by
      unfold fi
      rwa [← Two.original]
    rw [hq',Rat.cast_zero,one_mul] at h
    exact h.symm
  have hword : Clean (TripleTrace.mat (g.ζ:k) w *ᵥ (N *ᵥ incl q)) := word_ok g.primitive hc w
  rw [recorded hz hv hc b, show b=changeWord r w from rfl,change_mat ζ hz r hr,hpow]
  have heq : diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q) =
      d • (TripleTrace.mat (g.ζ:k) w *ᵥ (N *ᵥ incl q)) := by
    rw [hm,smul_mulVec,←mulVec_mulVec,mulVec_smul,show w=.d::a from rfl,TripleTrace.mat,TripleTrace.gen,
      show (1:ZMod 7).val=1 by decide,pow_one,←mulVec_mulVec]
  rw [heq,rescale hword hd]

end

end FctCubeSeven.C5.First

end JoinFiveProjection

section JoinFiveParity

/-! The characteristic-two specialization of the five marked points. -/
namespace FctCubeSeven.C5

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Matrix
open FctCubeSeven.Octic.Flex FctCubeSeven.Octic.Pull FctCubeSeven.Octic
open Realization KleinTensor
open Cyclic Cyclic.Family Cyclic.Special TripleTrace KleinDiv.Fibre
open scoped Classical

noncomputable section

def origin : V0 := ![1,0,0]
def markA : V0 := ![0,1,0]
def markB : V0 := ![0,0,1]
def markC : V0 := ![1,1,1]
def intPoint (x y z : ℤ) : V0 := ![(x:ℚ),(y:ℚ),(z:ℚ)]

theorem five_mark (q : V0) (hq : q=origin ∨ q=markA ∨ q=markB ∨ q=markC) :
    Two.F (q 0) (q 1) (q 2)=0 ∧ q≠0 := by
  rcases hq with rfl|rfl|rfl|rfl <;> constructor
  · norm_num [origin,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 0
    norm_num [origin] at e
  · norm_num [markA,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 1
    norm_num [markA] at e
  · norm_num [markB,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 2
    norm_num [markB] at e
  · norm_num [markC,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 0
    norm_num [markC] at e

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

private theorem incl_vec (a b c : ℚ) :
    (incl (![a,b,c] : V0) : Fin 3→k) = ![(a:k),(b:k),(c:k)] := by
  funext i; fin_cases i <;> rfl

private theorem clean_of {N : M k} (hN : Compatible 4 N 1) (q : V0)
    (hq : Two.F (q 0) (q 1) (q 2)=0) : Clean (N *ᵥ incl q) := by
  have h := hN q
  have he : fi 4 q=0 := by unfold fi; rwa [← Two.original]
  rw [he,Rat.cast_zero,one_mul] at h
  exact h.symm

private theorem configuration_exists (V : ValuationSubring k) [CharP (ResidueField V) 2] :
    ∃ t : V, Nonempty (First.Configuration V t) := by
  have hd : 0 < (C5.Octic.poly k).natDegree := by rw [C5.Octic.degree]; decide
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero k (C5.Octic.poly k)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
  obtain ⟨t,_,ht⟩ := First.root_in_ring V ((C5.Octic.poly_root (R:=k) a).mp ha)
  exact ⟨t,First.configuration V t ht⟩

/-- The common period relation forces the fourth coefficient modulo four
after adding the first coefficient if the point reduces in the other chart. -/
theorem five_residue_divides {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    (4:ℤ) ∣ (if (y:ZMod 2)=0 then c else m+c) := by
  obtain ⟨V,hV⟩ := Good.over_prime k 2 Nat.prime_two
  letI := hV
  obtain ⟨t,⟨g⟩⟩ := configuration_exists V
  have hNg := g.model.compatible record5_base.1
  obtain ⟨i,l,hl⟩ := g.transport hz hN hb
  let f (q : V0) := First.dyadicProjection V (projection ζ (N *ᵥ incl q) i l)
  have hf (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) :
      f q = First.dyadicProjection V (value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q))) :=
    congrArg (First.dyadicProjection V) (hl q h)
  have h0 := (five_mark origin (.inl rfl)).1
  have hA := (five_mark markA (.inr (.inl rfl))).1
  have hB := (five_mark markB (.inr (.inr (.inl rfl)))).1
  have hC := (five_mark markC (.inr (.inr (.inr rfl)))).1
  have hp : Two.F ((intPoint x y z) 0) ((intPoint x y z) 1) ((intPoint x y z) 2)=0 := by
    change Two.F (x:ℚ) (y:ℚ) (z:ℚ) = 0
    rwa [Two.original]
  have hm₀ : First.Matches V g.Q0 (g.N *ᵥ incl origin) := by
    simpa only [origin,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat0
  have hm₁ : First.Matches V g.Q1 (g.N *ᵥ incl markA) := by
    simpa only [markA,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat1
  have hm₂ : First.Matches V g.Q2 (g.N *ᵥ incl markB) := by
    simpa only [markB,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat2
  have hm₃ : First.Matches V g.Q3 (g.N *ᵥ incl markC) := by
    simpa only [markC,incl_vec,Rat.cast_one] using g.mat3
  obtain ⟨p0,e0⟩ := First.small_image V g hm₀ g.small0 (clean_of hNg origin h0)
  obtain ⟨pA,eA⟩ := First.small_image V g hm₁ g.small1 (clean_of hNg markA hA)
  obtain ⟨pB,eB⟩ := First.small_image V g hm₂ g.small2 (clean_of hNg markB hB)
  obtain ⟨pC,eC⟩ := First.big_image V g hm₃ g.big (clean_of hNg markC hC)
  let P := Point.some (residue V t) (residue V t+1) p0
  let Q := Point.some (residue V t+1) (residue V t) pC
  have hf₀ : f origin=P := (hf origin h0).trans e0
  have hfA : f markA=P := (hf markA hA).trans eA
  have hfB : f markB=P := (hf markB hB).trans eB
  have hfC : f markC=Q := (hf markC hC).trans eC
  have ht : (residue V t)^2+residue V t+1=0 := by
    simpa only [First.pi,map_pow,map_add,map_one] using First.res_pi V g.layer.rel
  have hd : addOrderOf (Q-P)=4 := Minimal.order_four ht p0 pC
  have hrel : m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
      b • (f markB-f origin)+c • (f markC-f origin)=0 := by
    have H := congrFun (congrFun hr i) l
    have he : total (fun q : V0 => projection ζ (N *ᵥ incl q) i l)
        (marks origin (intPoint x y z) markA markB markC m a b c)=0 := by
      simpa only [periods,total_push,Pi.zero_apply] using H
    have hw := congrArg (First.dyadicProjection V) he
    rw [map_zero,total_map] at hw
    change signedSum ((marks origin (intPoint x y z) markA markB markC m a b c).map
      (fun u => (f u.1,u.2)))=0 at hw
    rwa [marks_sum] at hw
  obtain ⟨v,hv,hc⟩ := g.close x y z hX hYZ
  have hm : First.Matches V v (g.N *ᵥ incl (intPoint x y z)) := by
    simpa only [intPoint,incl_vec,Rat.cast_intCast] using hv
  simp only [hf₀,hfA,hfB,hfC,sub_self,zsmul_zero,add_zero] at hrel
  have hdiv : ∀ j : ℤ, j • (Q-P)=0 → (4:ℤ)∣j := by
    intro j hj
    have he := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hj
    rwa [hd] at he
  by_cases hy : (y:ZMod 2)=0
  · have hc' : First.Diff t 0 v g.Q0 := by simpa only [ite_eq_left hy] using hc
    obtain ⟨_,ex⟩ :=
      First.small_image V g hm (hc'.small V g.small0) (clean_of hNg _ hp)
    have hfp : f (intPoint x y z)=P := (hf _ hp).trans ex
    rw [hfp,sub_self,zsmul_zero,zero_add] at hrel
    rw [ite_eq_left hy]
    exact hdiv c hrel
  · have hc' : First.Diff t 0 v g.Q3 := by simpa only [ite_eq_right hy] using hc
    obtain ⟨_,ex⟩ :=
      First.big_image V g hm (hc'.big V g.big) (clean_of hNg _ hp)
    have hfp : f (intPoint x y z)=Q := (hf _ hp).trans ex
    rw [hfp,←add_zsmul] at hrel
    rw [ite_eq_right hy]
    exact hdiv (m+c) hrel


private theorem mark_hom {J : Type} [AddCommGroup J] {ζ : k} (N : M k)
    {x y z m a b c : ℤ} (i l : Idx) (e : (Cyclic.E k).Point →+ J)
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    let f (q : V0) := e (projection ζ (N *ᵥ incl q) i l)
    m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
      b • (f markB-f origin)+c • (f markC-f origin)=0 := by
  dsimp only
  have hp := congrFun (congrFun hr i) l
  change total (fun P => projection ζ P i l)
    (push (fun q => N *ᵥ incl q) (marks origin (intPoint x y z) markA markB markC m a b c))=0 at hp
  rw [total_push] at hp
  change signedSum ((marks origin (intPoint x y z) markA markB markC m a b c).map
    (fun p => (projection ζ (N *ᵥ incl p.1) i l,p.2)))=0 at hp
  have hs := marks_sum (fun q : V0 => projection ζ (N *ᵥ incl q) i l)
    origin (intPoint x y z) markA markB markC m a b c
  simpa only [map_zero,map_add,map_sub,map_zsmul] using congrArg e (hs.symm.trans hp)

private theorem cut_unit (V : ValuationSubring k) {t u v : V}
    (hπ : residue V (First.pi t)=0) (hu : First.cut t u=First.cut t v) (hv : IsUnit v) :
    IsUnit u := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [First.res_congr V hπ (First.cut_eq.mp hu)]
  exact (hv.map (residue V)).ne_zero

private theorem near_without_jet (V : ValuationSubring k) {π x y u v : V}
    (hp : residue V π=0) (h2 : π^2∣(2:V)) (hU : IsUnit u)
    (hx : π^2∣x-u) (hy : π^2∣y-v) (p : (Minimal.model k).Nonsingular (x:k) (y:k))
    (q : (Minimal.model k).Nonsingular (u:k) (v:k)) :
    ∃ P : Minimal.nearGroup V π hp,
      P.val=Point.some (x:k) (y:k) p-Point.some (u:k) (v:k) q ∧
      Minimal.jetHom V hp P=0 := by
  have hy' : π∣y-v := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans hy
  have hx' : π^2∣x-u-π*(0:V) := by simpa only [mul_zero,sub_zero] using hx
  obtain ⟨P,hP,hpP⟩ := Minimal.difference_in_near V hp h2 hU hy' hx' p q
  exact ⟨P,hP,by simpa [Minimal.quotient] using hpP⟩

set_option maxHeartbeats 5000000 in
/-- The two tangents of the fifth curve supply the common nonzero jet
for A and B, so the actual period relation has even sum a+b. -/
theorem five_jet_divides {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) : (2:ℤ)∣a+b := by
  have hc := five_residue_divides hz hN hb hq hX hYZ hr
  obtain ⟨V,hV⟩ := Good.over_prime k 2 Nat.prime_two
  letI := hV
  obtain ⟨t,⟨g⟩⟩ := configuration_exists V
  let π := First.pi t
  let κ := g.kappa V
  have hπ : residue V π=0 := First.res_pi V g.layer.rel
  have hπ' : π≠0 := First.pi_ne V g.layer.rel
  have h2 : π^2∣(2:V) := by
    apply (g.layer.etaUnit V).dvd_mul_right.mp
    rw [←First.ram g.layer.rel]
    exact pow_dvd_pow _ (by decide : (2:ℕ)≤4)
  have hT : IsUnit t := (residue_ne_zero_iff_isUnit _).mp (First.res_nonzero V hπ)
  have hT' : IsUnit (t+1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add,map_one,add_comm,First.sum_eq V hπ]
    exact pow_ne_zero _ (First.res_nonzero V hπ)
  have ht : First.cut t t^2+First.cut t t+1=0 := by
    simpa only [First.pi,map_add,map_pow,map_one] using First.cut_pi t
  have ht2 := First.cut_two g.layer.rel (g.layer.etaUnit V)
  have h7 := g.cut_seven V
  have hNg := g.model.compatible record5_base.1
  obtain ⟨i,l,hl⟩ := g.transport hz hN hb
  let f (q : V0) := Minimal.hom (projection ζ (N *ᵥ incl q) i l)
  have hf (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) :
      f q=Minimal.hom (value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q))) := congrArg Minimal.hom (hl q h)
  have local_project (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) (s : First.Screen V)
      (hm : First.Matches V s (g.N *ᵥ incl q)) (hs : First.Small t s ∨ First.Big t s) :
      ∃ u v : V, ∃ p : (Minimal.model k).Nonsingular (u:k) (v:k),
        First.Coord g.ζ s u v ∧ f q=Point.some (u:k) (v:k) p := by
    obtain ⟨u,v,p,hxy,e⟩ := First.projected_coordinates V g.primitive hm
      (First.pair_unit V g.layer.rel hs) (clean_of hNg q h)
    exact ⟨u,v,p,hxy,(hf q h).trans e⟩
  have h0 := (five_mark origin (.inl rfl)).1
  have hA := (five_mark markA (.inr (.inl rfl))).1
  have hB := (five_mark markB (.inr (.inr (.inl rfl)))).1
  have hC := (five_mark markC (.inr (.inr (.inr rfl)))).1
  have hq' : Two.F ((intPoint x y z) 0) ((intPoint x y z) 1) ((intPoint x y z) 2)=0 := by
    change Two.F (x:ℚ) (y:ℚ) (z:ℚ) = 0
    rwa [Two.original]
  have hm₀ : First.Matches V g.Q0 (g.N *ᵥ incl origin) := by
    simpa only [origin,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat0
  have hm₁ : First.Matches V g.Q1 (g.N *ᵥ incl markA) := by
    simpa only [markA,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat1
  have hm₂ : First.Matches V g.Q2 (g.N *ᵥ incl markB) := by
    simpa only [markB,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat2
  have hm₃ : First.Matches V g.Q3 (g.N *ᵥ incl markC) := by
    simpa only [markC,incl_vec,Rat.cast_one] using g.mat3
  obtain ⟨u₀,v₀,p₀,q₀,e₀⟩ := local_project origin h0 g.Q0 hm₀ (.inl g.small0)
  obtain ⟨u₁,v₁,p₁,q₁,e₁⟩ := local_project markA hA g.Q1 hm₁ (.inl g.small1)
  obtain ⟨u₂,v₂,p₂,q₂,e₂⟩ := local_project markB hB g.Q2 hm₂ (.inl g.small2)
  obtain ⟨u₃,v₃,p₃,q₃,e₃⟩ := local_project markC hC g.Q3 hm₃ (.inr g.big)
  obtain ⟨hu₀,hv₀,he₀⟩ := First.small_coord g.small0 q₀ ht2 h7
  obtain ⟨_,hv₁,_⟩ := First.small_coord g.small1 q₁ ht2 h7
  obtain ⟨_,hv₂,_⟩ := First.small_coord g.small2 q₂ ht2 h7
  obtain ⟨hu₃,hv₃⟩ := First.big_coord g.big q₃ ht2 h7
  have hU₀ := cut_unit V hπ hu₀ hT
  have hu₃' : First.cut t u₃=First.cut t (t+1) := by simpa only [map_add,map_one] using hu₃
  have hU₃ := cut_unit V hπ hu₃' hT'
  have hx₁ : π^2∣u₁-u₀-π*κ := First.jet_coord
    (First.pair_unit V g.layer.rel (.inl g.small1)) q₁ q₀ g.diff1 he₀
  have hx₂ : π^2∣u₂-u₀-π*κ := First.jet_coord
    (First.pair_unit V g.layer.rel (.inl g.small2)) q₂ q₀ g.diff2 he₀
  obtain ⟨A,hAA,hAJ⟩ := Minimal.difference_in_near V hπ h2 hU₀
    (First.cut_eq.mp (hv₁.trans hv₀.symm)) hx₁ p₁ p₀
  obtain ⟨B,hBB,hBJ⟩ := Minimal.difference_in_near V hπ h2 hU₀
    (First.cut_eq.mp (hv₂.trans hv₀.symm)) hx₂ p₂ p₀
  let D := f markC-f origin
  have hDD : D=Point.some (u₃:k) (v₃:k) p₃-Point.some (u₀:k) (v₀:k) p₀ := by
    change f markC-f origin=_
    rw [e₃,e₀]
  obtain ⟨s,w,hf₄,ht₄,hw₄,hs,hw⟩ := Minimal.four_near V hπ h2 ht hu₀ hv₀ hu₃ hv₃ p₀ p₃
  obtain ⟨E,hED,hEJ⟩ := Minimal.fourth_zero V hπ hf₄ ht₄ hw₄ hs hw
  have hED' : E.val=(4:ℤ) • D := by rw [hDD]; exact hED
  obtain ⟨v,hv,hvv⟩ := g.close x y z hX hYZ
  have hm : First.Matches V v (g.N *ᵥ incl (intPoint x y z)) := by
    simpa only [intPoint,incl_vec,Rat.cast_intCast] using hv
  have hP : ∃ P : Minimal.nearGroup V π hπ,
      P.val=f (intPoint x y z)-(if (y:ZMod 2)=0 then f origin else f markC) ∧
      Minimal.jetHom V hπ P=0 := by
    by_cases hy : (y:ZMod 2)=0
    · have hv' : First.Diff t 0 v g.Q0 := by simpa only [ite_eq_left hy] using hvv
      have hsm := hv'.small V g.small0
      obtain ⟨U,V',p,q,e⟩ := local_project _ hq' v hm (.inl hsm)
      obtain ⟨hx,hy'⟩ := First.near_coord (First.pair_unit V g.layer.rel (.inl hsm)) q q₀ hv'
      obtain ⟨P,hPP,hPJ⟩ := near_without_jet V hπ h2 hU₀ hx hy' p p₀
      exact ⟨P,by rw [ite_eq_left hy,e,e₀]; exact hPP,hPJ⟩
    · have hv' : First.Diff t 0 v g.Q3 := by simpa only [ite_eq_right hy] using hvv
      have hbg := hv'.big V g.big
      obtain ⟨U,V',p,q,e⟩ := local_project _ hq' v hm (.inr hbg)
      obtain ⟨hx,hy'⟩ := First.near_coord (First.pair_unit V g.layer.rel (.inr hbg)) q q₃ hv'
      obtain ⟨P,hPP,hPJ⟩ := near_without_jet V hπ h2 hU₃ hx hy' p p₃
      exact ⟨P,by rw [ite_eq_right hy,e,e₃]; exact hPP,hPJ⟩
  obtain ⟨P,hPP,hPJ⟩ := hP
  have hAA' : A.val=f markA-f origin := by rw [e₁,e₀]; exact hAA
  have hBB' : B.val=f markB-f origin := by rw [e₂,e₀]; exact hBB
  have hn := mark_hom N i l Minimal.hom hr
  change m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
    b • (f markB-f origin)+c • (f markC-f origin)=0 at hn
  have hs' : m • P.val+a • A.val+b • B.val+(if (y:ZMod 2)=0 then c else m+c) • D=0 := by
    by_cases hy : (y:ZMod 2)=0
    · simpa only [hPP,hAA',hBB',ite_eq_left hy,D] using hn
    · rw [hPP,hAA',hBB',ite_eq_right hy,ite_eq_right hy]
      unfold D
      simp only [add_zsmul,smul_sub]
      calc
        _ = m • f (intPoint x y z)-m • f origin+(a • f markA-a • f origin)+
          (b • f markB-b • f origin)+(c • f markC-c • f origin) := by abel
        _ = 0 := by simpa only [smul_sub] using hn
  exact Minimal.relation_jet_even V hπ hπ' (Minimal.quotient_isUnit V (g.kappa_unit V) hU₀)
    P A B E D hPJ hAJ hBJ hEJ hED' hc hs'

/-- Both dyadic rows refer to the original, unchanged signed coefficients. -/
theorem five_dyadic_characters {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    let r : RelationCoeffs 2 := ⟨m,a,b,c⟩
    r.vanishes 0 1 1 0 ∧ ∃ v, r.vanishes v 0 0 1 := by
  dsimp only
  have ha := (CharP.intCast_eq_zero_iff (ZMod 2) 2 (a+b)).mpr
    (five_jet_divides hz hN hb hq hX hYZ hr)
  have hc := (show (2:ℤ)∣4 by decide).trans (five_residue_divides hz hN hb hq hX hYZ hr)
  refine ⟨by simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,zero_add,add_zero,Int.cast_add] using ha,?_⟩
  by_cases hy : (y:ZMod 2)=0
  · rw [ite_eq_left hy] at hc
    refine ⟨0,?_⟩
    simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,zero_add] using
      (CharP.intCast_eq_zero_iff (ZMod 2) 2 c).mpr hc
  · rw [ite_eq_right hy] at hc
    refine ⟨1,?_⟩
    simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,add_zero,Int.cast_add] using
      (CharP.intCast_eq_zero_iff (ZMod 2) 2 (m+c)).mpr hc

end

end FctCubeSeven.C5

end JoinFiveParity

section JoinFiveThreeResidueCore

/-!
Standalone finite arithmetic for the characteristic-three C5 projection.
The three explicit points are obtained by the cyclic quotient of
the three coordinate vertices after a diagonal and a reflection.
-/
namespace FctCubeSeven.C5.Third.Arithmetic
open Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {F : Type} [Field F]

def E (F : Type) [Field F] : Affine F := ⟨0,0,0,-35,-98⟩
def quartic (x y z : F) := x^3*y+y^3*z+z^3*x
def U (x y z : F) := x^2*y+y^2*z+z^2*x+x*y*z
def V (x y z : F) := x*y^2+y*z^2+z*x^2
def W (x y z : F) := -3*U x y z+2*V x y z+4*x*y*z
def X (x y z : F) := 7-4*U x y z/(x*y*z)
def Y (x y z : F) := 4*W x y z/(x*y*z)

private theorem smooth (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) : (E F).Δ≠0 := by
  have h : (E F).Δ= -(2^12*7^3:F) := by
    dsimp only [E,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 12 h₂) (pow_ne_zero 3 h₇))

private theorem coord_curve {x y z : F} (hc : quartic x y z=0) (hn : x*y*z≠0) :
    Y x y z ^ 2 = X x y z ^ 3-35*X x y z-98 := by
  have H : W x y z ^ 2*(x*y*z)+U x y z*(4*U x y z ^ 2-21*U x y z*(x*y*z)+28*(x*y*z)^2)=
      4*quartic x y z*(x^3*y^2+y^3*z^2+z^3*x^2) := by
    unfold W U V quartic
    ring
  rw [hc,mul_zero,zero_mul] at H
  generalize he : x*y*z=t at H hn
  unfold X Y
  rw [he]
  field_simp
  linear_combination 16*H

private theorem ns (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) {X Y:F}
    (h : Y^2=X^3-35*X-98) : (E F).Nonsingular X Y := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (smooth h₂ h₇)).mp
  rw [equation_iff]
  dsimp only [E]
  linear_combination h

private theorem add_coordinates (h₂ : (2:F)≠0) (h₇ : (7:F)≠0)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ L : F}
    (p₁ : Y₁^2=X₁^3-35*X₁-98) (p₂ : Y₂^2=X₂^3-35*X₂-98)
    (p₃ : Y₃^2=X₃^3-35*X₃-98)
    (hs : X₁≠X₂) (hL : (X₁-X₂)*L=Y₁-Y₂)
    (hX : L^2-X₁-X₂=X₃) (hY : L*(X₁-X₃)-Y₁=Y₃) :
    Point.some X₁ Y₁ (ns h₂ h₇ p₁) + Point.some X₂ Y₂ (ns h₂ h₇ p₂) =
      Point.some X₃ Y₃ (ns h₂ h₇ p₃) := by
  rw [Point.add_of_X_ne hs,Point.some.injEq]
  have h' : (E F).slope X₁ X₂ Y₁ Y₂=L := by
    rw [slope_of_X_ne hs,div_eq_iff (sub_ne_zero.mpr hs)]
    simpa only [mul_comm] using hL.symm
  rw [h']
  have hX' : (E F).addX X₁ X₂ L=X₃ := by
    dsimp only [addX,E]
    linear_combination hX
  have hY' : (E F).addY X₁ X₂ Y₁ L=Y₃ := by
    rw [addY,negAddY,hX']
    dsimp only [negY,E]
    linear_combination hY
  exact ⟨hX',hY'⟩

private theorem double_coordinates (h₂ : (2:F)≠0) (h₇ : (7:F)≠0)
    {X₁ Y₁ X₃ Y₃ L : F}
    (p₁ : Y₁^2=X₁^3-35*X₁-98) (p₃ : Y₃^2=X₃^3-35*X₃-98)
    (hN : (2:F)*Y₁≠0) (hL : 2*Y₁*L=3*X₁^2-35)
    (hX : L^2-X₁-X₁=X₃) (hY : L*(X₁-X₃)-Y₁=Y₃) :
    Point.some X₁ Y₁ (ns h₂ h₇ p₁) + Point.some X₁ Y₁ (ns h₂ h₇ p₁) =
      Point.some X₃ Y₃ (ns h₂ h₇ p₃) := by
  have hYne : Y₁≠(E F).negY X₁ Y₁ := by
    dsimp only [negY,E]
    intro h
    apply hN
    linear_combination h
  rw [Point.add_self_of_Y_ne hYne,Point.some.injEq]
  have h' : (E F).slope X₁ X₁ Y₁ Y₁=L := by
    rw [slope_of_Y_ne rfl hYne]
    dsimp only [negY,E]
    rw [show Y₁-(-Y₁-0*X₁-0)=(2:F)*Y₁ by ring,div_eq_iff hN]
    linear_combination -hL
  rw [h']
  have hX' : (E F).addX X₁ X₁ L=X₃ := by
    dsimp only [addX,E]
    linear_combination hX
  have hY' : (E F).addY X₁ X₁ Y₁ L=Y₃ := by
    rw [addY,negAddY,hX']
    dsimp only [negY,E]
    linear_combination hY
  exact ⟨hX',hY'⟩

private theorem neg_coordinates (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) {X Y : F}
    (h : Y^2=X^3-35*X-98) (h' : (-Y)^2=X^3-35*X-98) :
    -Point.some X Y (ns h₂ h₇ h)=Point.some X (-Y) (ns h₂ h₇ h') := by
  rw [Point.neg_some,Point.some.injEq]
  exact ⟨rfl,by dsimp only [negY,E]; ring⟩

def finite (a b c : F) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) : (E F).Point :=
  if h : quartic a b c=0 ∧ a*b*c≠0 then
    Point.some (X a b c) (Y a b c) (ns h₂ h₇ (coord_curve h.1 h.2))
  else 0

def model (ζ : F) (i : Fin 3) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    (E F).Point :=
  let d := ζ+ζ^6
  if i=0 then finite ζ (ζ^4*d) (ζ^2*(1-d^2)) h₂ h₇
  else if i=1 then finite (ζ*d) (ζ^4*(1-d^2)) (ζ^2) h₂ h₇
  else finite (ζ*(1-d^2)) (ζ^4) (ζ^2*d) h₂ h₇

private theorem finite_coordinates (h₂ : (2:F)≠0) (h₇ : (7:F)≠0)
    {a b c X Y : F} (hc : quartic a b c=0) (hn : a*b*c≠0)
    (hx : 4*U a b c=(7-X)*(a*b*c)) (hy : 4*W a b c=Y*(a*b*c))
    (he : Y^2=X^3-35*X-98) :
    finite a b c h₂ h₇=Point.some X Y (ns h₂ h₇ he) := by
  rw [finite,dite_eq_left ⟨hc,hn⟩,Point.some.injEq]
  exact ⟨by rw [Arithmetic.X,(div_eq_iff hn).mpr hx,sub_sub_cancel],
    by rw [Arithmetic.Y,(div_eq_iff hn).mpr hy]⟩

variable (ζ : F) [CharP F 3]

set_option maxHeartbeats 3000000 in
theorem residue_lines (hz : IsPrimitiveRoot ζ 7) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    ∃ T : (E F).Point, addOrderOf T=7 ∧
      model ζ 2 h₂ h₇ - model ζ 1 h₂ h₇ = T ∧
      model ζ 0 h₂ h₇ - model ζ 1 h₂ h₇ = (3:ℕ) • T := by
  have h₃ : (3:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have hφ : (ζ^6+ζ^5+ζ^4+ζ^3+ζ^2+ζ+1)=0 := by
    have h' := hz.geom_sum_eq_zero (by decide : (1:ℕ)<7)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at h'
    linear_combination h'
  have eA0 : (1 + 2*ζ + ζ^3 + 2*ζ^5)^2=(2 + ζ^2 + ζ^3 + 2*ζ^4)^3-35*(2 + ζ^2 + ζ^3 + 2*ζ^4)-98 := by
    linear_combination (5 + 2*ζ - 16*ζ^2 + ζ^3 - 2*ζ^4 - 4*ζ^5 - 8*ζ^6)*hφ + (52 - ζ + 12*ζ^2 + 11*ζ^3 + 18*ζ^4 + 2*ζ^5)*h₃
  have eA1 : (2 + ζ + ζ^2 + ζ^3 + 2*ζ^5)^2=(2 + ζ + 2*ζ^2 + ζ^5)^3-35*(2 + ζ + 2*ζ^2 + ζ^5)-98 := by
    linear_combination (8 - 14*ζ + 3*ζ^2 - 10*ζ^3 + ζ^4 + 3*ζ^5 - 6*ζ^6 + ζ^8 - ζ^9)*hφ + (52 + 11*ζ + 16*ζ^2 - 2*ζ^3 - 5*ζ^4 + 10*ζ^5)*h₃
  have eA2 : (2*ζ + ζ^2 + ζ^3 + 2*ζ^4 + 2*ζ^5)^2=(1 + ζ + 2*ζ^2 + 2*ζ^3 + 2*ζ^5)^3-35*(1 + ζ + 2*ζ^2 + 2*ζ^3 + 2*ζ^5)-98 := by
    linear_combination (-9 + 14*ζ - 24*ζ^2 + 8*ζ^3 - 20*ζ^4 - 12*ζ^5 - 24*ζ^7 + 8*ζ^8 - 8*ζ^9)*hφ + (47 + 9*ζ + 28*ζ^2 + 22*ζ^3 + 2*ζ^4 + 25*ζ^5)*h₃
  have eT1 : (2 + ζ + 2*ζ^2 + ζ^4 + 2*ζ^5)^2=(1 + 2*ζ^2 + 2*ζ^3 + 2*ζ^4 + 2*ζ^5)^3-35*(1 + 2*ζ^2 + 2*ζ^3 + 2*ζ^4 + 2*ζ^5)-98 := by
    linear_combination (4 + 3*ζ + 9*ζ^2 + 4*ζ^3 - 8*ζ^4 - 16*ζ^5 - 32*ζ^6 - 24*ζ^7 - 16*ζ^8 - 8*ζ^9)*hφ + (44 - ζ + 19*ζ^2 + 16*ζ^3 + 16*ζ^4 + 18*ζ^5)*h₃
  have eT2 : (2*ζ^2 + ζ^3 + 2*ζ^4 + ζ^5)^2=(2 + ζ^3 + ζ^4)^3-35*(2 + ζ^3 + ζ^4)-98 := by
    linear_combination (7 - 4*ζ - 3*ζ^2 + 5*ζ^3 + ζ^4 - 2*ζ^5 - ζ^6)*hφ + (51 - ζ + 6*ζ^3 + 7*ζ^4)*h₃
  have eT3 : (1 + 2*ζ + 2*ζ^2 + ζ^3 + ζ^4)^2=(2 + ζ^2 + ζ^5)^3-35*(2 + ζ^2 + ζ^5)-98 := by
    linear_combination (14 - 10*ζ + 3*ζ^2 + 3*ζ^3 - 6*ζ^4 + 3*ζ^5 - 3*ζ^6 + ζ^8 - ζ^9)*hφ + (49 + 8*ζ^2 + 8*ζ^5)*h₃
  have eA1n : (-(2 + ζ + ζ^2 + ζ^3 + 2*ζ^5))^2=(2 + ζ + 2*ζ^2 + ζ^5)^3-35*(2 + ζ + 2*ζ^2 + ζ^5)-98 := by simpa only [neg_sq] using eA1
  have eT3n : (-(1 + 2*ζ + 2*ζ^2 + ζ^3 + ζ^4))^2=(2 + ζ^2 + ζ^5)^3-35*(2 + ζ^2 + ζ^5)-98 := by simpa only [neg_sq] using eT3
  let A0 : (E F).Point := Point.some (2 + ζ^2 + ζ^3 + 2*ζ^4) (1 + 2*ζ + ζ^3 + 2*ζ^5) (ns h₂ h₇ eA0)
  let A1 : (E F).Point := Point.some (2 + ζ + 2*ζ^2 + ζ^5) (2 + ζ + ζ^2 + ζ^3 + 2*ζ^5) (ns h₂ h₇ eA1)
  let A2 : (E F).Point := Point.some (1 + ζ + 2*ζ^2 + 2*ζ^3 + 2*ζ^5) (2*ζ + ζ^2 + ζ^3 + 2*ζ^4 + 2*ζ^5) (ns h₂ h₇ eA2)
  let T1 : (E F).Point := Point.some (1 + 2*ζ^2 + 2*ζ^3 + 2*ζ^4 + 2*ζ^5) (2 + ζ + 2*ζ^2 + ζ^4 + 2*ζ^5) (ns h₂ h₇ eT1)
  let T2 : (E F).Point := Point.some (2 + ζ^3 + ζ^4) (2*ζ^2 + ζ^3 + 2*ζ^4 + ζ^5) (ns h₂ h₇ eT2)
  let T3 : (E F).Point := Point.some (2 + ζ^2 + ζ^5) (1 + 2*ζ + 2*ζ^2 + ζ^3 + ζ^4) (ns h₂ h₇ eT3)
  have m0 : model ζ 0 h₂ h₇=A0 := by
    norm_num [model,Fin.ext_iff]
    refine finite_coordinates h₂ h₇ ?_ ?_ ?_ ?_ eA0
    · unfold quartic
      linear_combination (ζ^7 - 4*ζ^9 + 3*ζ^10 + 3*ζ^11 - 3*ζ^12 - 5*ζ^14 + 6*ζ^15 + 8*ζ^16 - 8*ζ^17 - 4*ζ^18 - ζ^19 + 4*ζ^20 + 13*ζ^21 - 9*ζ^22 - 10*ζ^23 + 2*ζ^24 + ζ^25 + 11*ζ^26 - 5*ζ^27 - 10*ζ^28 + ζ^29 + 5*ζ^31 - ζ^32 - 5*ζ^33 + ζ^36 - ζ^38)*hφ
    · intro he
      have hh : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)=0 := by linear_combination he
      have hh' : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)*(2 + ζ^2 + ζ^5)=1 := by
        linear_combination (-7 + 7*ζ - 6*ζ^2 + 3*ζ^3 - 3*ζ^5 + 6*ζ^6 - 7*ζ^7 + 9*ζ^8 - 8*ζ^9 + 2*ζ^10 + ζ^11 - 4*ζ^12 + 10*ζ^13 - 10*ζ^14 + 3*ζ^15 - 2*ζ^16 - ζ^17 + 5*ζ^18 - 5*ζ^19 + ζ^20 - ζ^21 + ζ^23 - ζ^24)*hφ + (2 + 2*ζ^2 + ζ^3 + ζ^4 + 2*ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · unfold U
      linear_combination (-9 + 15*ζ - 12*ζ^2 + 15*ζ^3 - 12*ζ^4 + 4*ζ^5 - ζ^6 - 13*ζ^7 + 18*ζ^8 - 7*ζ^9 + 13*ζ^10 - 13*ζ^11 - 4*ζ^12 + 4*ζ^13 - ζ^14 + 12*ζ^15 - 10*ζ^16 + 11*ζ^17 - 15*ζ^18 + ζ^19 + 5*ζ^20 - 4*ζ^21 + 13*ζ^22 - 14*ζ^23 + 4*ζ^27 - 4*ζ^28)*hφ + (3 - 2*ζ + 2*ζ^2 - 3*ζ^3 + ζ^4 + ζ^5)*h₃
    · unfold W U V
      linear_combination (-18 + 9*ζ - 24*ζ^2 + 15*ζ^3 + 8*ζ^4 - 5*ζ^5 + 7*ζ^6 + 2*ζ^7 - 33*ζ^9 + 18*ζ^10 - 12*ζ^11 + 42*ζ^12 - 7*ζ^13 - 38*ζ^14 + 23*ζ^15 - 61*ζ^16 + 53*ζ^17 + 29*ζ^18 - 23*ζ^19 + 14*ζ^20 - 69*ζ^21 + 45*ζ^22 + 34*ζ^23 - 6*ζ^24 + 8*ζ^25 - 40*ζ^26 + 28*ζ^27 + 12*ζ^28 - 8*ζ^31 + 8*ζ^32)*hφ + (6 + 3*ζ + 11*ζ^2 + 6*ζ^3 + 6*ζ^4 + ζ^5)*h₃
  have m1 : model ζ 1 h₂ h₇=A1 := by
    norm_num [model,Fin.ext_iff]
    refine finite_coordinates h₂ h₇ ?_ ?_ ?_ ?_ eA1
    · unfold quartic
      linear_combination (ζ^8 - ζ^9 + ζ^10 - ζ^11 - ζ^12 + 2*ζ^13 + 3*ζ^15 - 7*ζ^16 - ζ^17 + 7*ζ^18 - 4*ζ^19 + 4*ζ^20 - 8*ζ^21 - ζ^22 + 15*ζ^23 - 13*ζ^24 + 2*ζ^25 - 2*ζ^26 - 3*ζ^27 + 20*ζ^28 - 19*ζ^29 + 2*ζ^31 - 3*ζ^32 + 15*ζ^33 - 15*ζ^34 + ζ^36 - ζ^37 + 6*ζ^38 - 6*ζ^39 + ζ^43 - ζ^44)*hφ
    · intro he
      have hh : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)=0 := by linear_combination he
      have hh' : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)*(2 + ζ^2 + ζ^5)=1 := by
        linear_combination (-7 + 7*ζ - 6*ζ^2 + 3*ζ^3 - 3*ζ^5 + 6*ζ^6 - 7*ζ^7 + 9*ζ^8 - 8*ζ^9 + 2*ζ^10 + ζ^11 - 4*ζ^12 + 10*ζ^13 - 10*ζ^14 + 3*ζ^15 - 2*ζ^16 - ζ^17 + 5*ζ^18 - 5*ζ^19 + ζ^20 - ζ^21 + ζ^23 - ζ^24)*hφ + (2 + 2*ζ^2 + ζ^3 + ζ^4 + 2*ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · unfold U
      linear_combination (-12 + 9*ζ - 12*ζ^3 + 15*ζ^4 - 15*ζ^5 + 19*ζ^6 - 16*ζ^7 + 12*ζ^8 - 2*ζ^9 - 10*ζ^10 + 15*ζ^11 - 28*ζ^12 + 37*ζ^13 - 19*ζ^14 - 5*ζ^15 + 7*ζ^16 - 29*ζ^17 + 42*ζ^18 - 17*ζ^19 - 3*ζ^20 + 2*ζ^21 - 16*ζ^22 + 21*ζ^23 - 5*ζ^24 - 4*ζ^27 + 4*ζ^28)*hφ + (4 + ζ + ζ^2 + 5*ζ^3 + 5*ζ^5)*h₃
    · unfold W U V
      linear_combination (51 - 45*ζ + 18*ζ^2 + 18*ζ^3 - 45*ζ^4 + 51*ζ^5 - 52*ζ^6 + 55*ζ^7 - 47*ζ^8 + 19*ζ^9 + 16*ζ^10 - 38*ζ^11 + 56*ζ^12 - 84*ζ^13 + 73*ζ^14 - 7*ζ^15 - 6*ζ^16 + 9*ζ^17 - 52*ζ^18 + 59*ζ^19 - 12*ζ^20 + 12*ζ^21 - 31*ζ^22 + 18*ζ^23 + 14*ζ^24 - 8*ζ^25 + 8*ζ^26 - 28*ζ^27 + 28*ζ^28 - 8*ζ^32 + 8*ζ^33)*hφ + (-17 - 2*ζ - 8*ζ^2 - 14*ζ^3 + ζ^4 - 16*ζ^5)*h₃
  have m2 : model ζ 2 h₂ h₇=A2 := by
    norm_num [model,Fin.ext_iff]
    refine finite_coordinates h₂ h₇ ?_ ?_ ?_ ?_ eA2
    · unfold quartic
      linear_combination (ζ^7 - ζ^8 - 3*ζ^9 + 4*ζ^10 + 2*ζ^11 - 4*ζ^12 - 4*ζ^14 + 9*ζ^15 + 5*ζ^16 - 13*ζ^17 + ζ^18 - ζ^19 + 7*ζ^20 + 10*ζ^21 - 19*ζ^22 + 2*ζ^24 + 2*ζ^25 + 10*ζ^26 - 15*ζ^27 + ζ^29 + 5*ζ^31 - 6*ζ^32 + ζ^36 - ζ^37)*hφ
    · intro he
      have hh : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)=0 := by linear_combination he
      have hh' : (ζ^8 - ζ^10 + ζ^13 - 3*ζ^15 - 3*ζ^20 - ζ^25)*(2 + ζ^2 + ζ^5)=1 := by
        linear_combination (-7 + 7*ζ - 6*ζ^2 + 3*ζ^3 - 3*ζ^5 + 6*ζ^6 - 7*ζ^7 + 9*ζ^8 - 8*ζ^9 + 2*ζ^10 + ζ^11 - 4*ζ^12 + 10*ζ^13 - 10*ζ^14 + 3*ζ^15 - 2*ζ^16 - ζ^17 + 5*ζ^18 - 5*ζ^19 + ζ^20 - ζ^21 + ζ^23 - ζ^24)*hφ + (2 + 2*ζ^2 + ζ^3 + ζ^4 + 2*ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · unfold U
      linear_combination (24 - 18*ζ + 6*ζ^2 + 6*ζ^3 - 15*ζ^4 + 24*ζ^5 - 23*ζ^6 + 24*ζ^7 - 32*ζ^8 + 13*ζ^9 + 17*ζ^10 - 18*ζ^11 + 25*ζ^12 - 47*ζ^13 + 27*ζ^14 + 5*ζ^15 - 6*ζ^16 + 12*ζ^17 - 28*ζ^18 + 13*ζ^19 + ζ^20 + 2*ζ^22 - 6*ζ^23 + 2*ζ^24)*hφ + (-8 - 2*ζ - 4*ζ^2 - 6*ζ^3 - ζ^4 - 9*ζ^5)*h₃
    · unfold W U V
      linear_combination (-81 + 33*ζ + 30*ζ^2 - 78*ζ^3 + 114*ζ^4 - 127*ζ^5 + 97*ζ^6 - 97*ζ^7 + 89*ζ^8 + 28*ζ^9 - 105*ζ^10 + 96*ζ^11 - 181*ζ^12 + 221*ζ^13 - 60*ζ^14 - 42*ζ^15 + 48*ζ^16 - 141*ζ^17 + 180*ζ^18 - 48*ζ^19 - 7*ζ^20 + 8*ζ^21 - 53*ζ^22 + 64*ζ^23 - 10*ζ^24 - 8*ζ^27 + 8*ζ^28)*hφ + (27 + 16*ζ + 6*ζ^2 + 32*ζ^3 - 6*ζ^4 + 39*ζ^5)*h₃
  have s1 : A2-A1=T1 := by
    rw [sub_eq_add_neg, show -A1=Point.some (2 + ζ + 2*ζ^2 + ζ^5) (-(2 + ζ + ζ^2 + ζ^3 + 2*ζ^5)) (ns h₂ h₇ eA1n) from neg_coordinates h₂ h₇ eA1 eA1n]
    apply add_coordinates h₂ h₇ (L:=1 + 2*ζ + 2*ζ^2 + 2*ζ^5) eA2 eA1n eT1
    · intro hxy
      have hh : (-1 + 2*ζ^3 + ζ^5)=0 := by linear_combination hxy
      have hh' : (-1 + 2*ζ^3 + ζ^5)*(2 + ζ + 2*ζ^2 + ζ^3 + 2*ζ^4)=1 := by
        linear_combination (-3 + 5*ζ - ζ^2 + 2*ζ^3)*hφ + (-ζ - ζ^2 - ζ^4 + ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · linear_combination (-2*ζ + 4*ζ^2 - 2*ζ^3 + 2*ζ^4)*hφ + (-1 - ζ - 2*ζ^2 - ζ^5)*h₃
    · linear_combination (8*ζ - 4*ζ^3 + 4*ζ^4)*hφ + (-1 - 2*ζ - 2*ζ^2 - 2*ζ^4 - 3*ζ^5)*h₃
    · linear_combination (-2 + 4*ζ^2 - 4*ζ^3)*hφ + (-ζ^2 + ζ^3 - ζ^4 - 2*ζ^5)*h₃
  have s2 : T1+T1=T2 := by
    apply double_coordinates h₂ h₇ (L:=1 + 2*ζ + 2*ζ^3 + 2*ζ^5) eT1 eT2
    · intro hxy
      have hh : (4 + 2*ζ + 4*ζ^2 + 2*ζ^4 + 4*ζ^5)=0 := by linear_combination hxy
      have hh' : (4 + 2*ζ + 4*ζ^2 + 2*ζ^4 + 4*ζ^5)*(1 + 2*ζ + 2*ζ^3 + 2*ζ^5)=1 := by
        linear_combination (4*ζ + 4*ζ^2 - 4*ζ^3 + 8*ζ^4)*hφ + (1 + 2*ζ + 4*ζ^3 - 2*ζ^4 + 4*ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · linear_combination (12 - 8*ζ - 8*ζ^2 - 16*ζ^3 - 4*ζ^4)*hφ + (8 + 2*ζ + 8*ζ^3 + 2*ζ^4 + 4*ζ^5)*h₃
    · linear_combination (12 - 8*ζ + 8*ζ^2 - 4*ζ^3 + 4*ζ^4)*hφ + (-5 - 4*ζ^2 - 3*ζ^3 - 3*ζ^4 - 4*ζ^5)*h₃
    · linear_combination (4*ζ^2 - 2*ζ^3 + 4*ζ^4)*hφ + (-1 - ζ - 2*ζ^2 - 2*ζ^4 - ζ^5)*h₃
  have s3 : T2+T1=T3 := by
    apply add_coordinates h₂ h₇ (L:=2 + ζ + ζ^2 + ζ^4) eT2 eT1 eT3
    · intro hxy
      have hh : (1 - 2*ζ^2 - ζ^3 - ζ^4 - 2*ζ^5)=0 := by linear_combination hxy
      have hh' : (1 - 2*ζ^2 - ζ^3 - ζ^4 - 2*ζ^5)*(1 + 2*ζ^2 + 2*ζ^5)=1 := by
        linear_combination (6 - 6*ζ + 2*ζ^3 - 4*ζ^4)*hφ + (-2 - ζ^3 - ζ^4)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · linear_combination (-2 - 2*ζ + ζ^2 - 2*ζ^3)*hφ + (2 + 2*ζ)*h₃
    · linear_combination (2 - ζ + ζ^2)*hφ + (-1 + ζ - ζ^3 - ζ^5)*h₃
    · linear_combination (-1 - ζ + 2*ζ^2 - ζ^3)*hφ + (-2*ζ^2)*h₃
  have s4 : T3+T1=-T3 := by
    rw [show -T3=Point.some (2 + ζ^2 + ζ^5) (-(1 + 2*ζ + 2*ζ^2 + ζ^3 + ζ^4)) (ns h₂ h₇ eT3n) from neg_coordinates h₂ h₇ eT3 eT3n]
    apply add_coordinates h₂ h₇ (L:=1 + 2*ζ + 2*ζ^4 + 2*ζ^5) eT3 eT1 eT3n
    · intro hxy
      have hh : (1 - ζ^2 - 2*ζ^3 - 2*ζ^4 - ζ^5)=0 := by linear_combination hxy
      have hh' : (1 - ζ^2 - 2*ζ^3 - 2*ζ^4 - ζ^5)*(2 + ζ^3 + ζ^4)=1 := by
        linear_combination (1 - ζ - 2*ζ^2 - ζ^3)*hφ
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · linear_combination (2 + 2*ζ - 2*ζ^2 - 4*ζ^3 - 2*ζ^4)*hφ + (-ζ - ζ^2 - ζ^3 + ζ^5)*h₃
    · linear_combination (8 - 4*ζ - 4*ζ^2 + 4*ζ^3 + 4*ζ^4)*hφ + (-4 - 2*ζ^3 - 2*ζ^4)*h₃
    · ring
  have sC : A0-A1=T3 := by
    rw [sub_eq_add_neg, show -A1=Point.some (2 + ζ + 2*ζ^2 + ζ^5) (-(2 + ζ + ζ^2 + ζ^3 + 2*ζ^5)) (ns h₂ h₇ eA1n) from neg_coordinates h₂ h₇ eA1 eA1n]
    apply add_coordinates h₂ h₇ (L:=2 + ζ^2 + ζ^3 + ζ^4) eA0 eA1n eT3
    · intro hxy
      have hh : (-ζ - ζ^2 + ζ^3 + 2*ζ^4 - ζ^5)=0 := by linear_combination hxy
      have hh' : (-ζ - ζ^2 + ζ^3 + 2*ζ^4 - ζ^5)*(2 + 2*ζ + ζ^3 + 2*ζ^4 + ζ^5)=1 := by
        linear_combination (-7 - ζ + 4*ζ^2 + ζ^3 - ζ^4)*hφ + (2 + 2*ζ + ζ^3 + 3*ζ^4 + ζ^5)*h₃
      exact one_ne_zero (by simpa only [hh,zero_mul] using hh'.symm)
    · linear_combination (ζ + 2*ζ^2 - ζ^3)*hφ + (-1 - 2*ζ - 2*ζ^2 - ζ^3 - 3*ζ^5)*h₃
    · linear_combination (1 + ζ + ζ^2)*hφ + (-1 - ζ - ζ^2 - ζ^5)*h₃
    · linear_combination (1 + ζ + 2*ζ^2 - ζ^3)*hφ + (-1 - 2*ζ - 2*ζ^2 - ζ^3 - 2*ζ^5)*h₃

  have mult₃ : (3:ℕ) • T1=T3 := by rw [show (3:ℕ)=2+1 by rfl,add_nsmul,two_nsmul,one_nsmul,s2,s3]
  have mult₄ : (4:ℕ) • T1=-T3 := by rw [show (4:ℕ)=3+1 by rfl,add_nsmul,one_nsmul,mult₃,s4]
  have mult₇ : (7:ℕ) • T1=0 := by rw [show (7:ℕ)=3+4 by rfl,add_nsmul,mult₃,mult₄,add_neg_cancel]
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨T1,addOrderOf_eq_prime mult₇ (by unfold T1; exact Point.some_ne_zero _),by rw [m2,m1,s1],
    by rw [m0,m1,sC,mult₃]⟩

end
end FctCubeSeven.C5.Third.Arithmetic


end JoinFiveThreeResidueCore

section JoinFiveThreeFinite

/-!
Connect the standalone finite arithmetic to the *actual* elliptic
projection used by the recovered good-reduction module.
-/
namespace FctCubeSeven.C5.Third
open Matrix WeierstrassCurve WeierstrassCurve.Affine
open Octic.Flex Cyclic
open scoped Classical
noncomputable section

variable {F : Type} [Field F]

def basis (i : Fin 3) : Fin 3 → F := fun j => if j=i then 1 else 0

private theorem finite_agrees (x y z : F) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    Good.finite x y z h₂ h₇=Arithmetic.finite x y z h₂ h₇ := by
  by_cases h : Octic.klein x y z=0 ∧ x*y*z≠0
  · have ha : Arithmetic.quartic x y z=0 ∧ x*y*z≠0 := h
    simp only [Good.finite,Arithmetic.finite,dite_eq_left h,dite_eq_left ha]
    with_unfolding_all rfl
  · have ha : ¬(Arithmetic.quartic x y z=0 ∧ x*y*z≠0) := h
    simp only [Good.finite,Arithmetic.finite,dite_eq_right h,dite_eq_right ha]
    with_unfolding_all rfl

theorem model_agrees (ζ : F) (i : Fin 3) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    Good.model ζ (basis i) h₂ h₇ true=Arithmetic.model ζ i h₂ h₇ := by
  fin_cases i <;>
    simp [Good.model,Good.cross,Octic.Flex.raw_vec,Octic.Flex.row,basis,Arithmetic.model,
      finite_agrees,Fin.ext_iff] <;> with_unfolding_all rfl

variable [CharP F 3]

theorem residue_lines (ζ : F) (hz : IsPrimitiveRoot ζ 7) (h₂ : (2:F)≠0) (h₇ : (7:F)≠0) :
    ∃ T : (E F).Point, addOrderOf T=7 ∧
      Good.model ζ (basis 2) h₂ h₇ true - Good.model ζ (basis 1) h₂ h₇ true = T ∧
      Good.model ζ (basis 0) h₂ h₇ true - Good.model ζ (basis 1) h₂ h₇ true = (3:ℕ) • T := by
  obtain ⟨T, hT, h21, h01⟩ := Arithmetic.residue_lines ζ hz h₂ h₇
  refine ⟨T, ?_, ?_, ?_⟩
  · with_unfolding_all exact hT
  · rw [model_agrees,model_agrees]
    with_unfolding_all exact h21
  · rw [model_agrees,model_agrees]
    with_unfolding_all exact h01

end
end FctCubeSeven.C5.Third


end JoinFiveThreeFinite

section JoinFiveThree

/-!
Transport a single characteristic-three elliptic projection to the
signed words used by the C5 rank relation.  The analytic input is
isolated as a chart: five explicit rescalings reduce to coordinate
vertices of the standard Klein curve.  The array indices, place,
signed coefficients, and finite group character are not interchanged.
-/
namespace FctCubeSeven.C5.Third
open Matrix IsLocalRing FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Family
open Cyclic.Special C5.Realization
open scoped Classical
noncomputable section

def origin : V0 := ![1,0,0]
def markerA : V0 := ![0,1,0]
def markerB : V0 := ![0,0,1]
def markerC : V0 := ![1,1,1]

def marksAt (P : V0) : Fin 5 → V0 := ![origin,P,markerA,markerB,markerC]
def axisAt : Fin 5 → Fin 3 := ![1,2,2,1,0]

variable {k : Type} [Field k] [CharZero k]

def Chart (V : ValuationSubring k) (P : V0) : Prop :=
  ∃ M : Pull.M k, Pull.Compatible 4 M 1 ∧ M.det ≠ 0 ∧
    Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) ∧
    ∀ i : Fin 5, ∃ b : k, b ≠ 0 ∧
      Good.Near (residue V) (b • (M *ᵥ Pull.incl (marksAt P i))) (basis (axisAt i))

private theorem basis_nonzero {F : Type} [Field F] (i : Fin 3) : (basis (F:=F) i) ≠ 0 := by
  intro he
  have h := congrFun he i
  simp [basis] at h

private theorem char_ne {F : Type} [Field F] [CharP F 3] :
    (2:F) ≠ 0 ∧ (7:F) ≠ 0 := by
  constructor
  · simpa only [Nat.cast_ofNat] using
      mt (CharP.cast_eq_zero_iff F 3 2).mp (by decide : ¬ 3 ∣ (2:ℕ))
  · simpa only [Nat.cast_ofNat] using
      mt (CharP.cast_eq_zero_iff F 3 7).mp (by decide : ¬ 3 ∣ (7:ℕ))

variable [IsAlgClosed k] {ζ : k} {N : Pull.M k} {P : V0}

set_option maxHeartbeats 1200000 in
theorem vanishes_of_chart (V : ValuationSubring k) [CharP (ResidueField V) 3]
    (hV : Chart V P) (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hv : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    (hP : Pull.fi 4 P=0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks origin P markerA markerB markerC m x y z))=0) :
    (⟨m,x,y,z⟩ : C5.RelationCoeffs 7).vanishes 1 1 0 3 := by
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hs : Function.Surjective ρ := residue_surjective
  obtain ⟨h₂,h₇⟩ := char_ne (F:=F)
  obtain ⟨η,_,hη⟩ := Good.root_seven ρ h₇ hz
  obtain ⟨M,hM,hMd,hMb,hc⟩ := hV
  obtain ⟨J,hJ⟩ := Good.reduce_models hs h₂ h₇ hz hη
    hN hM hMd record5.anchor hv hMb
  let W := J false true
  let f (q : V0) := projection ζ (N *ᵥ Pull.incl q) W.1 W.2
  let red := Good.red ρ hs h₂ h₇
  let g (q : V0) := red (f q)
  have hf (i : Fin 5) : Pull.fi 4 (marksAt P i)=0 := by
    fin_cases i
    · norm_num [marksAt,origin,Pull.fi,Quartic]
    · simpa [marksAt] using hP
    · norm_num [marksAt,markerA,Pull.fi,Quartic]
    · norm_num [marksAt,markerB,Pull.fi,Quartic]
    · norm_num [marksAt,markerC,Pull.fi,Quartic]
  have hg (i : Fin 5) : g (marksAt P i)=Good.model η (basis (axisAt i)) h₂ h₇ true := by
    obtain ⟨b,hb,hnear⟩ := hc i
    exact hJ false true (marksAt P i) (hf i) b hb _ (basis_nonzero _) hnear
  have ho : g origin=Good.model η (basis 1) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 0
  have hp : g P=Good.model η (basis 2) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 1
  have ha : g markerA=Good.model η (basis 2) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 2
  have hb : g markerB=Good.model η (basis 1) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 3
  have hc' : g markerC=Good.model η (basis 0) h₂ h₇ true := by simpa [marksAt,axisAt] using hg 4
  obtain ⟨T,hT,h21,h01⟩ := residue_lines η hη h₂ h₇
  have hh := congrFun (congrFun hrel W.1) W.2
  simp only [periods,total_push,Pi.zero_apply] at hh
  change total f (marks origin P markerA markerB markerC m x y z)=0 at hh
  have hsum := marks_sum f origin P markerA markerB markerC m x y z
  change total f (marks origin P markerA markerB markerC m x y z)=_ at hsum
  rw [hsum] at hh
  have he := congrArg red hh
  simp only [map_add,map_sub,map_zsmul,map_zero] at he
  change m • (g P-g origin)+x • (g markerA-g origin)+y • (g markerB-g origin)+
    z • (g markerC-g origin)=0 at he
  simp only [hp,ha,hb,hc',ho,h21,h01,sub_self,zsmul_zero,add_zero] at he
  have h3 : (3:ℤ) • T = (3:ℕ) • T := natCast_zsmul T 3
  have he' : (m+x+3*z) • T=0 := by
    calc
      (m+x+3*z) • T = m • T + x • T + z • ((3:ℤ) • T) := by
        rw [add_zsmul,add_zsmul,mul_comm (3:ℤ) z,mul_zsmul]
      _ = m • T + x • T + z • ((3:ℕ) • T) := by rw [h3]
      _ = 0 := by with_unfolding_all exact he
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr he'
  rw [hT] at hd
  have hZ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m+x+3*z) 7).mpr hd
  simpa [C5.RelationCoeffs.vanishes,Int.cast_add,Int.cast_mul,mul_comm] using hZ

end
end FctCubeSeven.C5.Third


end JoinFiveThree
