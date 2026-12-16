import Conjectures.Goldbach.FctCube7.Pack0007
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Tauto
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FctCube7.Pack0011
import Conjectures.Goldbach.FctCube7.Pack0008
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Choose
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.Goldbach.FctCube7.Pack0009

section

/-!
The cyclic degree three elliptic quotient of the standard Klein
quartic, for descent on the twists in Poonen, Schaefer and Stoll.
The cubic presentation and its oriented fibres are proved directly
in characteristic zero, including the coordinate triangle.
-/
namespace FctCubeSeven.Cyclic

open WeierstrassCurve WeierstrassCurve.Affine Octic
open scoped Classical

variable {k : Type} [Field k]

def U (x y z : k) := x^2*y+y^2*z+z^2*x+x*y*z
def V (x y z : k) := x*y^2+y*z^2+z*x^2
def W (x y z : k) := -3*U x y z+2*V x y z+4*x*y*z
def X (x y z : k) := 7-4*U x y z/(x*y*z)
def Y (x y z : k) := 4*W x y z/(x*y*z)

def E (k : Type) [Field k] : Affine k := ⟨0,0,0,-35,-98⟩

def Proj (x y z u v w : k) : Prop :=
  ∃ d : k, d≠0 ∧ u=d*x ∧ v=d*y ∧ w=d*z

def Orbit (x y z u v w : k) : Prop :=
  Proj x y z u v w ∨ Proj y z x u v w ∨ Proj z x y u v w

theorem cover_identity (x y z : k) :
    W x y z ^ 2*(x*y*z)+U x y z*(4*U x y z ^ 2-21*U x y z*(x*y*z)+28*(x*y*z)^2)=
      4*klein x y z*(x^3*y^2+y^3*z^2+z^3*x^2) := by
  unfold W U V klein
  ring

theorem equation {x y z : k} (hf : klein x y z=0) (hn : x*y*z≠0) :
    Y x y z ^ 2 = X x y z ^ 3-35*X x y z-98 := by
  have h := cover_identity x y z
  rw [hf,mul_zero,zero_mul] at h
  generalize he : x*y*z=t at h hn
  unfold X Y
  rw [he]
  field_simp
  linear_combination 16*h

variable [CharZero k]

theorem finite_lift {x y z : k} (hf : klein x y z=0) (hn : x*y*z≠0) :
    (E k).Nonsingular (X x y z) (Y x y z) := by
  have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
  apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  rw [equation_iff]
  dsimp only [E]
  linear_combination equation hf hn

noncomputable def image (x y z : k) (hf : klein x y z=0) : (E k).Point :=
  if h : x*y*z=0 then 0 else Point.some _ _ (finite_lift hf h)

theorem image_infty {x y z : k} (hf : klein x y z=0) (h : x*y*z=0) :
    image x y z hf = 0 := by rw [image,dite_eq_left h]

theorem image_finite {x y z : k} (hf : klein x y z=0) (h : x*y*z ≠ 0) :
    image x y z hf = Point.some _ _ (finite_lift hf h) := by rw [image,dite_eq_right h]

omit [CharZero k] in
private theorem formulas {x y z : k} (hn : x*y*z ≠ 0) :
    let a := x/z
    let b := y/x
    let c := z/y
    a*b*c=1 ∧ X x y z=3-4*(a+b+c) ∧ Y x y z=4-12*(a+b+c)+8*(a*b+b*c+c*a) := by
  simp only [mul_ne_zero_iff] at hn
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  dsimp only [X,Y,W,U,V]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

private def orient (b c : k) := 1+b^3*c+b^2*c^3

omit [CharZero k] in
private theorem orientation {x y z : k} (hn : x*y*z≠0) (hf : klein x y z=0) :
    orient (y/x) (z/y)=0 := by
  obtain ⟨⟨hx,hy⟩,_⟩ := (show (x≠0 ∧ y≠0) ∧ z≠0 by simpa only [mul_ne_zero_iff] using hn)
  unfold orient
  field_simp
  unfold klein at hf
  linear_combination hf

private def Rot (a b c u v w : k) : Prop :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨ (u=c ∧ v=a ∧ w=b)

omit [Field k] [CharZero k] in
private theorem move {a b c u v w : k} (h : Rot a b c v w u) : Rot a b c u v w := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

omit [CharZero k] in
private theorem aligned (a b c u v w : k) (h : a=u) (h₁ : a*b*c=1) (h₂ : u*v*w=1)
    (h₃ : a+b+c=u+v+w) (ho : orient b c=0) (hp : orient v w=0) :
    Rot a b c u v w := by
  subst u
  have ha : a≠0 := by intro ha; rw [ha,zero_mul,zero_mul] at h₁; exact zero_ne_one h₁
  have hv : (v-b)*(v-c)=0 := by
    apply mul_left_cancel₀ ha
    linear_combination h₁-h₂-a*v*h₃
  rcases mul_eq_zero.mp hv with hv|hv
  · exact Or.inl ⟨rfl,sub_eq_zero.mp hv,by linear_combination -h₃-hv⟩
  rw [sub_eq_zero.mp hv] at hp h₃ ⊢
  have hw : w=b := by linear_combination -h₃
  subst w
  unfold orient at ho hp
  have hh : b*c*(b-c)*(b*c-b-c)=0 := by linear_combination hp-ho
  have hbc : b*c≠0 := fun hz => zero_ne_one (by rw [mul_assoc,hz,mul_zero] at h₁; exact h₁)
  rcases mul_eq_zero.mp hh with ht|ht
  · have he := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hbc)
    exact Or.inl ⟨rfl,he.symm,he⟩
  have hm : (b^2*c-1)*(b*c^2-1)=0 := by
    linear_combination ho+b*c*(b*c+b+1)*ht
  rcases mul_eq_zero.mp hm with hm|hm
  · have ha : a=b := by
      apply mul_right_cancel₀ hbc
      linear_combination h₁-hm
    exact Or.inr (Or.inl ⟨ha,rfl,ha.symm⟩)
  · have ha : a=c := by
      apply mul_right_cancel₀ hbc
      linear_combination h₁-hm
    exact Or.inr (Or.inr ⟨ha,ha.symm,rfl⟩)

omit [CharZero k] in
private theorem permute (a b c u v w : k) (h₁ : a*b*c=1) (h₂ : u*v*w=1)
    (h₃ : a+b+c=u+v+w) (h₄ : a*b+b*c+c*a=u*v+v*w+w*u)
    (ho : orient b c=0) (hp : orient v w=0) (hq : orient w u=0) (hr : orient u v=0) :
    Rot a b c u v w := by
  have hd : (a-u)*(a-v)*(a-w)=0 := by
    linear_combination a^2*h₃-a*h₄+h₁-h₂
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero,or_assoc] at hd
  rcases hd with hd|hd|hd
  · exact aligned _ _ _ _ _ _ hd h₁ h₂ h₃ ho hp
  · exact move (aligned _ _ _ _ _ _ hd h₁ (by linear_combination h₂)
      (by linear_combination h₃) ho hq)
  · exact move (move (aligned _ _ _ _ _ _ hd h₁ (by linear_combination h₂)
      (by linear_combination h₃) ho hr))

omit [CharZero k] in
private theorem proj_of_ratio {x y z u v w : k} (hn : x*y*z≠0) (hm : u*v*w≠0)
    (hb : v/u=y/x) (hc : w/v=z/y) : Proj x y z u v w := by
  simp only [mul_ne_zero_iff] at hn hm
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  obtain ⟨⟨hu,hv⟩,hw⟩ := hm
  rw [div_eq_div_iff hu hx] at hb
  rw [div_eq_div_iff hv hy] at hc
  refine ⟨u/x,div_ne_zero hu hx,(div_mul_cancel₀ _ hx).symm,?_,?_⟩
  · field_simp
    linear_combination hb
  · field_simp
    apply mul_right_cancel₀ hy
    linear_combination x*hc+z*hb

private theorem same_finite {x y z u v w : k} (hn : x*y*z≠0) (hm : u*v*w≠0)
    (hf : klein x y z=0) (hg : klein u v w=0)
    (he : X x y z=X u v w) (hh : Y x y z=Y u v w) :
    Orbit x y z u v w := by
  obtain ⟨ha,hb,hc⟩ := formulas hn
  obtain ⟨hd,hi,hj⟩ := formulas hm
  have hp : v*w*u≠0 := by rw [mul_comm _ u,←mul_assoc]; exact hm
  have hq : w*u*v≠0 := by rw [mul_assoc,mul_comm w]; exact hm
  have hp' : klein v w u=0 := by unfold klein at hg ⊢; linear_combination hg
  have hq' : klein w u v=0 := by unfold klein at hg ⊢; linear_combination hg
  have ht := permute _ _ _ _ _ _ ha hd (by linear_combination (hb-hi-he)/4)
    (by linear_combination (3*(hb-hi-he)+hh-hc+hj)/8)
    (orientation hn hf) (orientation hm hg) (orientation hp hp') (orientation hq hq')
  rcases ht with h|h|h
  · exact Or.inl (proj_of_ratio hn hm h.2.1 h.2.2)
  · exact Or.inr (Or.inl (proj_of_ratio (by rw [mul_comm _ x,←mul_assoc]; exact hn) hm h.2.1 h.2.2))
  · exact Or.inr (Or.inr (proj_of_ratio (by rw [mul_assoc,mul_comm z]; exact hn) hm h.2.1 h.2.2))

omit [CharZero k] in
private theorem axes {x y z : k} (hf : klein x y z=0) (hn : x*y*z=0)
    (hh : x≠0 ∨ y≠0 ∨ z≠0) :
    (x≠0 ∧ y=0 ∧ z=0) ∨ (y≠0 ∧ z=0 ∧ x=0) ∨ (z≠0 ∧ x=0 ∧ y=0) := by
  unfold klein at hf
  rw [mul_eq_zero,mul_eq_zero,or_assoc] at hn
  rcases hn with hx|hy|hz
  · rw [hx] at hf hh ⊢
    simp only [zero_pow (by decide : 3≠0),zero_mul,mul_zero,zero_add,add_zero,
      mul_eq_zero,pow_eq_zero_iff (by decide : 3≠0)] at hf
    simp at hh ⊢
    tauto
  · rw [hy] at hf hh ⊢
    simp only [zero_pow (by decide : 3≠0),zero_mul,mul_zero,zero_add,add_zero,
      mul_eq_zero,pow_eq_zero_iff (by decide : 3≠0)] at hf
    simp at hh ⊢
    tauto
  · rw [hz] at hf hh ⊢
    simp only [zero_pow (by decide : 3≠0),zero_mul,mul_zero,add_zero,
      mul_eq_zero,pow_eq_zero_iff (by decide : 3≠0)] at hf
    simp at hh ⊢
    tauto

omit [CharZero k] in
private theorem same_axes {x y z u v w : k} (hf : klein x y z=0) (hg : klein u v w=0)
    (hn : x*y*z=0) (hm : u*v*w=0) (h : x≠0 ∨ y≠0 ∨ z≠0) (g : u≠0 ∨ v≠0 ∨ w≠0) :
    Orbit x y z u v w := by
  have ha : ∀ a b : k, a≠0 → b≠0 → ∃ d : k, d≠0 ∧ b=d*a :=
    fun a b ha hb => ⟨b/a,div_ne_zero hb ha,(div_mul_cancel₀ _ ha).symm⟩
  rcases axes hf hn h with ⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩ <;>
    rcases axes hg hm g with ⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩ <;>
    obtain ⟨d,hd,he⟩ := ha _ _ hx hu
  all_goals
    unfold Orbit
    first
    | refine Or.inl ⟨d,hd,?_⟩; simp only [he,mul_zero,and_self]; done
    | refine Or.inr (Or.inl ⟨d,hd,?_⟩); simp only [he,mul_zero,and_self]; done
    | refine Or.inr (Or.inr ⟨d,hd,?_⟩); simp only [he,mul_zero,and_self]

theorem fiber {x y z u v w : k} (hf : klein x y z=0) (hg : klein u v w=0)
    (h : x≠0 ∨ y≠0 ∨ z≠0) (g : u≠0 ∨ v≠0 ∨ w≠0)
    (he : image x y z hf=image u v w hg) : Orbit x y z u v w := by
  by_cases hn : x*y*z=0
  · rw [image_infty hf hn] at he
    by_cases hm : u*v*w=0
    · exact same_axes hf hg hn hm h g
    rw [image_finite hg hm,Point.zero_def] at he
    contradiction
  rw [image_finite hf hn] at he
  by_cases hm : u*v*w=0
  · rw [image_infty hg hm,Point.zero_def] at he
    contradiction
  rw [image_finite hg hm,Point.some.injEq] at he
  exact same_finite hn hm hf hg he.1 he.2

theorem orbit_image {x y z u v w : k} (hf : klein x y z=0) (hg : klein u v w=0)
    (he : Orbit x y z u v w) : image x y z hf=image u v w hg := by
  have scale : ∃ d : k, d≠0 ∧ u*v*w=d^3*(x*y*z) ∧
      U u v w=d^3*U x y z ∧ W u v w=d^3*W x y z := by
    rcases he with ⟨d,hd,rfl,rfl,rfl⟩|⟨d,hd,rfl,rfl,rfl⟩|⟨d,hd,rfl,rfl,rfl⟩ <;>
      refine ⟨d,hd,?_,?_,?_⟩ <;> (try simp only [W,U,V]) <;> ring
  obtain ⟨d,hd,ha,hb,hc⟩ := scale
  by_cases hn : x*y*z=0
  · rw [image_infty hf hn,image_infty hg (by rw [ha,hn,mul_zero])]
  have hm : u*v*w≠0 := ha.symm ▸ mul_ne_zero (pow_ne_zero 3 hd) hn
  rw [image_finite hf hn,image_finite hg hm,Point.some.injEq]
  unfold X Y
  rw [ha,hb,hc]
  constructor <;> field_simp

section
open Polynomial

omit [CharZero k] in
private theorem roots [IsAlgClosed k] (s t : k) :
    ∃ a b c : k, a*b*c=1 ∧ a+b+c=s ∧ a*b+b*c+c*a=t := by
  let p : Polynomial k := Polynomial.X^3-C s*Polynomial.X^2+C t*Polynomial.X-1
  have hp : p.natDegree=3 := by unfold p; compute_degree!
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [hp]; decide))
  let q : Polynomial k := Polynomial.X^2-C (s-a)*Polynomial.X+C (t-a*(s-a))
  have hq : q.natDegree=2 := by unfold q; compute_degree!
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (by rw [hq]; decide))
  simp only [IsRoot,p,q,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C,eval_one] at ha hb
  exact ⟨a,b,s-a-b,by linear_combination ha-a*hb,by ring,by linear_combination -hb⟩

end

private theorem cubic (x y : k) {a b c : k} (ha : a*b*c=1)
    (hx : x=3-4*(a+b+c)) (hy : y=4-12*(a+b+c)+8*(a*b+b*c+c*a))
    (he : y^2=x^3-35*x-98) : orient b c=0 ∨ orient c b=0 := by
  have hbc : b*c≠0 := fun hz => zero_ne_one (by rw [mul_assoc,hz,mul_zero] at ha; exact ha)
  have hb := (mul_ne_zero_iff.mp hbc).1
  have hc := (mul_ne_zero_iff.mp hbc).2
  have ha' : a=1/(b*c) := (eq_div_iff hbc).mpr (by rw [←mul_assoc]; exact ha)
  have h : 64*(orient b c*orient c b)=0 := by
    calc
      _ = (y^2-x^3+35*x+98)*b^3*c^3 := by
        rw [hx,hy,ha']
        unfold orient
        field_simp
        ring
      _ = 0 := by rw [he]; ring
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

private theorem realize {x y a b c : k} (p : (E k).Nonsingular x y)
    (ha : a*b*c=1) (hx : x=3-4*(a+b+c))
    (hy : y=4-12*(a+b+c)+8*(a*b+b*c+c*a)) (ho : orient b c=0) :
    ∃ u v w : k, ∃ hf : klein u v w=0, (u≠0 ∨ v≠0 ∨ w≠0) ∧
      image u v w hf=Point.some _ _ p := by
  have hbc : b*c≠0 := fun hz => zero_ne_one (by rw [mul_assoc,hz,mul_zero] at ha; exact ha)
  have hb := (mul_ne_zero_iff.mp hbc).1
  have hf : klein 1 b (b*c)=0 := by unfold klein; unfold orient at ho; linear_combination b*ho
  have hn : 1*b*(b*c)≠0 := by rw [one_mul]; exact mul_ne_zero hb hbc
  have ha' : 1/(b*c)=a := (div_eq_iff hbc).mpr (by rw [←mul_assoc,ha])
  have hc : b*c/b=c := by rw [mul_div_cancel_left₀ _ hb]
  obtain ⟨_,h1,h2⟩ := formulas hn
  rw [ha',div_one,hc] at h1 h2
  refine ⟨1,b,b*c,hf,Or.inl one_ne_zero,?_⟩
  rw [image_finite hf hn,Point.some.injEq]
  exact ⟨h1.trans hx.symm,h2.trans hy.symm⟩

theorem surjective [IsAlgClosed k] (P : (E k).Point) :
    ∃ u v w : k, ∃ hf : klein u v w=0, (u≠0 ∨ v≠0 ∨ w≠0) ∧ image u v w hf=P := by
  cases P with
  | zero =>
    exact ⟨1,0,0,by simp [klein],Or.inl one_ne_zero,image_infty _ (by simp)⟩
  | some x y p =>
    obtain ⟨a,b,c,ha,hb,hc⟩ := roots ((3-x)/4) ((y-3*x+5)/8)
    have hx : x=3-4*(a+b+c) := by rw [hb]; ring
    have hy : y=4-12*(a+b+c)+8*(a*b+b*c+c*a) := by rw [hb,hc]; ring
    have he : y^2=x^3-35*x-98 := by
      have h := (equation_iff x y).mp p.1
      dsimp only [E] at h
      linear_combination h
    rcases cubic x y ha hx hy he with h|h
    · exact realize p ha hx hy h
    · exact realize (b:=c) (c:=b) (a:=a) p (by linear_combination ha)
        (by linear_combination hx) (by linear_combination hy) h


section

omit [CharZero k] in
theorem differential_X (x y z : k) (hf : klein x y z=0) :
    ((2*x*y+z^2+y*z)*(x*y*z)-U x y z*(y*z))*(x^3+3*y^2*z)-
    ((x^2+2*y*z+x*z)*(x*y*z)-U x y z*(x*z))*(3*x^2*y+z^3)=
      (x+y+z)*z*W x y z*(x*y*z) := by
  unfold klein at hf
  unfold W U V
  linear_combination z*(x^2*y+3*x*y*z+x*z^2-3*y^2*z)*hf

omit [CharZero k] in
theorem differential_Y (x y z : k) (hf : klein x y z=0) :
    let dx := -3*(2*x*y+z^2+y*z)+2*(y^2+2*z*x)+4*y*z
    let dy := -3*(x^2+2*y*z+x*z)+2*(2*x*y+z^2)+4*x*z
    8*((dx*(x*y*z)-W x y z*(y*z))*(x^3+3*y^2*z)-
    (dy*(x*y*z)-W x y z*(x*z))*(3*x^2*y+z^3))=
      -(x+y+z)*z*(3*(7*(x*y*z)-4*U x y z)^2-35*(x*y*z)^2) := by
  unfold klein at hf
  dsimp only [W,U,V]
  linear_combination 8*z*(3*x^2*y+8*x^2*z-3*x*y*z+3*x*z^2+15*y^2*z)*hf

theorem fixed {x y z : k} (hf : klein x y z=0) (hn : x≠0 ∨ y≠0 ∨ z≠0) :
    Proj x y z y z x ↔ x+y+z=0 := by
  constructor
  · rintro ⟨d,_,hy,hz,hx⟩
    have hd : d≠1 := by
      intro h
      rw [h,one_mul] at hy hz
      rw [hz,hy] at hn hf
      have hx : x≠0 := by simpa using hn
      unfold klein at hf
      exact pow_ne_zero 4 hx (by linear_combination hf/3)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination -hy-hz-hx
  · intro hs
    have hz : z= -(x+y) := by linear_combination hs
    rw [hz] at hf hn ⊢
    unfold klein at hf
    have he : x^2+x*y+y^2=0 := sq_eq_zero_iff.mp (by linear_combination -hf)
    have hx : x≠0 := by
      intro hx
      rw [hx] at he hn
      have hy : y=0 := sq_eq_zero_iff.mp (by simpa using he)
      simp [hy] at hn
    have hy : y≠0 := by
      intro hy
      rw [hy] at he
      exact hx (sq_eq_zero_iff.mp (by simpa using he))
    refine ⟨y/x,div_ne_zero hy hx,(div_mul_cancel₀ _ hx).symm,?_,?_⟩
    · field_simp
      linear_combination -he
    · field_simp
      linear_combination he

end

end FctCubeSeven.Cyclic

namespace FctCubeSeven.Cyclic

open Octic

variable {k : Type} [Field k]

def A (t x y z : k) := t^6*(x^2*y)+t^3*(y^2*z)+t^5*(z^2*x)+x*y*z
def D (t : k) := 1+2*(t+t^2+t^4)
def B (d x y z : k) :=
  4*(x^3+y^3+z^3)+(3-d)*(U x y z-x*y*z)-(1+d)*V x y z+4*(d-1)*x*y*z

private def seventh (t : k) := t^6+t^5+t^4+t^3+t^2+t+1

private theorem seventh_vanish (t : k) (ht : t^7=1) (hn : t≠1) : seventh t=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold seventh
  linear_combination ht

theorem D_square (t : k) (ht : t^7=1) (hn : t≠1) : D t ^ 2= -7 := by
  have h := seventh_vanish t ht hn
  unfold seventh at h
  unfold D
  linear_combination (4*t^2-4*t+8)*h

theorem D_conjugate (t : k) (ht : t^7=1) (hn : t≠1) : D (t^3)= -D t := by
  have h := seventh_vanish t ht hn
  unfold seventh at h
  unfold D
  linear_combination (2*t^6-2*t^5+2)*h

theorem half_label (t x y z : k) (ht : t^7=1) (hf : klein x y z=0) :
    A t x y z ^ 2=x*y*z*Flex.label t x y z := by
  have h : U (t*x) (t^4*y) (t^2*z)=A t x y z := by
    unfold U A
    linear_combination (t^3*y^2*z+x*y*z)*ht
  have hp : (t*x)*(t^4*y)*(t^2*z)=x*y*z := by linear_combination x*y*z*ht
  have hi : ∀ a b c : k, klein a b c=0 →
      U a b c ^ 2=a*b*c*Flex.cubic a b c := by
    intro a b c ha
    unfold klein at ha
    unfold U Flex.cubic
    linear_combination (a*b+b*c+c*a)*ha
  rw [←h,hi _ _ _ ((Flex.diagonal t ht x y z).1.trans hf),hp]
  rfl

theorem square_touch (x y z : k) (hf : klein x y z=0) :
    (x+y+z)*U x y z=(x*y+y*z+z*x)^2 := by
  unfold U
  unfold klein at hf
  linear_combination hf

private def R (d a b c r : k) :=
  2*a^3+(d-1)*a^2*b-(d+1)*a^2*c+(d-1)*a^2*r-2*a*b*r-(d+1)*a*r^2

private def T (d a b c r : k) := R d a b c r+R d b c a r+R d c a b r+(d+5)*a*b*c+2*r^3

private def certificate (t a b c r : k) :=
  (t-1)*(t+1)*(t^6-t^5+t^4-t^3+t^2-t+1)*a^3+
  t*(t-1)*(t^8+t^7+t^3+t+1)*a^2*b+
  (t^11-t^10+t^7-t^5+t^4-t^3+1)*a^2*c+
  t*(t-1)*(t^3+t+1)*a^2*r+(t^6-t+1)*a*b*r+a*r^2

set_option maxHeartbeats 2200000 in
private theorem norm_three (t a b c r : k) (ht : t^7=1) (hn : t≠1) :
    2*(t^6*a+t^3*b+t^5*c+r)*(t^6*b+t^3*c+t^5*a+r)*(t^6*c+t^3*a+t^5*b+r)
      = T (D t) a b c r := by
  have h := seventh_vanish t ht hn
  have hh := congrArg (fun x => 2*(certificate t a b c r+certificate t b c a r+
      certificate t c a b r+(t-1)*(t^11+t^8+3*t^7+t^4+t^2+t+3)*a*b*c)*x) h
  dsimp only [certificate,seventh] at hh
  unfold T R D
  linear_combination hh

private theorem A_pair (t a b c r : k) (ht : t^7=1) :
    (t^2)^6*a+(t^2)^3*b+(t^2)^5*c+r=t^6*b+t^3*c+t^5*a+r := by
  linear_combination (t^5*a+t^3*c)*ht

private theorem orbit_norm (t x y z : k) (ht : t^7=1) (hn : t≠1) :
    2*A t x y z*A (t^2) x y z*A (t^4) x y z=
      T (D t) (x^2*y) (y^2*z) (z^2*x) (x*y*z) := by
  have ht2 : (t^2)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,ht,one_pow]
  unfold A
  rw [show t^4=(t^2)^2 by ring,A_pair t _ _ _ _ ht,A_pair (t^2) _ _ _ _ ht2,
    A_pair t _ _ _ _ ht]
  exact norm_three _ _ _ _ _ ht hn

private def R₁ (a b c r : k) := a^2*b-a^2*c+a^2*r-a*r^2
private def aux (d x y z : k) :=
  16*x^5*y^3-16*x^5*y*z^2+(6*d-34)*x^4*y^3*z-16*x^4*y^2*z^2+
    (8*d+8)*x^4*y*z^3+(18-6*d)*x^3*y^3*z^2

set_option maxHeartbeats 3200000 in
private theorem bridge (d x y z : k) (hf : klein x y z=0) (hd : d^2= -7) :
    (8*U x y z-(21+d)*(x*y*z))*T d (x^2*y) (y^2*z) (z^2*x) (x*y*z)
      =(x*y*z)^2*B d x y z ^ 2 := by
  let a := x^2*y
  let b := y^2*z
  let c := z^2*x
  let r := x*y*z
  let e := R₁ a b c r+R₁ b c a r+R₁ c a b r+a*b*c
  have h := congrArg (fun w => (aux d x y z+aux d y z x+aux d z x y)*w) hf
  have h' := congrArg (fun w => w*r*(e+r*(-(U x y z-r)-V x y z+4*r)^2)) hd
  dsimp only [klein,aux] at h
  dsimp only [e,R₁,U,V,a,b,c,r] at h'
  unfold B U V T R
  linear_combination h-h'

theorem square_class (t x y z : k) (ht : t^7=1) (hn : t≠1) (hf : klein x y z=0) :
    2*(8*U x y z-(21+D t)*(x*y*z))*A t x y z*A (t^2) x y z*A (t^4) x y z=
      (x*y*z)^2*B (D t) x y z ^ 2 := by
  rw [←bridge (D t) x y z hf (D_square t ht hn),←orbit_norm t x y z ht hn]
  ring

theorem conjugate_class (t x y z : k) (ht : t^7=1) (hn : t≠1) (hf : klein x y z=0) :
    2*(8*U x y z-(21-D t)*(x*y*z))*A (t^3) x y z*A (t^6) x y z*A (t^5) x y z=
      (x*y*z)^2*B (-D t) x y z ^ 2 := by
  have ht3 : (t^3)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,ht,one_pow]
  have hn3 : t^3≠1 := by
    intro h
    apply hn
    linear_combination ht-t*(t^3+1)*h
  have h := square_class (t^3) x y z ht3 hn3 hf
  rw [D_conjugate t ht hn,show (t^3)^2=t^6 by ring,show (t^3)^4=t^5 by
    linear_combination t^5*ht,←sub_eq_add_neg] at h
  exact h

section
variable [CharZero k]

theorem A_ne [IsAlgClosed k] (t x y z : k) (ht : t^7=1)
    (hf : klein x y z=0) (hh : phi6 x y z ≠ 0) : A t x y z ≠ 0 := by
  let j := phi14 x y z ^ 3 / phi6 x y z ^ 7
  have hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7 :=
    (div_mul_cancel₀ _ (pow_ne_zero _ hh)).symm
  have he := Flex.companions x y z j hf hh hj t ht
  change Flex.IsParam j (Flex.label t x y z ^2 / phi6 x y z) at he
  intro ha
  have hv := half_label t x y z ht hf
  rw [ha,zero_pow (by decide),eq_comm] at hv
  have hq := (mul_eq_zero.mp hv).resolve_left (Flex.no_zero _ _ _ hf hh)
  norm_num [Flex.IsParam,hq] at he

theorem rational_torsion (x y z : k) (_hn : x*y*z≠0) :
    X x y z-7= -(A 1 x y z/(x*y*z))*2^2 := by
  simp only [X,A,U,one_pow,one_mul]
  field_simp
  ring

private theorem square_ratio (u r d p b : k) (hr : r≠0) (hp : p≠0)
    (he : 2*(8*u-(21+d)*r)*p=r^2*b^2) :
    7-4*u/r+(7+d)/2= -(p/r^3)*(r^2*b/(2*p))^2 := by
  field_simp
  linear_combination -he

theorem torsion_class (t x y z : k) (ht : t^7=1) (hn : t≠1) (hf : klein x y z=0)
    (hr : x*y*z≠0) (hp : A t x y z*A (t^2) x y z*A (t^4) x y z≠0) :
    let p := A t x y z*A (t^2) x y z*A (t^4) x y z
    X x y z+(7+D t)/2= -(p/(x*y*z)^3)*((x*y*z)^2*B (D t) x y z/(2*p))^2 := by
  apply square_ratio _ _ _ _ _ hr hp
  linear_combination square_class t x y z ht hn hf

theorem conjugate_torsion (t x y z : k) (ht : t^7=1) (hn : t≠1) (hf : klein x y z=0)
    (hr : x*y*z≠0) (hp : A (t^3) x y z*A (t^6) x y z*A (t^5) x y z≠0) :
    let p := A (t^3) x y z*A (t^6) x y z*A (t^5) x y z
    X x y z+(7-D t)/2= -(p/(x*y*z)^3)*((x*y*z)^2*B (-D t) x y z/(2*p))^2 := by
  rw [sub_eq_add_neg]
  apply square_ratio _ _ _ _ _ hr hp
  rw [←sub_eq_add_neg]
  linear_combination conjugate_class t x y z ht hn hf

end

end FctCubeSeven.Cyclic
namespace FctCubeSeven.Cyclic

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {k : Type} [Field k]

noncomputable def character : (E k).Point → k
  | .zero => 1
  | .some x _ _ => if x=7 then 1 else -1

noncomputable def radical : (E k).Point → k
  | .zero => 0
  | .some x y _ => ((x-7)^2-112)/(2*y)

noncomputable def torsionX : (E k).Point → k
  | .zero => 0
  | .some x _ _ => x-7

private theorem affine {x y : k} (p : (E k).Nonsingular x y) :
    y^2=x^3-35*x-98 := by
  have h := (equation_iff x y).mp p.1
  dsimp only [E] at h
  linear_combination h

variable [CharZero k] [DecidableEq k]

private theorem torsion_iff {x y : k} (p : (E k).Nonsingular x y) :
    (2:ℕ) • Point.some _ _ p=0 ↔ y=0 := by
  rw [two_smul]
  constructor
  · intro h
    by_cases hq : y=(E k).negY x y
    · dsimp only [E,negY] at hq
      linear_combination hq/2
    rw [Point.add_self_of_Y_ne hq] at h
    exact (Point.some_ne_zero _ h).elim
  · intro h
    apply Point.add_self_of_Y_eq
    simp [E,negY,h]

theorem radical_sq (Q : (E k).Point) :
    radical Q ^ 2=torsionX ((2:ℕ) • Q) := by
  cases Q with
  | zero => rw [← Point.zero_def,smul_zero,Point.zero_def]; simp [radical,torsionX]
  | some x y p =>
    by_cases hy : y=0
    · rw [(torsion_iff p).mpr hy,Point.zero_def]
      simp [radical,torsionX,hy]
    have hn : y ≠ (E k).negY x y := by
      intro h
      exact hy ((torsion_iff p).mp (by rw [two_smul,Point.add_self_of_Y_eq h]))
    rw [two_smul,Point.add_self_of_Y_ne hn]
    dsimp only [radical,torsionX]
    rw [addX_self_of_Y_ne p.1 hn]
    dsimp only [E,b₂,b₄,b₆,b₈]
    have hv : 4*x^3+(0^2+4*0)*x^2+2*(2*(-35)+0*0)*x+(0^2+4*(-98))=(2*y)^2 := by
      linear_combination -4*affine p
    rw [hv]
    field_simp
    linear_combination 28*affine p

omit [DecidableEq k] in
private theorem roots_equation {t : k} (p : (E k).Nonsingular t 0) :
    (t=7 ∨ t^2+7*t+14=0) ∧ 3*t^2-35≠0 := by
  have h := affine p
  have he : (t-7)*(t^2+7*t+14)=0 := by linear_combination -h
  rw [mul_eq_zero,sub_eq_zero] at he
  refine ⟨he,?_⟩
  intro hd
  have ht : t= -21/5 := by linear_combination (3*h+t*hd)/70
  rw [ht] at hd
  norm_num at hd

private theorem add_root {t x y : k} (p : (E k).Nonsingular x y)
    (q : (E k).Nonsingular t 0) (hy : y≠0) :
    radical (Point.some _ _ p+Point.some _ _ q)=
      character (Point.some _ _ q)*radical (Point.some _ _ p) := by
  have he := affine p
  have ht := affine q
  obtain ⟨hq,hd⟩ := roots_equation q
  have hx : x≠t := by
    intro h
    apply hy
    rw [h] at he
    exact sq_eq_zero_iff.mp (by linear_combination he-ht)
  have hr := sub_ne_zero.mpr hx
  let m := (E k).slope x t y 0
  have hm : m=y/(x-t) := by rw [show m=_ from slope_of_X_ne hx,sub_zero]
  have hX : (E k).addX x t m=t+(3*t^2-35)/(x-t) := by
    dsimp only [addX,E]
    rw [hm]
    field_simp
    linear_combination he-ht
  have hY : (E k).addY x t y m= -(3*t^2-35)*y/(x-t)^2 := by
    rw [addY,negAddY,negY,hX,hm]
    dsimp only [E]
    field_simp
    ring
  rw [Point.add_some (fun hc => hx hc.1)]
  dsimp only [radical,character]
  rw [hX,hY]
  by_cases h7 : t=7
  · rw [ite_eq_left h7]
    field_simp
    rw [h7]
    ring
  rw [ite_eq_right h7]
  have hp := hq.resolve_left h7
  generalize hD : 3*t^2-35=d at hd ⊢
  field_simp
  rw [← hD]
  linear_combination 2*(-2*t^2-2*t*x+x^2+35)*hp

theorem radical_action (P T : (E k).Point) (ht : (2:ℕ) • T=0) :
    radical (P+T)=character T*radical P := by
  by_cases hp : (2:ℕ) • P=0
  · have h : ∀ Q : (E k).Point, (2:ℕ) • Q=0 → radical Q=0 := by
      intro Q hq
      apply sq_eq_zero_iff.mp
      rw [radical_sq,hq,Point.zero_def]
      rfl
    rw [h P hp,h (P+T) (by rw [smul_add,hp,ht,zero_add]),mul_zero]
  cases P with
  | zero => exact (hp (by rw [←Point.zero_def,smul_zero])).elim
  | some x y p =>
    cases T with
    | zero => rw [←Point.zero_def,add_zero]; exact (one_mul _).symm
    | some t u q =>
      have hu := (torsion_iff q).mp ht
      subst u
      exact add_root p q (fun hy => hp ((torsion_iff p).mpr hy))

theorem character_add [IsAlgClosed k] (T S : (E k).Point)
    (ht : (2:ℕ) • T=0) (hs : (2:ℕ) • S=0) :
    character (T+S)=character T*character S := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-98:k) (by decide : 0<2)
  have hn : y≠0 := by intro h; rw [h] at hy; norm_num at hy
  have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
  have h : (E k).Nonsingular 0 y := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination hy
  let Q := Point.some _ _ h
  have hq : radical Q ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hn)
  apply mul_right_cancel₀ hq
  rw [←radical_action Q (T+S) (by rw [smul_add,ht,hs,zero_add]),←add_assoc,
    radical_action _ S hs,radical_action _ T ht]
  ring

end FctCubeSeven.Cyclic

namespace FctCubeSeven.Cyclic

open WeierstrassCurve WeierstrassCurve.Affine Octic

variable {k : Type} [Field k]

private theorem swap_U (x y z t : k) (ht : t^3+t^2-2*t-1=0) :
    U (Flex.row t x y z) (Flex.row t z x y) (Flex.row t y z x)=Flex.d t ^3*U x y z := by
  let a := U x y z-x*y*z
  let b := V x y z
  let r := x*y*z
  let q := x^3+y^3+z^3
  have he := congrArg (fun w => w*(t^3*(a-b)+t^2*(-a+2*b-3*r)+t*(-b+3*r)-q+4*a-3*b)) ht
  dsimp only [a,b,r,q,U,V] at he
  unfold U Flex.row Flex.d
  linear_combination he

set_option maxHeartbeats 900000 in
private theorem swap_W (x y z t : k) (ht : t^3+t^2-2*t-1=0) :
    W (Flex.row t x y z) (Flex.row t z x y) (Flex.row t y z x)=Flex.d t ^3*W x y z := by
  let a := U x y z-x*y*z
  let b := V x y z
  let r := x*y*z
  let q := x^3+y^3+z^3
  have he := congrArg (fun w => w*(-5*t^3*(a-b)+t^2*(2*q+5*a-10*b+9*r)+
    t*(-2*q+5*b-9*r)+q-20*a+15*b+12*r)) ht
  dsimp only [a,b,r,q,U,V] at he
  unfold W U V Flex.row Flex.d
  linear_combination he

variable [CharZero k]

theorem at_seven : (E k).Nonsingular 7 0 := by
  have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
  apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  norm_num [equation_iff,E]

noncomputable def T₀ (k : Type) [Field k] [CharZero k] := Point.some _ _ (at_seven (k:=k))

private theorem image_seven {x y z : k} (hf : klein x y z=0) (hh : x*y*z≠0)
    (hu : U x y z=0) : image x y z hf=T₀ k := by
  have hx : X x y z=7 := by simp [X,hu]
  have hy : Y x y z=0 := by
    have he := equation hf hh
    rw [hx] at he
    exact sq_eq_zero_iff.mp (by linear_combination he)
  rw [image_finite hf hh,T₀,Point.some.injEq]
  exact ⟨hx,hy⟩

variable [DecidableEq k]

theorem torsion_seven : (2:ℕ) • T₀ k=0 := (torsion_iff at_seven).mpr rfl

private theorem exchange {x y u v : k} (p : (E k).Nonsingular x y)
    (q : (E k).Nonsingular u v) (h : x≠7)
    (hu : u=7+112/(x-7)) (hv : v=112*y/(x-7)^2) :
    Point.some _ _ q=T₀ k-Point.some _ _ p := by
  rw [sub_eq_add_neg,add_comm,Point.neg_some,T₀,Point.add_some (fun e => h e.1),Point.some.injEq]
  have hr := sub_ne_zero.mpr h
  let m := (E k).slope x 7 ((E k).negY x y) 0
  have hm : m= -y/(x-7) := by simp [m,slope_of_X_ne h,negY,E]
  have he : (E k).addX x 7 m=u := by
    rw [hu,hm]
    dsimp only [addX,E]
    field_simp
    linear_combination affine p
  refine ⟨he.symm,?_⟩
  change v=(E k).addY x 7 ((E k).negY x y) m
  rw [addY,negAddY,negY,he,hm,hu,hv]
  dsimp only [negY,E]
  field_simp
  ring

omit [DecidableEq k] in
private theorem switch_finite (r h u w : k) (hs : 7*r*h≠0)
    (dh : k) (hc : 7*r*h=dh*u^2) :
    7-4*u/h≠7 ∧ 7-4*(dh*u)/r=7+112/((7-4*u/h)-7) ∧
    4*(dh*w)/r=112*(4*w/h)/((7-4*u/h)-7)^2 := by
  have hu : u≠0 := by intro he; rw [he,zero_pow (by decide),mul_zero] at hc; exact hs hc
  obtain ⟨⟨_,hr⟩,hh⟩ := (show ((7:k)≠0 ∧ r≠0) ∧ h≠0 by simpa only [mul_ne_zero_iff] using hs)
  have he : 7-4*u/h-7= -(4*u/h) := by ring
  rw [he]
  refine ⟨?_,?_,?_⟩
  · exact sub_ne_zero.mp (he.symm ▸ neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hu) hh))
  · field_simp
    linear_combination 16*hc
  · field_simp
    linear_combination -16*w*hc

theorem swap {x y z : k} (t : k) (ht : t^3+t^2-2*t-1=0) (hf : klein x y z=0)
    (hn : x≠0 ∨ y≠0 ∨ z≠0) :
    let u := Flex.row t x y z
    let v := Flex.row t z x y
    let w := Flex.row t y z x
    ∃ hg : klein u v w=0, image u v w hg=T₀ k-image x y z hf := by
  let u := Flex.row t x y z
  let v := Flex.row t z x y
  let w := Flex.row t y z x
  have hg : klein u v w=0 := by rw [show klein u v w=_ from Flex.klein_row t ht x y z,hf,mul_zero]
  refine ⟨hg,?_⟩
  change image u v w hg=_
  have hd : Flex.d t ^3≠0 := pow_ne_zero _ (Flex.d_ne t ht)
  have he : 7*(u*v*w)=Flex.d t^3*Flex.cubic x y z := Flex.triple t ht x y z
  have hu : U u v w=Flex.d t^3*U x y z := swap_U x y z t ht
  have hw : W u v w=Flex.d t^3*W x y z := swap_W x y z t ht
  have hp : 7*(u*v*w)*(x*y*z)=Flex.d t^3*U x y z^2 := by
    rw [he]
    have h0 := half_label 1 x y z (by simp) hf
    rw [Flex.label_one,show A 1 x y z=U x y z by simp [A,U]] at h0
    rw [h0]
    ring
  by_cases h : x*y*z=0
  · have hc : Flex.cubic x y z≠0 := by
      rcases axes hf h hn with ⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩ <;>
        simp [Flex.cubic,hx]
    have hr : u*v*w≠0 := fun hz => (mul_ne_zero hd hc) (by rw [←he,hz,mul_zero])
    rw [image_infty hf h,sub_zero]
    apply image_seven hg hr
    rw [hu]
    rcases axes hf h hn with ⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩|⟨hx,rfl,rfl⟩ <;> simp [U]
  by_cases r : u*v*w=0
  · rw [r,mul_zero,zero_mul] at hp
    have hc := sq_eq_zero_iff.mp ((mul_eq_zero.mp hp.symm).resolve_left hd)
    rw [image_infty hg r,image_seven hf h hc,sub_self]
  have hs := mul_ne_zero (mul_ne_zero (by norm_num : (7:k)≠0) r) h
  obtain ⟨hx,hi,hj⟩ := switch_finite _ _ _ (W x y z) hs _ hp
  rw [image_finite hg r,image_finite hf h]
  apply exchange _ _ hx
  · unfold X
    rw [hu]
    exact hi
  · unfold Y
    rw [hw]
    exact hj

end FctCubeSeven.Cyclic

/-!
The stable line at seven for the elliptic cyclic quotient of the Klein quartic.
The auxiliary cubic is checked by tangents, independently of a factorization
of the division polynomial. The torsion bound uses FnsTwistsAtTwo.
-/
namespace FctCubeSeven.Cyclic.Seven

open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {k : Type} [Field k] [CharZero k]

def m (t : k) := t^3+7*t^2-21*t-91
def u (x : k) := (-x^2-6*x+7)/4
def v (x : k) := (x^2+2*x-47)/16
def w (x : k) := (x^2+2*x-35)/4
def r (x : k) := (-x^2-4*x+29)/8

private theorem twice {x y : k} (p : (E k).Nonsingular x y) (hm : m x=0) :
    ∃ q : (E k).Nonsingular (u x) (v x*y),
      (2:ℕ) • Point.some _ _ p = Point.some _ _ q := by
  have hy : y^2=x^3-35*x-98 := by
    have h := (equation_iff x y).mp p.1
    dsimp only [E] at h
    linear_combination h
  have hn : y ≠ (E k).negY x y := by
    intro h
    dsimp only [negY,E] at h
    have h0 : y=0 := by linear_combination h/2
    rw [h0] at hy
    unfold m at hm
    have h1 : (896:k)=0 := by
      linear_combination -(x^2+4*x-37)*hy-(x^2-3*x-30)*hm
    norm_num at h1
  have hc : y ≠ 0 := by
    intro h
    apply hn
    simp [negY,E,h]
  have hd : (E k).slope x x y y=(3*x^2-35)/(2*y) := by
    rw [slope_of_Y_ne rfl hn]
    dsimp only [E,negY]
    congr 1 <;> ring
  have hx : (E k).addX x x ((E k).slope x x y y)=u x := by
    rw [hd]
    dsimp only [E,addX]
    rw [div_pow]
    have e : (3*x^2-35)^2/(2*y)^2=u x+2*x := by
      apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hc))).mpr
      rw [mul_pow,hy]
      unfold m at hm
      unfold u
      linear_combination (x^2-21)*hm
    rw [e]
    ring
  have hz : (E k).addY x x y ((E k).slope x x y y)=v x*y := by
    rw [addY,negY,negAddY,hx,hd]
    dsimp only [E]
    have e : (3*x^2-35)/(2*y)*(x-u x)=(v x+1)*y := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (mul_ne_zero two_ne_zero hc)).mpr
      unfold m at hm
      unfold u v
      linear_combination -2*((x^2+2*x-47)/16+1)*hy-(x^2-11*x-28)*hm/8
    linear_combination e
  refine ⟨by rw [←hx,←hz]; exact nonsingular_add p p (fun h => hn h.2),?_⟩
  rw [two_smul,Point.add_self_of_Y_ne hn,Point.some.injEq]
  exact ⟨hx,hz⟩

private theorem cycle {x y : k} (p : (E k).Nonsingular x y) (hm : m x=0) :
    ∃ q : (E k).Nonsingular (u x) (v x*y), ∃ t : (E k).Nonsingular (w x) (r x*y),
      (2:ℕ) • Point.some _ _ p = Point.some _ _ q ∧
      (4:ℕ) • Point.some _ _ p = Point.some _ _ t ∧
      (7:ℕ) • Point.some _ _ p = 0 := by
  obtain ⟨q,hq⟩ := twice p hm
  have hu : m (u x)=0 := by
    unfold m at hm
    unfold m u
    linear_combination (-x^3-11*x^2-3*x+71)*hm/64
  have hw : m (w x)=0 := by
    unfold m at hm
    unfold m w
    linear_combination (x^3-x^2-37*x+29)*hm/64
  have ht : ∃ t : (E k).Nonsingular (w x) (r x*y),
      (2:ℕ) • Point.some _ _ q = Point.some _ _ t := by
    have ex : u (u x)=w x := by
      unfold m at hm
      unfold u w
      linear_combination -(x+5)*hm/64
    have ey : v (u x)*(v x*y)=r x*y := by
      unfold m at hm
      unfold u v r
      linear_combination y*(x^3+7*x^2-37*x-171)*hm/4096
    have ht := twice q hu
    rw [ex,ey] at ht
    exact ht
  obtain ⟨t,ht⟩ := ht
  have h8 : (2:ℕ) • Point.some _ _ t=Point.some _ _ p := by
    obtain ⟨p',he⟩ := twice t hw
    rw [he,Point.some.injEq]
    unfold m at hm
    constructor
    · unfold u w
      linear_combination (3-x)*hm/64
    · unfold v r w
      linear_combination y*(-x^3-x^2+57*x-39)*hm/2048
  have h4 : (4:ℕ) • Point.some _ _ p = Point.some _ _ t := by
    rw [show (4:ℕ)=2*2 by rfl,mul_smul,hq,ht]
  refine ⟨q,t,hq,h4,?_⟩
  rw [←h4,←mul_smul,show (2:ℕ)*4=7+1 by rfl,add_smul,one_smul] at h8
  exact add_right_cancel (h8.trans (zero_add _).symm)

omit [CharZero k] in
private theorem via_x {x y z : k} (p : (E k).Nonsingular x y)
    (q : (E k).Nonsingular x z) (Q : (E k).Point) (hQ : (7:ℕ) • Q=0)
    (n : ℕ) (hn : n ≤ 7) (h : n • Q=Point.some _ _ q) :
    ∃ a : ℕ, Point.some _ _ p=a • Q := by
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
      (P:=Point.some _ _ p) (Q:=Point.some _ _ q) rfl with hp|hp
  · exact ⟨n,hp.trans h.symm⟩
  · refine ⟨7-n,?_⟩
    rw [hp,← h,sub_nsmul _ hn,hQ,zero_add]

private theorem line {x y : k} (p : (E k).Nonsingular x y) (hm : m x=0) :
    (7:ℕ) • Point.some _ _ p=0 ∧
    ∀ a b : k, ∀ q : (E k).Nonsingular a b, m a=0 →
      ∃ n : ℕ, Point.some _ _ q=n • Point.some _ _ p := by
  obtain ⟨q,t,hq,ht,h7⟩ := cycle p hm
  refine ⟨h7,?_⟩
  intro a b Q ha
  have h : (a-x)*(a-u x)*(a-w x)=0 := by
    unfold m at hm ha
    unfold u w
    linear_combination ha+(x^2+(1-a)*x-a-16)*hm/16
  simp only [mul_eq_zero,sub_eq_zero] at h
  rcases h with (rfl|rfl)|rfl
  · exact via_x Q p _ h7 1 (by decide) (one_smul _ _)
  · exact via_x Q q _ h7 2 (by decide) hq
  · exact via_x Q t _ h7 4 (by decide) ht

open Polynomial

private theorem good : (E k).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E,Δ,b₂,b₄,b₆,b₈])⟩

variable [IsAlgClosed k]

theorem stable :
    ∃ x y : k, ∃ p : (E k).Nonsingular x y, m x=0 ∧
      (7:ℕ) • Point.some _ _ p=0 ∧
      ∀ a b : k, ∀ q : (E k).Nonsingular a b, m a=0 →
        ∃ n : ℕ, Point.some _ _ q=n • Point.some _ _ p := by
  let g : Polynomial k := Polynomial.X^3+7*Polynomial.X^2-21*Polynomial.X-91
  have hg : g.natDegree=3 := by unfold g; compute_degree!
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g (degree_ne_of_natDegree_ne (by rw [hg]; decide))
  have hma : m a=0 := by simpa [m,IsRoot,g] using ha
  let : (E k).IsElliptic := good
  obtain ⟨b,hb⟩ := TorsionCount.exists_point (W:=E k) rfl rfl a
  exact ⟨a,b,hb,hma,line hb hma⟩

private noncomputable def killed (k : Type) [Field k] : AddSubgroup (E k).Point :=
  ((7 : ℕ) • AddMonoidHom.id (E k).Point).ker

private theorem bound :
    ∃ S : Finset (E k).Point, S.card ≤ 49 ∧ ∀ P : killed k, P.val ∈ S := by
  have e₁ : (E k).a₁ = 0 := rfl
  have e₃ : (E k).a₃ = 0 := rfl
  have h₇ : ((7 : ℤ) : k) ≠ 0 := by norm_num
  have hn : ¬ Even (7 : ℤ) := by decide
  let Xs := ((E k).preΨ 7).roots.toFinset
  have hs : Xs.card ≤ 24 := by
    have hcard : Xs.card ≤ ((E k).preΨ 7).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    rw [(E k).natDegree_preΨ h₇, ite_eq_right hn] at hcard
    exact hcard
  let : (E k).IsElliptic := good
  choose y hy using TorsionCount.exists_point e₁ e₃
  let f : k → (E k).Point := fun x => Point.some x (y x) (hy x)
  refine ⟨insert 0 ((Xs.image f) ∪ (Xs.image fun x => -f x)), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h := Finset.card_union_le (Xs.image f) (Xs.image fun x => -f x)
    have ha : (Xs.image f).card ≤ 24 := Finset.card_image_le.trans hs
    have hb : (Xs.image fun x => -f x).card ≤ 24 := Finset.card_image_le.trans hs
    omega
  · rintro ⟨(_ | ⟨x,z,hz⟩), he⟩
    · exact Finset.mem_insert_self _ _
    have h0 := (TorsionCount.smul_eq_zero_iff_ΨSq e₁ e₃ hz 7).mp he
    have hx : x ∈ Xs := by
      unfold Xs
      rw [Multiset.mem_toFinset,
        mem_roots ((E k).preΨ_ne_zero h₇), IsRoot]
      change ((E k).ΨSq 7).eval x = 0 at h0
      rw [WeierstrassCurve.ΨSq, ite_eq_right hn, mul_one, eval_pow, pow_eq_zero_iff two_ne_zero] at h0
      exact h0
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_union]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some x z hz) (Q := f x) rfl with eq | eq
    · exact Or.inl (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)


section
variable {G : Type} [AddCommGroup G] [Module (ZMod 7) G] [Fintype G]

private theorem difference (hcard : Fintype.card G ≤ 49)
    (P : G) (hp : P≠0) (A B : G →+ G) (a b : ZMod 7)
    (ha : A P=a • P) (hb : B P=b • P) (Q : G) :
    ∃ c : ZMod 7, A (B Q)=B (A Q)+c • P := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h : ∃ t : ZMod 7, Q=t • P
  · obtain ⟨t,rfl⟩ := h
    refine ⟨0,?_⟩
    simp only [zero_smul,add_zero,ZMod.map_smul,hb,ha,smul_smul]
    congr 1
    ac_rfl
  let f : ZMod 7 × ZMod 7 → G := fun w => w.1 • P+w.2 • Q
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ he
    change i • P+j • Q=u • P+v • Q at he
    have ht : j=v := by
      by_contra hn
      apply h
      refine ⟨(j-v)⁻¹*(u-i),?_⟩
      have hh : (j-v) • Q=(u-i) • P := by
        rw [sub_smul,sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,he])
      rw [mul_smul,←hh,inv_smul_smul₀ (sub_ne_zero.mpr hn)]
    subst v
    have hi := add_right_cancel he
    have hm : (i-u) • P=0 := by rw [sub_smul,hi,sub_self]
    have hu := sub_eq_zero.mp ((smul_eq_zero.mp hm).resolve_right hp)
    rw [hu]
  have hc : Fintype.card (ZMod 7 × ZMod 7)=Fintype.card G := by
    have hl := Fintype.card_le_of_injective f hf
    have hd : Fintype.card (ZMod 7 × ZMod 7)=49 := by rw [Fintype.card_prod,ZMod.card]
    omega
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩).surjective
  obtain ⟨⟨u,v⟩,hu⟩ := hs (A Q)
  obtain ⟨⟨w,x⟩,hw⟩ := hs (B Q)
  change u • P+v • Q=A Q at hu
  change w • P+x • Q=B Q at hw
  refine ⟨w*a+x*u-u*b-v*w,?_⟩
  rw [←hw,←hu]
  simp only [map_add,ZMod.map_smul,ha,hb,←hu,←hw,smul_add,smul_smul,sub_smul,add_smul,
    mul_comm v x]
  abel

private theorem nilpotent (hcard : Fintype.card G ≤ 49)
    (P : G) (hp : P≠0) (A B C : G →+ G) (a b : ZMod 7)
    (ha : A P=a • P) (hb : B P=b • P)
    (hi : Function.Injective (fun Q : G => B (A Q)))
    (h : ∀ Q, C (B (A Q))=A (B Q)) (Q : G) :
    C^[7] Q=Q := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hn : a*b≠0 := by
    intro hn
    apply hp
    apply hi
    change B (A P)=B (A 0)
    rw [ha,ZMod.map_smul,hb,smul_smul,hn,zero_smul,map_zero,map_zero]
  have hc : C P=P := by
    have hh := h P
    simp only [ZMod.map_smul,ha,hb,smul_smul,mul_comm b a] at hh
    have := congrArg (fun T : G => (a*b)⁻¹ • T) hh
    simpa only [inv_smul_smul₀ hn] using this
  obtain ⟨R,rfl⟩ := Finite.surjective_of_injective hi Q
  obtain ⟨c,he⟩ := difference hcard P hp A B a b ha hb R
  have hf (n : ℕ) : C^[n] (B (A R))=B (A R)+((n:ZMod 7)*c) • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_add,h,he,ZMod.map_smul,hc,Nat.cast_succ,add_mul,
        one_mul,add_smul]
      abel
  simpa only [show ((7:ℕ):ZMod 7)=0 by decide,zero_mul,zero_smul,add_zero] using hf 7

end

private noncomputable def restrict (A : (E k).Point →+ (E k).Point) :
    killed k →+ killed k where
  toFun := fun P => ⟨A P.val, show (7:ℕ) • A P.val=0 by
    rw [←map_nsmul,show (7:ℕ) • P.val=0 from P.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero A)
  map_add' := fun _ _ => Subtype.ext (map_add A _ _)

def Preserves (A : (E k).Point →+ (E k).Point) : Prop :=
  ∀ x y : k, ∀ p : (E k).Nonsingular x y, m x=0 →
    ∃ u v : k, ∃ q : (E k).Nonsingular u v, m u=0 ∧ A (Point.some _ _ p)=Point.some _ _ q

omit [IsAlgClosed k] in
theorem preserves_of_field (A : (E k).Point →+ (E k).Point) (σ : k →+* k)
    (h : ∀ x y : k, ∀ p : (E k).Nonsingular x y, ∃ q : (E k).Nonsingular (σ x) (σ y),
      A (Point.some _ _ p)=Point.some _ _ q) : Preserves A := by
  intro x y p hx
  obtain ⟨q,hq⟩ := h x y p
  refine ⟨σ x,σ y,q,?_,hq⟩
  simpa only [m,map_add,map_sub,map_ofNat,map_mul,map_pow,map_zero] using congrArg σ hx

set_option maxHeartbeats 800000 in
theorem commutator (A B C : (E k).Point →+ (E k).Point)
    (ha : Preserves A) (hb : Preserves B)
    (hi : Function.Injective (fun Q => B (A Q)))
    (h : ∀ Q, C (B (A Q))=A (B Q)) (Q : (E k).Point) (hQ : (7:ℕ) • Q=0) :
    C^[7] Q=Q := by
  let : Module (ZMod 7) (killed k) :=
    AddCommGroup.zmodModule (fun P : killed k => show (7:ℕ) • P=0 from Subtype.ext P.property)
  obtain ⟨S,hs,hsub⟩ := bound (k:=k)
  let f : killed k → S := fun P => ⟨P.val,hsub P⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
  let : Fintype (killed k) := Fintype.ofInjective f inj
  have hc : Fintype.card (killed k) ≤ 49 := by
    have h₀ := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe] at h₀
    exact h₀.trans hs
  obtain ⟨x,y,p,hx,h7,hline⟩ := stable (k:=k)
  let P : killed k := ⟨Point.some _ _ p,h7⟩
  let R : killed k := ⟨Q,hQ⟩
  have hP : P ≠ 0 := by
    intro he
    exact Point.some_ne_zero p (congrArg Subtype.val he)
  have hL (U : (E k).Point →+ (E k).Point) (hu : Preserves U) :
      ∃ a : ZMod 7, restrict U P=a • P := by
    obtain ⟨u,v,q,hm,hq⟩ := hu x y p hx
    obtain ⟨n,hn⟩ := hline u v q hm
    refine ⟨(n:ZMod 7),?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact Subtype.ext (hq.trans hn)
  obtain ⟨a,hA⟩ := hL A ha
  obtain ⟨b,hB⟩ := hL B hb
  have hR := nilpotent hc P hP (restrict A) (restrict B) (restrict C) a b hA hB
    (fun _ _ eq => Subtype.ext (hi (congrArg Subtype.val eq)))
    (fun T => Subtype.ext (h T.val)) R
  have hpow (n : ℕ) : ((restrict C)^[n] R).val=C^[n] Q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg C ih
  rw [←hpow,hR]

end FctCubeSeven.Cyclic.Seven

/-!
A group ring certificate for the cyclic triangle quotients of the
Klein quartic in Poonen, Schaefer and Stoll. Nineteen three-term
orbit sums give three copies of the identity pointwise. Equality
is checked on three flex labels, then lifted by rigidity.
-/
namespace FctCubeSeven.TripleTrace
open Matrix Octic Octic.Flex

inductive Step
  | d
  | e
  | h
  | k
  | s

open Step
abbrev Word := List Step

def nextLabel : Step → Idx → Idx
  | .d => shift 1
  | .e => shift 6
  | .h => twice
  | .k => twice ∘ twice
  | .s => reverseIndex

def act : Word → Idx → Idx
  | [],i => i
  | a::w,i => act w (nextLabel a i)

def serial (w : Word) := (act w none,act w (some 0),act w (some 1))

variable {G : Type} [AddCommGroup G]

def pos (r : Word → Word → G) :=
  r [s] [] +
  r [d,s,d] [e,e] +
  r [h,d] [d,s,d,s] +
  r [h,d,s,d] [e] +
  r [d] [e,s,e,k] +
  r [k,d,s,d] [e,k] +
  r [d,d] [e,s,e] +
  r [h,e] [d,k] +
  r [e,e] [d,d] +
  r [e] [d]

def neg (r : Word → Word → G) :=
  r [d,k,s,d] [e,s,d,k] +
  r [e,s,d] [e,s,d,k,d] +
  r [s,e,s,d,d] [e,s,d] +
  r [d,d,s,e] [d,k,s,e] +
  r [h,e,s,d] [e,k,s,e] +
  r [d,k,s,e] [d,s,e,e] +
  r [s,d,s,e] [d,s,e,k] +
  r [k,d,s,e] [e,k,s,d] +
  r [d,s,e,s] [d,s,e]

def threefold (g : Word → G) (a b : Word) :=
  g (a++b)+g (a++[h]++b)+g (a++[k]++b)

set_option maxHeartbeats 3500000 in
theorem count (g : Word → G) (hmatch : ∀ v w, serial v=serial w → g v=g w) :
    pos (threefold g)-neg (threefold g)=3 • g [] := by
  have t0 := hmatch [s] [k,d,s,e,h,e,k,s,d] (by decide +kernel)
  have t1 := hmatch [s,h] [d,s,e,s,h,d,s,e] (by decide +kernel)
  have t2 := hmatch [s,k] [s,d,s,e,d,s,e,k] (by decide +kernel)
  have t3 := hmatch [d,s,d,e,e] [s,d,s,e,h,d,s,e,k] (by decide +kernel)
  have t4 := hmatch [d,s,d,h,e,e] [e,s,d,k,e,s,d,k,d] (by decide +kernel)
  have t5 := hmatch [d,s,d,k,e,e] [h,e,s,d,h,e,k,s,e] (by decide +kernel)
  have t6 := hmatch [h,d,d,s,d,s] [d,d,s,e,k,d,k,s,e] (by decide +kernel)
  have t7 := hmatch [h,d,h,d,s,d,s] [s,d,s,e,k,d,s,e,k] (by decide +kernel)
  have t8 := hmatch [h,d,k,d,s,d,s] [s,e,s,d,d,e,s,d] (by decide +kernel)
  have t9 := hmatch [h,d,s,d,e] [h,e,s,d,k,e,k,s,e] (by decide +kernel)
  have t10 := hmatch [h,d,s,d,h,e] [d,k,s,e,k,d,s,e,e] (by decide +kernel)
  have t11 := hmatch [h,d,s,d,k,e] [k,d,s,e,e,k,s,d] (by decide +kernel)
  have t12 := hmatch [d,e,s,e,k] [d,k,s,d,h,e,s,d,k] (by decide +kernel)
  have t13 := hmatch [d,h,e,s,e,k] [d,s,e,s,d,s,e] (by decide +kernel)
  have t14 := hmatch [d,k,e,s,e,k] [d,d,s,e,h,d,k,s,e] (by decide +kernel)
  have t15 := hmatch [k,d,s,d,e,k] [d,k,s,e,h,d,s,e,e] (by decide +kernel)
  have t16 := hmatch [k,d,s,d,h,e,k] [e,s,d,h,e,s,d,k,d] (by decide +kernel)
  have t17 := hmatch [k,d,s,d,k,e,k] [d,s,e,s,k,d,s,e] (by decide +kernel)
  have t18 := hmatch [d,d,e,s,e] [k,d,s,e,k,e,k,s,d] (by decide +kernel)
  have t19 := hmatch [d,d,h,e,s,e] [d,k,s,d,k,e,s,d,k] (by decide +kernel)
  have t20 := hmatch [d,d,k,e,s,e] [s,e,s,d,d,k,e,s,d] (by decide +kernel)
  have t21 := hmatch [h,e,d,k] [] (by decide +kernel)
  have t22 := hmatch [h,e,h,d,k] [d,d,s,e,d,k,s,e] (by decide +kernel)
  have t23 := hmatch [h,e,k,d,k] [d,k,s,e,d,s,e,e] (by decide +kernel)
  have t24 := hmatch [e,e,d,d] [] (by decide +kernel)
  have t25 := hmatch [e,e,h,d,d] [s,e,s,d,d,h,e,s,d] (by decide +kernel)
  have t26 := hmatch [e,e,k,d,d] [e,s,d,e,s,d,k,d] (by decide +kernel)
  have t27 := hmatch [e,d] [] (by decide +kernel)
  have t28 := hmatch [e,h,d] [d,k,s,d,e,s,d,k] (by decide +kernel)
  have t29 := hmatch [e,k,d] [h,e,s,d,e,k,s,e] (by decide +kernel)
  simp only [pos,neg,threefold,List.cons_append,List.nil_append,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29]
  abel

variable {L : Type} [Field L]

def gen (ζ : L) : Step → Matrix (Fin 3) (Fin 3) L
  | .d => diagonalM (ζ^(1:ZMod 7).val)
  | .e => diagonalM (ζ^(6:ZMod 7).val)
  | .h => cycleM L
  | .k => cycleM L * cycleM L
  | .s => reflectionM (ζ+ζ^6)

def mat (ζ : L) : Word → Matrix (Fin 3) (Fin 3) L
  | [] => 1
  | a::w => gen ζ a * mat ζ w

theorem mat_append (ζ : L) (v w : Word) : mat ζ (v++w) = mat ζ v * mat ζ w := by
  induction v with
  | nil => simp [mat]
  | cons a v ih => simp only [List.cons_append,mat,ih,mul_assoc]

variable [CharZero L]

theorem compatible {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (w : Word) :
    CompanionCompatible ζ (mat ζ w) (act w) := by
  have base : ∀ a : Step, CompanionCompatible ζ (gen ζ a) (nextLabel a) := by
    intro a
    cases a with
    | d => exact compatible_shift ζ hζ 1
    | e => exact compatible_shift ζ hζ 6
    | h => exact compatible_twice ζ hζ
    | k => exact (compatible_twice ζ hζ).comp (compatible_twice ζ hζ)
    | s => exact compatible_reverse ζ hζ
  induction w with
  | nil => exact compatible_id ζ
  | cons a w ih => exact ih.comp (base a)

theorem matched {ζ j : L} {v : Fin 3 → L} (hζ : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (u w : Word) (hc : serial u=serial w) :
    ∃ d : L, d≠0 ∧ mat ζ u *ᵥ v=d • (mat ζ w *ᵥ v) := by
  have hu := compatible hζ u
  have hw := compatible hζ w
  have hU := hv.compatible hu
  have hW := hv.compatible hw
  have he : ∀ i, act u i=act w i →
      atLabel ζ (mat ζ u *ᵥ v) i=atLabel ζ (mat ζ w *ᵥ v) i := by
    intro i hi
    rw [hu.perm,hw.perm,hi]
  simp only [serial,Prod.mk.injEq] at hc
  have h0 := he (some 0) hc.2.1
  have h1 := he (some 1) hc.2.2
  simp only [atLabel,ZMod.val_zero,pow_zero] at h0
  simp only [atLabel,ZMod.val_one_eq_one_mod,show (1:ℕ) % 7 = 1 by decide,pow_one] at h1
  obtain ⟨d,hd,hx,hy,hz⟩ := unique_lift _ _ _ _ _ _ _ hW.quartic hU.quartic hW.six hU.six
    hW.ratio hW.nonzero hW.regular (he none hc.1) h0 ζ hζ.pow_eq_one (hζ.ne_one (by decide)) h1
  refine ⟨d,hd,?_⟩
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

def orbitSum (ζ : L) (v : Fin 3 → L) (g : (Fin 3 → L) → G) (a b : Word) : G :=
  let u := mat ζ b *ᵥ v
  let M := mat ζ a
  g (M *ᵥ u)+g (M *ᵥ (cycleM L *ᵥ u))+g (M *ᵥ (cycleM L *ᵥ (cycleM L *ᵥ u)))

theorem pointwise {ζ j : L} {v : Fin 3 → L} (hζ : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (g : (Fin 3 → L) → G) (hg : ∀ (d:L), d≠0 → ∀ w, g (d • w)=g w) :
    pos (orbitSum ζ v g)-neg (orbitSum ζ v g)=3 • g v := by
  let q := fun w : Word => g (mat ζ w *ᵥ v)
  have hs : orbitSum ζ v g = threefold q := by
    funext a b
    simp only [orbitSum,threefold,q,mat_append,mat,gen,mul_one,←mulVec_mulVec]
  rw [hs]
  change pos (threefold q)-neg (threefold q)=3 • g v
  rw [←show q []=g v by simp [q,mat]]
  apply count
  intro u w h
  obtain ⟨d,hd,he⟩ := matched hζ hv u w h
  unfold q
  rw [he,hg d hd]


private def frame (v w z : Fin 3 → L) : Matrix (Fin 3) (Fin 3) L :=
  (Matrix.of ![v,w,z])ᵀ

omit [CharZero L] in
private theorem fourth_point (v w z : Fin 3 → L) (hv : IsUnit (frame v w z))
    (c : Fin 3 → L) (hc : ∀ i, c i≠0)
    (M N : Matrix (Fin 3) (Fin 3) L) (hn : IsUnit N)
    (a b d t : L) (ha : M *ᵥ v=a • (N *ᵥ v))
    (hb : M *ᵥ w=b • (N *ᵥ w)) (hd : M *ᵥ z=d • (N *ᵥ z))
    (ht : M *ᵥ (frame v w z *ᵥ c)=t • (N *ᵥ (frame v w z *ᵥ c))) :
    M=t • N := by
  let B := frame v w z
  let q := ![a,b,d]
  have h : M*B=(N*B)*diagonal q := by
    ext i j
    rw [mul_diagonal,mul_comm _ (q j)]
    fin_cases j
    · exact congrFun ha i
    · exact congrFun hb i
    · exact congrFun hd i
  have he : diagonal q *ᵥ c=t • c := by
    apply mulVec_injective_iff_isUnit.mpr (hn.mul hv)
    change (N*B) *ᵥ (diagonal q *ᵥ c) = (N*B) *ᵥ (t • c)
    rw [mulVec_mulVec,←h,mulVec_smul,←mulVec_mulVec,←mulVec_mulVec]
    exact ht
  have hq : q=fun _ => t := by
    funext i
    have h1 := congrFun he i
    rw [mulVec_diagonal] at h1
    exact mul_right_cancel₀ (hc i) h1
  apply hv.mul_right_cancel
  change M*B=(t • N)*B
  rw [h,hq,smul_mul_assoc,smul_eq_mul_diagonal]

private def weight (ζ : L) : Fin 3 → L :=
  ![1,-(ζ^3+ζ^5+ζ^6),ζ+ζ^2+ζ^4]

private theorem weight_ne {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (i : Fin 3) :
    weight ζ i ≠ 0 := by
  have ht : ζ^6+ζ^5+ζ^4+ζ^3+ζ^2+ζ+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hζ.ne_one (by decide)))
    linear_combination hζ.pow_eq_one
  have hn : (ζ+ζ^2+ζ^4)*(ζ^3+ζ^5+ζ^6) ≠ 0 := by
    rw [show (ζ+ζ^2+ζ^4)*(ζ^3+ζ^5+ζ^6)=2 by linear_combination (ζ^4+2*ζ-2)*ht]
    norm_num
  fin_cases i
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero_iff.mp hn).2
  · exact (mul_ne_zero_iff.mp hn).1

omit [CharZero L] in
private theorem frame_unit {ζ j : L} {v : Fin 3 → L} (hζ : IsPrimitiveRoot ζ 7)
    (hv : Above v j) :
    IsUnit (frame v (diagonalM ζ *ᵥ v) (diagonalM ζ *ᵥ (diagonalM ζ *ᵥ v))) := by
  have hn := Flex.no_zero _ _ _ hv.quartic hv.six
  have h₁ : ζ^4-ζ≠0 := sub_ne_zero.mpr (by
    intro he
    exact (by decide : 4≠(1:ℕ)) (hζ.pow_inj (by decide) (by decide) (he.trans (pow_one _).symm)))
  have h₂ : ζ^2-ζ≠0 := sub_ne_zero.mpr (by
    intro he
    exact (by decide : 2≠(1:ℕ)) (hζ.pow_inj (by decide) (by decide) (he.trans (pow_one _).symm)))
  have h₃ : ζ^2-ζ^4≠0 := sub_ne_zero.mpr (by
    intro he
    exact (by decide : 2≠(4:ℕ)) (hζ.pow_inj (by decide) (by decide) he))
  apply (isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [det_fin_three]
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero hn h₁) h₂) h₃ using 1
  simp [frame,diagonal_vec]
  ring

omit [CharZero L] in
private theorem frame_relation {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (v : Fin 3 → L) :
    let u := diagonalM ζ *ᵥ v
    let w := diagonalM ζ *ᵥ u
    frame v u w *ᵥ weight ζ=diagonalM ζ *ᵥ w := by
  dsimp only
  funext i
  simp only [diagonal_vec]
  fin_cases i <;> simp [frame,weight,mulVec,dotProduct,Fin.sum_univ_succ]
  · linear_combination -v 0 * hζ.pow_eq_one
  · linear_combination -v 1 * hζ.pow_eq_one
  · linear_combination -v 2 * hζ.pow_eq_one

theorem mat_eq {ζ j : L} {v : Fin 3 → L} (hζ : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (u w : Word) (hc : serial u=serial w) :
    ∃ d : L, d≠0 ∧ mat ζ u=d • mat ζ w := by
  have step : ∀ x : Fin 3 → L, Above x j → Above (diagonalM ζ *ᵥ x) j := by
    intro x hx
    have ht := hx.compatible (compatible_shift ζ hζ 1)
    simpa only [ZMod.val_one_eq_one_mod,show (1:ℕ) % 7=1 by decide,pow_one] using ht
  have hv₁ := step v hv
  have hv₂ := step _ hv₁
  have hv₃ := step _ hv₂
  obtain ⟨a,_,ha⟩ := matched hζ hv u w hc
  obtain ⟨b,_,hb⟩ := matched hζ hv₁ u w hc
  obtain ⟨d,_,hd⟩ := matched hζ hv₂ u w hc
  obtain ⟨t,ht,he⟩ := matched hζ hv₃ u w hc
  refine ⟨t,ht,fourth_point _ _ _ (frame_unit hζ hv) _ (weight_ne hζ) _ _
    (compatible hζ w).unit a b d t ha hb hd ?_⟩
  rw [frame_relation hζ v]
  exact he

theorem universal {ζ j : L} {v : Fin 3 → L} (hζ : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (x : Fin 3 → L) (g : (Fin 3 → L) → G) (hg : ∀ (d:L), d≠0 → ∀ y, g (d • y)=g y) :
    pos (orbitSum ζ x g)-neg (orbitSum ζ x g)=3 • g x := by
  let q := fun w : Word => g (mat ζ w *ᵥ x)
  have hs : orbitSum ζ x g = threefold q := by
    funext a b
    simp only [orbitSum,threefold,q,mat_append,mat,gen,mul_one,←mulVec_mulVec]
  rw [hs,←show q []=g x by simp [q,mat]]
  apply count
  intro u w h
  obtain ⟨d,hd,he⟩ := mat_eq hζ hv u w h
  unfold q
  rw [he,smul_mulVec,hg d hd]

end FctCubeSeven.TripleTrace

/-!
Descent at seven along the cyclic quotients of the Klein quartic.
Two generators on the labels already rule out a nonzero alternating
equivariant family of seven-torsion points on the elliptic quotient.
-/
namespace FctCubeSeven.Cyclic.Seven
open WeierstrassCurve WeierstrassCurve.Affine Octic Octic.Flex
open scoped Classical

variable {k : Type} [Field k] [CharZero k]

private theorem has_action (σ : k ≃ₐ[ℚ] k) :
    ∃ A : (E k).Point →+ (E k).Point, ∀ x y : k, ∀ p : (E k).Nonsingular x y,
      ∃ q : (E k).Nonsingular (σ x) (σ y), A (Point.some _ _ p)=Point.some _ _ q := by
  have h : (E ℚ).baseChange k=E k := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      E,map_zero,map_neg,map_ofNat]
  rw [←h]
  exact ⟨Point.map (W':=E ℚ) σ.toAlgHom,fun _ _ p => ⟨_,Point.map_some _ p⟩⟩

noncomputable def action (σ : k ≃ₐ[ℚ] k) := (has_action σ).choose

theorem on_some (σ : k ≃ₐ[ℚ] k) {x y : k} (p : (E k).Nonsingular x y) :
    ∃ q : (E k).Nonsingular (σ x) (σ y), action σ (Point.some _ _ p)=Point.some _ _ q :=
  (has_action σ).choose_spec _ _ p

theorem on_one (P : (E k).Point) : action 1 P=P := by
  cases P with
  | zero => exact map_zero _
  | some x y p =>
    obtain ⟨q,hq⟩ := on_some 1 p
    exact hq

theorem on_mul (σ τ : k ≃ₐ[ℚ] k) (P : (E k).Point) :
    action (σ*τ) P=action σ (action τ P) := by
  cases P with
  | zero => rw [←Point.zero_def,map_zero,map_zero,map_zero]
  | some x y p =>
    obtain ⟨q,hq⟩ := on_some τ p
    obtain ⟨r,hr⟩ := on_some σ q
    obtain ⟨t,ht⟩ := on_some (σ*τ) p
    rw [ht,hq,hr,Point.some.injEq]
    exact ⟨rfl,rfl⟩

theorem injective (σ : k ≃ₐ[ℚ] k) : Function.Injective (action σ) := by
  intro P Q h
  have he := congrArg (action σ⁻¹) h
  rwa [←on_mul,←on_mul,inv_mul_cancel,on_one,on_one] at he

theorem on_character (σ : k ≃ₐ[ℚ] k) (P : (E k).Point) :
    character (action σ P)=σ (character P) := by
  cases P with
  | zero => rw [← Point.zero_def,map_zero,Point.zero_def]; exact (map_one _).symm
  | some x y p =>
    obtain ⟨q,hq⟩ := on_some σ p
    rw [hq]
    have he : σ x=7 ↔ x=7 := by
      calc
        σ x=7 ↔ σ x=σ 7 := by rw [map_ofNat]
        _ ↔ x=7 := σ.injective.eq_iff
    simp only [character,he,apply_ite σ,map_one,map_neg]

theorem on_radical (σ : k ≃ₐ[ℚ] k) (P : (E k).Point) :
    radical (action σ P)=σ (radical P) := by
  cases P with
  | zero => rw [← Point.zero_def,map_zero,Point.zero_def]; exact (map_zero _).symm
  | some x y p =>
    obtain ⟨q,hq⟩ := on_some σ p
    rw [hq]
    simp only [radical,map_div₀,map_pow,map_sub,map_mul,map_ofNat]

theorem on_T (σ : k ≃ₐ[ℚ] k) : action σ (T₀ k)=T₀ k := by
  obtain ⟨q,hq⟩ := on_some σ (at_seven (k:=k))
  rw [T₀,hq,Point.some.injEq]
  exact ⟨map_ofNat _ _,map_zero _⟩

theorem on_image (σ : k ≃ₐ[ℚ] k) (x y z : k) (hf : klein x y z=0) :
    ∃ hg : klein (σ x) (σ y) (σ z)=0,
      action σ (image x y z hf)=image (σ x) (σ y) (σ z) hg := by
  have hg : klein (σ x) (σ y) (σ z)=0 := by
    simpa only [klein,map_mul,map_pow,map_add,map_zero] using congrArg σ hf
  refine ⟨hg,?_⟩
  by_cases hn : x*y*z=0
  · have hm : σ x*σ y*σ z=0 := by rw [←map_mul,←map_mul,hn,map_zero]
    rw [image_infty hf hn,image_infty hg hm,map_zero]
  have hm : σ x*σ y*σ z≠0 := by rw [←map_mul,←map_mul]; exact (map_ne_zero σ).mpr hn
  obtain ⟨q,hq⟩ := on_some σ (finite_lift hf hn)
  rw [image_finite hf hn,image_finite hg hm,hq,Point.some.injEq]
  simp only [X,Y,W,U,V,map_mul,map_add,map_neg,map_sub,map_ofNat,map_pow,map_div₀,and_self]

omit [CharZero k] in
private theorem coprime {P : (E k).Point} (h : (7:ℕ) • P=0) (hp : P= -P) : P=0 := by
  have h2 : (2:ℕ) • P=0 := by rw [two_smul,←eq_neg_iff_add_eq_zero]; exact hp
  rw [show (7:ℕ)=3*2+1 by rfl,add_smul,mul_smul,h2,smul_zero,zero_add,one_smul] at h
  exact h

variable [IsAlgClosed k]

theorem opposite (σ τ : k ≃ₐ[ℚ] k) (P : (E k).Point) (h7 : (7:ℕ) • P=0)
    (hs : action σ (action τ P)= - action τ (action σ P)) :
    action τ (action σ P)=0 := by
  let Q := action τ (action σ P)
  let C := action (σ*τ*(τ*σ)⁻¹)
  have hQ : (7:ℕ) • Q=0 := by
    unfold Q
    rw [←map_nsmul,←map_nsmul,h7,map_zero,map_zero]
  have hin : Function.Injective (fun R => action τ (action σ R)) :=
    (injective τ).comp (injective σ)
  have hc (R : (E k).Point) : C (action τ (action σ R))=action σ (action τ R) := by
    unfold C
    rw [←on_mul τ σ,←on_mul,mul_assoc (σ*τ),inv_mul_cancel,mul_one,on_mul]
  have hp (α : k ≃ₐ[ℚ] k) : Preserves (action α) :=
    preserves_of_field _ α.toRingEquiv.toRingHom (fun _ _ p => on_some α p)
  have ht := commutator _ _ C (hp σ) (hp τ) hin hc Q hQ
  have hn : C Q= -Q := (hc P).trans hs
  apply coprime hQ
  have he : C^[7] Q= -Q := by
    change C (C (C (C (C (C (C Q))))))= -Q
    simp only [hn,map_neg,neg_neg]
  exact ht.symm.trans he


def Follows (P : Idx → Idx → (E k).Point) (σ : k ≃ₐ[ℚ] k) (u : Idx → Idx) : Prop :=
  ∀ i j, action σ (P i j)=P (u i) (u j)

omit [IsAlgClosed k] in
theorem Follows.mul {P : Idx → Idx → (E k).Point}
    {σ τ : k ≃ₐ[ℚ] k} {u v : Idx → Idx} (ha : Follows P σ u) (hb : Follows P τ v) :
    Follows P (σ*τ) (u ∘ v) := by
  intro i j
  rw [on_mul,hb,ha]
  rfl

omit [IsAlgClosed k] in
private theorem orbit (F : Idx → Prop) (h : F (some 0))
    (hs : ∀ i, F i → F (shift 1 i)) (i : ZMod 7) : F (some i) := by
  have h1 := hs _ h
  have h2 := hs _ h1
  have h3 := hs _ h2
  have h4 := hs _ h3
  have h5 := hs _ h4
  have h6 := hs _ h5
  fin_cases i
  · exact h
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem no_seven (P : Idx → Idx → (E k).Point)
    (h7 : ∀ i j, (7:ℕ) • P i j=0) (ha : ∀ i j, P j i= -P i j)
    (σ τ : k ≃ₐ[ℚ] k) (hd : Follows P σ (shift 1)) (hs : Follows P τ reverseIndex) :
    ∀ i j, P i j=0 := by
  have he : Follows P σ⁻¹ (shift 6) := by
    intro i j
    apply injective σ
    rw [←on_mul,mul_inv_cancel,on_one,hd]
    have hi : ∀ i, shift 1 (shift 6 i)=i := by decide +kernel
    rw [hi,hi]
  have hb := hs.mul (he.mul (he.mul (hs.mul he)))
  have hA := hb.mul hs
  let Q := P (some 0) (some 5)
  have h0 : P none (some 0)=0 := by
    let b := τ*(σ⁻¹*(σ⁻¹*(τ*σ⁻¹)))
    have h := opposite (b*τ) b Q (h7 _ _) (by
      unfold Q b
      rw [hb,hA,hA,hb]
      exact ha (some 0) none)
    unfold Q b at h
    rw [hA,hb] at h
    exact (neg_eq_zero.mp ((ha none (some 0)).symm.trans h))
  have hn (j : Idx) : P none j=0 := by
    cases j with
    | none => exact coprime (h7 _ _) (ha _ _)
    | some j =>
      apply orbit (fun i => P none i=0) h0 _ j
      intro i hi
      exact (hd none i).symm.trans (by rw [hi,map_zero])
  have hz : ∀ j, P (some 0) j=0 := by
    intro j
    have h := hs none (reverseIndex j)
    rw [hn,map_zero,show reverseIndex (reverseIndex j)=j from
      (show ∀ j, reverseIndex (reverseIndex j)=j by decide +kernel) j] at h
    exact h.symm
  intro i
  cases i with
  | none => exact hn
  | some i =>
    apply orbit (fun i => ∀ j, P i j=0) hz _ i
    intro i hi j
    have h := hd i (shift 6 j)
    rw [hi,map_zero,show shift 1 (shift 6 j)=j from
      (show ∀ j, shift 1 (shift 6 j)=j by decide +kernel) j] at h
    exact h.symm

end FctCubeSeven.Cyclic.Seven

/-!
The 56 ordered pairs of flex triangles for a Klein twist.
The three-point orientation is the quadratic class of a homogeneous
determinant product. The scalar rigidity test is performed at one
auxiliary unramified fibre, not the point being projected.
-/
namespace FctCubeSeven.Cyclic.Family
open Matrix Octic Octic.Flex TripleTrace
open scoped Classical

def back : Step → Step
  | .d => .e
  | .e => .d
  | .h => .k
  | .k => .h
  | .s => .s

def undo : Word → Word
  | [] => []
  | a::w => undo w ++ [back a]

theorem cat (a b : Word) (i : Idx) : act (a++b) i=act b (act a i) := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih => exact ih _

private theorem cancel (a : Step) (i : Idx) :
    nextLabel (back a) (nextLabel a i)=i ∧ nextLabel a (nextLabel (back a) i)=i := by
  revert i
  cases a <;> decide +kernel

theorem undo_right (a : Word) (i : Idx) : act a (act (undo a) i)=i := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    rw [undo,cat]
    change act a (nextLabel x (nextLabel (back x) (act (undo a) i)))=i
    rw [(cancel x _).2,ih]

theorem undo_left (a : Word) (i : Idx) : act (undo a) (act a i)=i := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    rw [undo,cat]
    change nextLabel (back x) (act (undo a) (act a (nextLabel x i)))=i
    rw [ih,(cancel x _).1]

theorem act_injective (a : Word) : Function.Injective (act a) :=
  Function.LeftInverse.injective (undo_left a)

def wedge : Idx → Idx → ZMod 7
  | none,none => 0
  | none,some _ => 1
  | some _,none => -1
  | some i,some j => i-j

def tripleSign (i j r : Idx) := (wedge i j*wedge j r*wedge r i)^3

set_option maxHeartbeats 5000000 in
private theorem sign_step (a : Step) (i j r : Idx) :
    tripleSign (nextLabel a i) (nextLabel a j) (nextLabel a r)=tripleSign i j r := by
  revert i j r
  cases a <;> decide +kernel

theorem sign_word (a : Word) (i j r : Idx) :
    tripleSign (act a i) (act a j) (act a r)=tripleSign i j r := by
  induction a generalizing i j r with
  | nil => rfl
  | cons x a ih => exact (ih _ _ _).trans (sign_step x i j r)

theorem align (a b : Word) (h₀ : act a none=act b none)
    (h₁ : act a (some 0)=act b (some 0)) :
    serial a=serial b ∨ serial a=serial (.h::b) ∨ serial a=serial (.k::b) := by
  let i := act (undo b) (act a (some 1))
  have hi : tripleSign none (some 0) i=1 := by
    have h := sign_word (undo b) (act a none) (act a (some 0)) (act a (some 1))
    rw [sign_word a,h₀,h₁,undo_left,undo_left] at h
    exact h.trans (by decide +kernel)
  have h : ∀ i, tripleSign none (some 0) i=1 → i=some 1 ∨ i=some 2 ∨ i=some 4 := by
    decide +kernel
  have he : act a (some 1)=act b i := (undo_right b _).symm
  unfold serial
  rw [h₀,h₁,he]
  rcases h i hi with h2 | h2 | h2
  · rw [h2]
    exact Or.inl rfl
  · rw [h2]
    exact Or.inr (Or.inl rfl)
  · rw [h2]
    exact Or.inr (Or.inr rfl)

def code : Idx → Idx → Word
  | none,none => []
  | none,some i => List.replicate i.val .d
  | some i,none => .s :: List.replicate i.val .d
  | some i,some j => List.replicate (5*(j-i)^5).val .d ++ .s :: List.replicate i.val .d

set_option maxHeartbeats 2000000 in
theorem index : ∀ i j, i≠j →
    act (code i j) none=i ∧ act (code i j) (some 0)=j := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

def Clean (v : Fin 3 → K) : Prop := klein (v 0) (v 1) (v 2)=0

noncomputable def value (v : Fin 3 → K) : (E K).Point :=
  if hv : Clean v then image _ _ _ hv else 0

theorem value_eq {v : Fin 3 → K} (hv : Clean v) :
    value v=image (v 0) (v 1) (v 2) hv := by
  rw [value,dite_eq_left hv]

omit [CharZero K] in
theorem scale {v : Fin 3 → K} (hv : Clean v) (d : K) : Clean (d • v) := by
  unfold Clean klein at *
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination d^4*hv

theorem rescale {v : Fin 3 → K} (hv : Clean v) {d : K} (hd : d≠0) :
    value (d • v)=value v := by
  rw [value_eq (scale hv d),value_eq hv]
  exact (orbit_image _ _ (Or.inl ⟨d,hd,rfl,rfl,rfl⟩)).symm

theorem rotate {v : Fin 3 → K} (hv : Clean v) : value (cycleM K *ᵥ v)=value v := by
  rw [cycle_vec]
  have hk : Clean ![v 1,v 2,v 0] := by
    change klein (v 1) (v 2) (v 0)=0
    unfold Clean klein at *
    linear_combination hv
  rw [value_eq hk,value_eq hv]
  exact (orbit_image _ _ (Or.inr (Or.inl ⟨1,one_ne_zero,(one_mul _).symm,
    (one_mul _).symm,(one_mul _).symm⟩))).symm

theorem reflect {v : Fin 3 → K} (hv : Clean v) (hn : v≠0)
    (t : K) (ht : t^3+t^2-2*t-1=0) :
    value (reflectionM t *ᵥ v)=T₀ K-value v := by
  have hn' : v 0≠0 ∨ v 1≠0 ∨ v 2≠0 := by
    by_contra! h
    apply hn
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨hg,he⟩ := swap t ht hv hn'
  let q := ![row t (v 0) (v 1) (v 2),row t (v 2) (v 0) (v 1),row t (v 1) (v 2) (v 0)]
  have hq : Clean q := hg
  rw [reflectionM,smul_mulVec,raw_vec,rescale hq (inv_ne_zero (d_ne t ht)),value_eq hq,value_eq hv]
  exact he

variable {ζ j : K} {x v : Fin 3 → K}

theorem word_ok (hζ : IsPrimitiveRoot ζ 7) (hv : Clean v) (a : Word) :
    Clean (mat ζ a *ᵥ v) := ((compatible hζ a).quartic v).trans hv

theorem serial_value (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (a b : Word) (h : serial a=serial b) :
    value (mat ζ a *ᵥ v)=value (mat ζ b *ᵥ v) := by
  obtain ⟨d,hd,he⟩ := mat_eq hζ hx a b h
  rw [he,smul_mulVec,rescale (word_ok hζ hv b) hd]

theorem same_value (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (a b : Word) (h₀ : act a none=act b none) (h₁ : act a (some 0)=act b (some 0)) :
    value (mat ζ a *ᵥ v)=value (mat ζ b *ᵥ v) := by
  rcases align a b h₀ h₁ with h|h|h
  · exact serial_value hζ hx hv _ _ h
  · rw [serial_value hζ hx hv _ _ h,mat,gen,←mulVec_mulVec,rotate (word_ok hζ hv b)]
  · have hc := word_ok hζ hv (.h::b)
    rw [mat,gen,←mulVec_mulVec] at hc
    rw [serial_value hζ hx hv _ _ h,mat,gen,←mulVec_mulVec,←mulVec_mulVec,rotate hc,
      rotate (word_ok hζ hv b)]

noncomputable def projection (ζ : K) (v : Fin 3 → K) (i j : Idx) :=
  if i=j then 0 else value (mat ζ (code i j) *ᵥ v)

noncomputable def edge (ζ : K) (v w : Fin 3 → K) (i j : Idx) :=
  projection ζ v i j-projection ζ w i j

theorem recorded (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (a : Word) : projection ζ v (act a none) (act a (some 0))=value (mat ζ a *ᵥ v) := by
  have hn : act a none ≠ act a (some 0) := fun h => (by decide : (none:Idx)≠some 0) (act_injective a h)
  rw [projection,ite_eq_right hn]
  exact same_value hζ hx hv _ _ (index _ _ hn).1 (index _ _ hn).2

theorem reverse (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v) (hn : v≠0)
    (i l : Idx) (hi : i≠l) : projection ζ v l i=T₀ K-projection ζ v i l := by
  let b := code i l
  have hb : act b none=i ∧ act b (some 0)=l := index _ _ hi
  have hp := recorded hζ hx hv (.s::b)
  change projection ζ v (act b (some 0)) (act b none)=_ at hp
  rw [hb.1,hb.2,mat,gen,←mulVec_mulVec] at hp
  have hn' : mat ζ b *ᵥ v ≠ 0 := by
    intro he
    apply hn
    apply mulVec_injective_iff_isUnit.mpr (compatible hζ b).unit
    rw [he,mulVec_zero]
  rw [hp,reflect (word_ok hζ hv b) hn' _ (row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))),
    projection,ite_eq_right hi]

theorem flip {w : Fin 3 → K} (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (hv : Clean v) (hn : v≠0) (hw : Clean w) (hm : w≠0) (i l : Idx) :
    edge ζ v w l i= -edge ζ v w i l := by
  by_cases hi : i=l
  · subst l
    simp [edge,projection]
  unfold edge
  rw [reverse hζ hx hv hn i l hi,reverse hζ hx hw hm i l hi]
  abel

end FctCubeSeven.Cyclic.Family

/-!
The full cyclotomic correction for ordered cyclic quotients
of the Klein quartic. Conjugating the primitive seventh root
moves the chosen reflection by a cyclic permutation.
-/
namespace FctCubeSeven.Cyclic.Family
open Matrix Octic Octic.Flex TripleTrace Seven
open scoped Classical

def dilation (r : ZMod 7) := Option.map (fun i : ZMod 7 => i*r)

def changeStep (r : ZMod 7) : Step → Word
  | .d => List.replicate r.val .d
  | .e => List.replicate r.val .e
  | .h => [.h]
  | .k => [.k]
  | .s => if r=1 ∨ r=6 then [.s] else if r=2 ∨ r=5 then [.h,.s] else [.k,.s]

def changeWord (r : ZMod 7) : Word → Word
  | [] => []
  | a::w => changeStep r a ++ changeWord r w

private theorem change_one (a : Step) :
    ∀ r : ZMod 7, r≠0 → ∀ i : Idx,
      act (changeStep r a) (dilation r i)=dilation r (nextLabel a i) := by
  cases a <;> decide +kernel

theorem change_all (a : Word) (r : ZMod 7) (hr : r≠0) (i : Idx) :
    act (changeWord r a) (dilation r i)=dilation r (act a i) := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih => rw [changeWord,cat,change_one x r hr,ih,act]

variable {K : Type} [Field K] [CharZero K]

private theorem reflection_step (t : K) (ht : t^3+t^2-2*t-1=0) :
    reflectionM (t^2-2)=cycleM K * reflectionM t := by
  have hd : t*Flex.d (t^2-2)=Flex.d t := by
    unfold Flex.d
    linear_combination (-t^2+t+2)*ht
  have hn := d_ne t ht
  have hu : Flex.d (t^2-2)≠0 := fun h => hn (by rw [←hd,h,mul_zero])
  have he : (Flex.d (t^2-2))⁻¹=t*(Flex.d t)⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_eq_div_iff hu hn,one_mul,hd]
  have hf (x y z : K) : t*Flex.row (t^2-2) x y z=Flex.row t z x y := by
    unfold Flex.row
    linear_combination (y+(-t^2+t+1)*z)*ht
  apply Matrix.mulVec_injective
  funext i
  rw [reflectionM,reflectionM,smul_mulVec,←mulVec_mulVec,smul_mulVec,cycle_vec,
    raw_vec,raw_vec,he]
  funext j
  fin_cases j <;>
    simp [Pi.smul_apply,smul_eq_mul] <;>
    rw [mul_comm t, mul_assoc, hf]

private theorem rot (ζ : K) (hz : ζ^7=1) (hn : ζ≠1) :
    reflectionM (ζ^2+(ζ^2)^6)=cycleM K * reflectionM (ζ+ζ^6) := by
  have h : ζ^2+(ζ^2)^6=(ζ+ζ^6)^2-2 := by linear_combination -2*hz
  rw [h]
  exact reflection_step _ (row_parameter ζ hz hn)

private theorem turn (ζ : K) (hz : IsPrimitiveRoot ζ 7) (r : ZMod 7) (hr : r≠0) :
    mat ζ (changeStep r .s)=reflectionM (ζ^r.val+(ζ^r.val)^6) := by
  have h7 := hz.pow_eq_one
  have h1 := rot ζ h7 (hz.ne_one (by decide))
  have h2 := rot (ζ^2) (pow_seven ζ h7 2) (by
    intro he
    exact (by decide : (2:ℕ)≠0) (hz.pow_inj (by decide) (by decide) (he.trans (pow_zero ζ).symm)))
  have h4 : reflectionM (ζ^4+(ζ^4)^6)=
      cycleM K*cycleM K*reflectionM (ζ+ζ^6) := by
    rw [mul_assoc,←h1,←h2,show (ζ^2)^2=ζ^4 by ring]
  have h3 : ζ^3+(ζ^3)^6=ζ^4+(ζ^4)^6 := by
    rw [←pow_mul,←pow_mul]
    rw [show (3:ℕ)*6=4+7*2 by rfl,show (4:ℕ)*6=3+7*3 by rfl,pow_add,pow_add,
      pow_mul,pow_mul,h7,one_pow,one_pow,mul_one,mul_one,add_comm]
  have h5 : ζ^5+(ζ^5)^6=ζ^2+(ζ^2)^6 := by
    rw [←pow_mul,←pow_mul]
    rw [show (5:ℕ)*6=2+7*4 by rfl,show (2:ℕ)*6=5+7 by rfl,pow_add,pow_add,pow_mul,h7,
      one_pow,mul_one,mul_one,add_comm]
  have h6 : ζ^6+(ζ^6)^6=ζ+ζ^6 := by
    rw [←pow_mul,show (6:ℕ)*6=1+7*5 by rfl,pow_add,pow_mul,h7,one_pow,mul_one,pow_one,add_comm]
  have ha : ∀ r : ZMod 7, r≠0 → r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by decide +kernel
  rcases ha r hr with rfl|rfl|rfl|rfl|rfl|rfl
  · change mat ζ [.s]=reflectionM (ζ^1+(ζ^1)^6)
    simp only [mat,gen,mul_one,pow_one]
  · change mat ζ [.h,.s]=reflectionM (ζ^2+(ζ^2)^6)
    simp only [mat,gen,mul_one,h1]
  · change mat ζ [.k,.s]=reflectionM (ζ^3+(ζ^3)^6)
    simp only [mat,gen,mul_one,h3,h4]
  · change mat ζ [.k,.s]=reflectionM (ζ^4+(ζ^4)^6)
    simp only [mat,gen,mul_one,h4]
  · change mat ζ [.h,.s]=reflectionM (ζ^5+(ζ^5)^6)
    simp only [mat,gen,mul_one,h5,h1]
  · change mat ζ [.s]=reflectionM (ζ^6+(ζ^6)^6)
    simp only [mat,gen,mul_one,h6]

omit [CharZero K] in
private theorem diag (ζ : K) (a : Step) (y : K) (hy : gen ζ a=diagonalM y) (n : ℕ) :
    mat ζ (List.replicate n a)=diagonalM (y^n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,diagonalM]
  | succ n ih =>
    rw [List.replicate_succ,mat,hy,ih,pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonalM,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem change_gen (ζ : K) (hz : IsPrimitiveRoot ζ 7)
    (r : ZMod 7) (hr : r≠0) (a : Step) : mat ζ (changeStep r a)=gen (ζ^r.val) a := by
  cases a with
  | s => exact turn ζ hz r hr
  | h => simp only [changeStep,mat,gen,mul_one]
  | k => simp only [changeStep,mat,gen,mul_one]
  | d =>
    change mat ζ (List.replicate r.val .d)=diagonalM ((ζ^r.val)^1)
    rw [pow_one]
    exact diag _ _ _ (by change diagonalM (ζ^1)=_; rw [pow_one]) _
  | e =>
    change mat ζ (List.replicate r.val .e)=diagonalM ((ζ^r.val)^6)
    rw [diag ζ .e (ζ^6) rfl,←pow_mul,←pow_mul,Nat.mul_comm]

theorem change_mat (ζ : K) (hz : IsPrimitiveRoot ζ 7)
    (r : ZMod 7) (hr : r≠0) (a : Word) : mat ζ (changeWord r a)=mat (ζ^r.val) a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [changeWord,mat_append,change_gen ζ hz r hr,ih,mat]


private theorem map_gen (ζ : K) (σ : K ≃ₐ[ℚ] K) (a : Step) (v : Fin 3 → K) :
    σ ∘ (gen ζ a *ᵥ v)=gen (σ ζ) a *ᵥ (σ ∘ v) := by
  cases a <;> funext i <;> fin_cases i <;>
    simp [gen,diagonal_vec,cycle_vec,←mulVec_mulVec,reflectionM,smul_mulVec,raw_vec,
      Flex.row,Flex.d,map_inv₀,map_ofNat]

theorem map_mat (ζ : K) (σ : K ≃ₐ[ℚ] K) (a : Word) (v : Fin 3 → K) :
    σ ∘ (mat ζ a *ᵥ v)=mat (σ ζ) a *ᵥ (σ ∘ v) := by
  induction a with
  | nil => simp [mat]
  | cons x a ih =>
    rw [mat,mat,←mulVec_mulVec,←mulVec_mulVec,map_gen,ih]

variable {ζ j : K} {x v w : Fin 3 → K}

theorem map_value (σ : K ≃ₐ[ℚ] K) (hv : Clean v) :
    action σ (value v)=value (σ ∘ v) := by
  obtain ⟨hg,he⟩ := on_image σ _ _ _ hv
  have hq : Clean (σ ∘ v) := hg
  rw [value_eq hv,value_eq hq]
  exact he

def Carries (ζ : K) (σ : K ≃ₐ[ℚ] K) (v : Fin 3 → K) (b : Word) :=
  ∃ c : K, c≠0 ∧ σ ∘ v=c • (mat ζ b *ᵥ v)

theorem map_projection (hz : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (σ : K ≃ₐ[ℚ] K) (r : ZMod 7) (hr : r≠0) (hσ : σ ζ=ζ^r.val)
    (b : Word) (hb : Carries ζ σ v b) :
    Follows (projection ζ v) σ (act b ∘ dilation r) := by
  obtain ⟨c,hc,hb⟩ := hb
  intro i l
  by_cases hi : i=l
  · subst l
    simp [projection]
  let a := code i l
  have h₀ : act a none=i ∧ act a (some 0)=l := index _ _ hi
  have ho := recorded hz hx hv (changeWord r a++b)
  have hm : act (changeWord r a) none=dilation r i :=
    (change_all a r hr none).trans (congrArg (dilation r) h₀.1)
  have hn : act (changeWord r a) (some 0)=dilation r l := by
    simpa only [dilation,Option.map_some,zero_mul,h₀.2] using change_all a r hr (some 0)
  rw [cat,cat,hm,hn] at ho
  rw [Function.comp_apply,Function.comp_apply,ho,projection,ite_eq_right hi,
    map_value σ (word_ok hz hv a),map_mat,hσ,←change_mat ζ hz r hr,hb,mulVec_smul,
    mulVec_mulVec,←mat_append,rescale (word_ok hz hv (changeWord r a++b)) hc]

theorem map_edge (hz : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v) (hw : Clean w)
    (σ : K ≃ₐ[ℚ] K) (r : ZMod 7) (hr : r≠0) (hσ : σ ζ=ζ^r.val)
    (b : Word) (hb : Carries ζ σ v b) (hb' : Carries ζ σ w b) :
    Follows (edge ζ v w) σ (act b ∘ dilation r) := by
  intro i l
  unfold edge
  rw [map_sub,map_projection hz hx hv σ r hr hσ b hb,map_projection hz hx hw σ r hr hσ b hb']

theorem no_torsion [IsAlgClosed K] (hz : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (hv : Clean v) (hn : v≠0) (hw : Clean w) (hm : w≠0)
    (σ τ : K ≃ₐ[ℚ] K) (hs : σ ζ=ζ) (ht : τ ζ=ζ)
    (hdv : Carries ζ σ v [.d]) (hdw : Carries ζ σ w [.d])
    (hsv : Carries ζ τ v [.s]) (hsw : Carries ζ τ w [.s])
    (h7 : ∀ i l, (7:ℕ) • edge ζ v w i l=0) :
    ∀ i l, edge ζ v w i l=0 := by
  have e : dilation 1=id := by funext i; cases i <;> simp [dilation]
  have r : ζ^(1:ZMod 7).val=ζ := by change ζ^1=ζ; rw [pow_one]
  have hd := map_edge hz hx hv hw σ 1 (by decide) (hs.trans r.symm) [.d] hdv hdw
  have hr := map_edge hz hx hv hw τ 1 (by decide) (ht.trans r.symm) [.s] hsv hsw
  rw [e,Function.comp_id] at hd hr
  exact no_seven _ h7 (flip hz hx hv hn hw hm) σ τ hd hr

end FctCubeSeven.Cyclic.Family

/-!
Three cyclic quotient coordinates suffice for the tangent space of the
Klein twists used by Poonen, Schaefer and Stoll. This proof eliminates
the Paley equations directly, without any determinant certificate.
-/
namespace FctCubeSeven.KleinTangent

open Octic.Flex
abbrev Z := ZMod 7

def index : Idx → Z → Idx
  | none,u => some u
  | some i,u => if u=0 then none else some (i-u⁻¹)

variable {K : Type} [Field K] [CharZero K] {e : K}

def CyclicRow (e : K) (f : Z → K) : Prop :=
  ∀ j : Z, f (j+1)+f (j+2)+f (j+4) = e*f j

def Satisfies (e : K) (T : Idx → Idx → K) : Prop :=
  (∀ i, T i i=0) ∧ (∀ i j, T i j= -T j i) ∧
    (∀ i, CyclicRow e (fun j => T i (index i j)))

private theorem recurrence (he : e^2+e+2=0) {f : Z → K} (hf : CyclicRow e f)
    (j : Z) : f (j+3) = e*f (j+2)+(1+e)*f (j+1)+f j := by
  have h0 := hf j
  have h1 := hf (j+1)
  have h2 := hf (j+2)
  have h4 := hf (j+4)
  rw [show j+1+1=j+2 by ring,show j+1+2=j+3 by ring,show j+1+4=j+5 by ring] at h1
  rw [show j+2+1=j+3 by ring,show j+2+2=j+4 by ring,show j+2+4=j+6 by ring] at h2
  have h7 : j+4+4=j+1 := by rw [add_assoc,show (4:Z)+4=1 by decide]
  rw [show j+4+1=j+5 by ring,show j+4+2=j+6 by ring,h7] at h4
  linear_combination ((-1-e)*h0+h1+h2-h4-f j*he)/2

private theorem entries (he : e^2+e+2=0) {f : Z → K} (hf : CyclicRow e f) (h0 : f 0=0) :
    f 3=(1+e)*f 1+e*f 2 ∧ f 4= -f 1-f 2 ∧
      f 5= -f 1-(1+e)*f 2 ∧ f 6= -e*f 1+f 2 := by
  have h3 : f 3=(1+e)*f 1+e*f 2 := by
    have h := recurrence he hf 0
    rw [zero_add,zero_add,zero_add,h0] at h
    linear_combination h
  have h4 : f 4= -f 1-f 2 := by
    have h := recurrence he hf 1
    rw [show (1:Z)+3=4 by decide,show (1:Z)+2=3 by decide,show (1:Z)+1=2 by decide] at h
    linear_combination h+e*h3+(f 1+f 2)*he
  have h5 : f 5= -f 1-(1+e)*f 2 := by
    have h := recurrence he hf 2
    rw [show (2:Z)+3=5 by decide,show (2:Z)+2=4 by decide,show (2:Z)+1=3 by decide] at h
    linear_combination h+e*h4+(1+e)*h3+(f 1+f 2)*he
  refine ⟨h3,h4,h5,?_⟩
  have h := recurrence he hf 3
  rw [show (3:Z)+3=6 by decide,show (3:Z)+2=5 by decide,show (3:Z)+1=4 by decide] at h
  linear_combination h+e*h5+(1+e)*h4+h3-f 2*he

private theorem vanishes (he : e^2+e+2=0) {f : Z → K} (hf : CyclicRow e f)
    (h0 : f 0=0) (h1 : f 1=0) (h2 : f 2=0) : ∀ j, f j=0 := by
  obtain ⟨h3,h4,h5,h6⟩ := entries he hf h0
  simp only [h1,h2,neg_zero,mul_zero,add_zero,sub_zero] at h3 h4 h5 h6
  have hl : ∀ i : Z, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by decide +kernel
  intro j
  rcases hl j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem close (he : e^2+e+2=0) (a : Z → K)
    (hP : ∀ i, e*a i-a (i+1)+a (i+3)+(1+e)*a (i+4)=0)
    (hR : ∀ i, a i+e*a (i+1)+(1+e)*a (i+2)-a (i+3)=0) : ∀ i, a i=0 := by
  have hW (i:Z) : e*a i-a (i+1)-2*a (i+2)=0 := by
    have h := hR (i+1)
    rw [show i+1+1=i+2 by ring,show i+1+2=i+3 by ring,show i+1+3=i+4 by ring] at h
    linear_combination (hP i+e*hR i+(e+1)*h-(a (i+1)+2*a (i+2)+a (i+3))*he)/2
  have hV (i:Z) : e*a i-3*a (i+1)=0 := by
    have h := hW (i+1)
    rw [show i+1+1=i+2 by ring,show i+1+2=i+3 by ring] at h
    linear_combination 4*hR i+(2*e+3)*hW i-2*h-2*a i*he
  have hn : 2*e*(3-e)≠0 := by
    have h0 : e≠0 := by intro ht;rw [ht] at he;norm_num at he
    have h3 : 3-e≠0 := by intro ht;rw [← sub_eq_zero.mp ht] at he;norm_num at he
    exact mul_ne_zero (mul_ne_zero (by norm_num) h0) h3
  intro i
  apply (mul_eq_zero.mp (show 2*e*(3-e)*a i=0 from ?_)).resolve_left hn
  have h := hV (i+1)
  rw [show i+1+1=i+2 by ring] at h
  linear_combination 9*hW i-(2*e+3)*hV i-6*h

private theorem opposites : ∀ i : Z,
    index (some i) 6=some (i+1) ∧ index (some (i+1)) 1=some i ∧
    index (some (i+3)) 5=some i ∧ index (some i) 2=some (i+3) ∧
    index (some i) 3=some (i+2) ∧ index (some (i+2)) 4=some i := by decide +kernel

theorem determines (he : e^2+e+2=0) (T : Idx → Idx → K)
    (hT : Satisfies e T) (h0 : T none (some 0)=0)
    (h1 : T none (some 1)=0) (h2 : T none (some 2)=0) : T=0 := by
  obtain ⟨hd,hs,ht⟩ := hT
  have inf (i : Idx) : T none i=0 := by
    cases i with
    | none => exact hd _
    | some i => exact vanishes he (ht none) h0 h1 h2 i
  let f (i j:Z) := T (some i) (index (some i) j)
  let a (i:Z) := f i 1
  let b (i:Z) := f i 2
  have hz (i:Z) : f i 0=0 := by
    simp only [f,index,ite_true]
    rw [hs,inf,neg_zero]
  have h (i:Z) : f i 3=(1+e)*a i+e*b i ∧ f i 4= -a i-b i ∧
      f i 5= -a i-(1+e)*b i ∧ f i 6= -e*a i+b i :=
    entries he (ht (some i)) (hz i)
  have hb (i:Z) : b i=e*a i-a (i+1) := by
    have hv : f i 6= -a (i+1) := by
      unfold a f
      rw [(opposites i).1,(opposites i).2.1,hs]
    linear_combination hv-(h i).2.2.2
  have hp (i:Z) : e*a i-a (i+1)+a (i+3)+(1+e)*a (i+4)=0 := by
    have hv : f (i+3) 5= -b i := by
      unfold b f
      rw [(opposites i).2.2.1,(opposites i).2.2.2.1,hs]
    rw [(h (i+3)).2.2.1,hb,hb,show i+3+1=i+4 by ring] at hv
    linear_combination hv + a (i+3)*he
  have hr (i:Z) : a i+e*a (i+1)+(1+e)*a (i+2)-a (i+3)=0 := by
    have hv : f i 3= -f (i+2) 4 := by
      unfold f
      rw [(opposites i).2.2.2.2.1,(opposites i).2.2.2.2.2,hs]
    rw [(h i).1,(h (i+2)).2.1,hb,hb,show i+2+1=i+3 by ring] at hv
    linear_combination -hv + a i*he
  have ha := close he a hp hr
  have ha' (i:Z) : b i=0 := by rw [hb,ha,ha,mul_zero,sub_zero]
  have all : ∀ i:Z, ∀ j:Idx, j=some i ∨ ∃ u:Z,index (some i) u=j := by decide +kernel
  funext i j
  cases i with
  | none => exact inf j
  | some i =>
    rcases all i j with rfl|⟨u,rfl⟩
    · exact hd _
    · exact vanishes he (ht (some i)) (hz i) (ha i) (ha' i) u

theorem rank_bound (he : e^2+e+2=0)
    (V : Submodule K (Idx → Idx → K)) (hV : ∀ T, T ∈ V → Satisfies e T) :
    Module.finrank K V ≤ 3 := by
  let g : V →ₗ[K] (Fin 3 → K) :=
    { toFun := fun T i => T.val none (some i.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).2
    intro T h
    apply Subtype.ext
    exact determines he T.val (hV T.val T.property) (congrFun h 0) (congrFun h 1) (congrFun h 2)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end FctCubeSeven.KleinTangent

/-!
Finite quotient estimate for the two-descent on the Klein twists.
Here V is the deeper formal subgroup and U is its predecessor.
The factor from the residue neighbourhood is separate from the
factor contributed by actual rational two torsion.
-/
namespace FctCubeSeven.KleinTangent

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

def twiceHom (G : Type*) [AddCommGroup G] : G →+ G where
  toFun x := x+x
  map_add' x y := add_add_add_comm x y x y
  map_zero' := zero_add _

abbrev torsion (G : Type*) [AddCommGroup G] := (twiceHom G).ker

private theorem finite_bound {J : Type*} [AddCommGroup J] [Finite J] (f : J →+ A)
    (hs : Function.Surjective f) (h₂ : ∀ x : A, x+x=0) :
    Nat.card A ≤ Nat.card (torsion J) := by
  let d := twiceHom J
  have h : d.range ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    change f (x+x)=0
    rw [map_add,h₂]
  have hc : Nat.card d.range ≤ Nat.card f.ker :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion h) (AddSubgroup.inclusion_injective h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := d.range))
  calc
    Nat.card d.range * Nat.card A ≤ Nat.card f.ker * Nat.card A := Nat.mul_le_mul_right _ hc
    _ = Nat.card J := AddSubgroup.card_ker_mul_card_of_surjective hs
    _ = Nat.card d.range * Nat.card (torsion J) := by
      rw [Nat.mul_comm,AddSubgroup.card_ker_mul_card_range]

theorem dyadic_bound (U V : AddSubgroup G) [Finite (G ⧸ V)] [Finite (torsion G)]
    (hstep : Nat.card (U.map (QuotientAddGroup.mk' V)) ≤ 8)
    (hnear : ∀ x : G, x+x ∈ V → ∃ t : G, t+t=0 ∧ x-t ∈ U)
    (f : G →+ A) (hs : Function.Surjective f) (h₂ : ∀ x : A, x+x=0)
    (hV : V ≤ f.ker) : Nat.card A ≤ 8 * Nat.card (torsion G) := by
  let π := QuotientAddGroup.mk' V
  let g := QuotientAddGroup.lift V f hV
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨π a,rfl⟩
  refine (finite_bound g hg h₂).trans ?_
  let H := U.map π
  have hc (z : torsion (G ⧸ V)) :
      ∃ p : H × torsion G, p.1.val + π p.2.val = z.val := by
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective V z.val
    have he : x+x ∈ V := by
      rw [←QuotientAddGroup.eq_zero_iff]
      change π (x+x)=0
      rw [map_add,hx]
      exact z.property
    obtain ⟨t,ht,hu⟩ := hnear x he
    refine ⟨(⟨π (x-t),x-t,hu,rfl⟩,⟨t,ht⟩),?_⟩
    change π (x-t)+π t=_
    rw [←map_add,sub_add_cancel,hx]
  choose c h using hc
  have hi : Function.Injective c := by
    intro x y he
    apply Subtype.ext
    rw [←h x,←h y,he]
  refine (Nat.card_le_card_of_injective c hi).trans ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ hstep

end FctCubeSeven.KleinTangent

/-!
Galois descent for the tangent estimate on the Klein twists.
A relation over the splitting field can be normalized at any nonzero
coefficient, then transferred to the base field by the trace.
-/
namespace FctCubeSeven.KleinTangent
open Octic.Flex
open scoped BigOperators

abbrev ArraySpace (L : Type) := Idx → Idx → L

def system {L : Type} [Field L] (e : L) : Submodule L (ArraySpace L) :=
  Submodule.ofLinearComb {T | Satisfies e T} ⟨0,by simp [Satisfies,CyclicRow]⟩ (by
    intro a ha b hb c d
    change Satisfies e a at ha
    change Satisfies e b at hb
    refine ⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩
    · simp [ha.1 i,hb.1 i]
    · simp only [Pi.add_apply,Pi.smul_apply,ha.2.1 i j,hb.2.1 i j,smul_neg,neg_add]
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination c * ha.2.2 i j + d * hb.2.2 i j)

variable (F : Type) {L : Type} [Field F] [Field L] [CharZero L]
  [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

def Permuted (T : Fin 4 → ArraySpace L) : Prop :=
  ∀ (σ : L ≃ₐ[F] L) (i j : Idx), ∃ k l, ∀ r, σ (T r k l) = T r i j

theorem descend_linear (T : Fin 4 → ArraySpace L) (he : Permuted F T)
    (hi : LinearIndependent F T) : LinearIndependent L T := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  by_contra hr
  let d (i : Fin 4) := (c r)⁻¹*c i
  have hd (k l : Idx) : ∑ i, d i*T i k l=0 := by
    have h := congrFun (congrFun hc k) l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [d,mul_assoc,←Finset.mul_sum,h,mul_zero]
  have hb : ∑ i, Algebra.trace F L (d i) • T i = 0 := by
    funext a b
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    simp only [Algebra.smul_def,trace_eq_sum_automorphisms,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨k,l,hkl⟩ := he σ a b
    have h := congrArg σ (hd k l)
    simp only [map_sum,map_mul,hkl,map_zero] at h
    exact h
  have hz := (Fintype.linearIndependent_iff.mp hi) _ hb r
  apply_fun algebraMap F L at hz
  rw [trace_eq_sum_automorphisms,map_zero] at hz
  simp [d,inv_mul_cancel₀ hr] at hz

theorem no_four {e : L} (he : e^2+e+2=0)
    (T : Fin 4 → ArraySpace L) (hp : Permuted F T)
    (hs : ∀ r, Satisfies e (T r)) (hi : LinearIndependent F T) : False := by
  have hl := descend_linear F T hp hi
  let V := system e
  let t (r : Fin 4) : V := ⟨T r,hs r⟩
  have ht : LinearIndependent L t := by
    apply LinearIndependent.of_comp V.subtype
    exact hl
  have h := ht.fintype_card_le_finrank.trans (rank_bound he V (fun _ h => h))
  norm_num at h

end FctCubeSeven.KleinTangent

/-!
A uniform finite-precision version of the three-dimensional bound.
On a compact family of normalized independent four-tuples, the
oriented cyclic trace equations cannot have arbitrarily small error.
-/
namespace FctCubeSeven.KleinTangent
open Octic.Flex

variable {L : Type} [NormedField L] [CharZero L]

def residual (e : L) (T : Fin 4 → ArraySpace L) (r : Fin 4) (i : Idx) (u : Z) : L :=
    T r i (index i (u+1)) + T r i (index i (u+2)) + T r i (index i (u+4))
      - e*T r i (index i u)

omit [CharZero L] in
theorem continuous_residual (e : L) : Continuous (residual e) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro i
  apply continuous_pi
  intro u
  unfold residual
  fun_prop

variable (F : Type) [Field F] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

theorem accuracy {e : L} (he : e^2+e+2=0)
    (S : Set (Fin 4 → ArraySpace L)) (hS : IsCompact S)
    (heq : ∀ T ∈ S, Permuted F T)
    (hdiag : ∀ T ∈ S, ∀ r i, T r i i=0)
    (hsym : ∀ T ∈ S, ∀ r i j, T r i j = -T r j i)
    (hind : ∀ T ∈ S, LinearIndependent F T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T ∈ S, ε ≤ ‖residual e T‖ := by
  by_cases h : S.Nonempty
  · obtain ⟨T,hT,hmin⟩ := hS.exists_isMinOn h (continuous_residual e).norm.continuousOn
    refine ⟨‖residual e T‖, norm_pos_iff.mpr ?_, fun x hx => hmin hx⟩
    intro hz
    refine no_four F he T (heq T hT) ?_ (hind T hT)
    exact fun r => ⟨hdiag T hT r,hsym T hT r,fun i u =>
      sub_eq_zero.mp (congrFun (congrFun (congrFun hz r) i) u)⟩
  exact ⟨1,one_pos,fun _ ht => False.elim (h ⟨_,ht⟩)⟩

end FctCubeSeven.KleinTangent

/-!
An independent binary reduction of a normalized four-tuple gives
linear independence over the dyadic field. The condition is closed
even for a ramified finite extension, where the norm may take
values strictly between one half and one.
-/
namespace FctCubeSeven.KleinTangent



private theorem binary_digit (x : ℚ_[2]) (h : ‖x‖ ≤ 1) :
    ∃ b : Bool, ‖(if b then 1 else 0 : ℚ_[2])-x‖ ≤ 1/2 := by
  let a : ℤ_[2] := ⟨x,h⟩
  have hv := PadicInt.toZMod_spec a
  rw [IsLocalRing.mem_maximalIdeal] at hv
  change ¬IsUnit _ at hv
  rw [PadicInt.not_isUnit_iff] at hv
  have hr : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide +kernel
  rcases hr (PadicInt.toZMod a) with h0|h1
  · refine ⟨false,?_⟩
    rw [h0,ZMod.cast_zero,sub_zero] at hv
    have ht : ‖x‖ < 1 := hv
    have hh := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using ht)
    simpa [one_div] using hh
  · refine ⟨true,?_⟩
    rw [h1,ZMod.cast_eq_val,ZMod.val_one,Nat.cast_one] at hv
    have ht : ‖x-1‖ < 1 := by
      change ‖((a-1 : ℤ_[2]) : ℚ_[2])‖ < 1 at hv
      exact hv
    have hh := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x-1) 0).mp (by simpa using ht)
    rw [norm_sub_rev]
    simpa [one_div] using hh

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[2] V] [IsUltrametricDist V]

def Normalized (x : Fin 4 → V) : Prop :=
    (∀ i, ‖x i‖ ≤ 1) ∧
    (∀ s : Finset (Fin 4), s.Nonempty → 1/2 < ‖∑ i ∈ s, x i‖)

theorem normalized_independent {x : Fin 4 → V}
    (hx : Normalized x) : LinearIndependent ℚ_[2] x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖c k‖)
    (Finset.univ_nonempty)
  have hj0 : 0 < ‖c j‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi) (hj i (Finset.mem_univ _))
  let d (k : Fin 4) := c k/c j
  have hd (k : Fin 4) : ‖d k‖ ≤ 1 := by
    rw [show d k=c k/c j from rfl,norm_div,div_le_one hj0]
    exact hj k (Finset.mem_univ _)
  have hdx : ∑ k, d k • x k = 0 := by
    simp only [d,div_eq_inv_mul,mul_smul,←Finset.smul_sum,hc,smul_zero]
  choose b hb using fun k => binary_digit _ (hd k)
  let s := Finset.univ.filter (fun k => b k=true)
  have hj' : j ∈ s := by
    have hj1 : b j=true := by
      by_contra h
      have hh := hb j
      rw [show d j=1 from div_self (norm_pos_iff.mp hj0),ite_eq_right h,zero_sub,
        norm_neg,norm_one] at hh
      norm_num at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj1⟩
  apply (not_le.mpr (hx.2 s ⟨j,hj'⟩))
  let t (k : Fin 4) := (if b k then 1 else 0 : ℚ_[2]) - d k
  have hsum : ∑ k, t k • x k = ∑ k ∈ s, x k := by
    simp only [t,sub_smul,Finset.sum_sub_distrib,hdx,sub_zero]
    rw [show s=Finset.univ.filter (fun k => b k=true) from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    cases b k <;> simp
  rw [←hsum]
  refine (Finset.univ_nonempty.norm_sum_le_sup'_norm (fun k => t k • x k)).trans ?_
  apply Finset.sup'_le
  intro k _
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hx.1 k)).trans (hb k)

omit [NormedSpace ℚ_[2] V] in
theorem normalized_closed : IsClosed {x : Fin 4 → V | Normalized x} := by
  simp only [Normalized,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le
    (continuous_apply i).norm continuous_const)) ?_
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro _
  have h := IsUltrametricDist.isOpen_closedBall (0 : V) (by norm_num : (1/2:ℝ) ≠ 0)
  have hc : Continuous (fun x : Fin 4 → V => ∑ i ∈ s, x i) :=
    continuous_finsetSum s (fun i _ => continuous_apply i)
  simpa only [Set.preimage,Set.mem_compl_iff,
    Metric.mem_closedBall,dist_zero_right,not_le] using h.isClosed_compl.preimage hc

end FctCubeSeven.KleinTangent

/-!
A finite group of exponent two represented by approximate dyadic
coordinates can have at most eight elements if its arrays satisfy
the oriented trace equations to sufficient precision.
-/
namespace FctCubeSeven.KleinTangent
open Octic.Flex
open IsUltrametricDist

variable {J : Type} [AddCommGroup J] [Finite J]

private theorem four_elements (hd : ∀ j : J, j+j=0) (hc : 8 < Nat.card J) :
    ∃ b : Fin 4 → J, ∀ s : Finset (Fin 4), s.Nonempty → ∑ i ∈ s, b i ≠ 0 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let : Module (ZMod 2) J := AddCommGroup.zmodModule (fun j => by rw [two_smul,hd])
  have hr : 4 ≤ Module.finrank (ZMod 2) J := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at hc
    by_contra! h
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ h)
    exact (not_lt.mpr hm) hc
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank hr
  refine ⟨b,?_⟩
  rintro s ⟨i,hi⟩ hs
  have he : ∑ j, (if j ∈ s then 1 else 0 : ZMod 2) • b j = 0 := by
    simpa [ite_smul,← Finset.sum_filter] using hs
  have h := Fintype.linearIndependent_iff.mp hb _ he i
  simp [hi] at h

variable {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V]

theorem four_normalized (hd : ∀ j : J, j+j=0) (hc : 8 < Nat.card J)
    (f : J → V) (hz : f 0=0) (hlt : ∀ j ≠ 0, 1/2 < ‖f j‖)
    (hle : ∀ j, ‖f j‖ ≤ 1)
    (hadd : ∀ j k, ‖f (j+k) - (f j + f k)‖ ≤ 1/2) :
    ∃ b : Fin 4 → J, Normalized (f ∘ b) := by
  obtain ⟨b,hb⟩ := four_elements hd hc
  have hu (s : Finset (Fin 4)) : ‖f (∑ i ∈ s, b i) - ∑ i ∈ s, f (b i)‖ ≤ 1/2 := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      generalize ∑ j ∈ s, b j = t at *
      have he : ∀ x y z w : V, x - (y+w) = (x-(y+z))+(z-w) :=
        fun _ _ _ _ => by abel
      rw [he _ _ (f t)]
      exact (norm_add_le_max _ _).trans (max_le (hadd _ _) ih)
  refine ⟨b,fun i => hle (b i),?_⟩
  intro s hs
  by_contra! h
  apply (not_le_of_gt (hlt _ (hb _ hs)))
  rw [← sub_add_cancel (f (∑ i ∈ s, b i)) (∑ i ∈ s, f (b i))]
  exact (norm_add_le_max _ _).trans (max_le (hu s) h)

end FctCubeSeven.KleinTangent

/-!
A uniform residue layer bound over a finite Galois extension of the
dyadic field, allowing all possible simultaneous permutations of
the oriented labels and any group of exponent two.
-/
namespace FctCubeSeven.KleinTangent
open Octic.Flex

variable {L : Type} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
  [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] [IsUltrametricDist L]

private def admissible (L : Type) [NormedField L] [NormedAlgebra ℚ_[2] L] :
    Set (Fin 4 → ArraySpace L) :=
  {T | Normalized T ∧ Permuted ℚ_[2] T ∧
    (∀ r i, T r i i = 0) ∧ (∀ r i j, T r i j = -T r j i)}

omit [CharZero L] [IsGalois ℚ_[2] L] in
private theorem compact_admissible : IsCompact (admissible L) := by
  let : ProperSpace L := FiniteDimensional.proper ℚ_[2] L
  apply (isCompact_closedBall (0 : Fin 4 → ArraySpace L) 1).of_isClosed_subset
  · simp only [admissible,Set.ofPred_and]
    refine IsClosed.inter normalized_closed (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · simp only [Permuted,Set.ofPred_forall,Set.ofPred_exists]
      refine isClosed_iInter (fun σ => isClosed_iInter (fun i => isClosed_iInter (fun j =>
        isClosed_iUnion_of_finite (fun k => isClosed_iUnion_of_finite (fun l =>
          isClosed_iInter (fun r => isClosed_eq ?_ ?_))))))
      · exact σ.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)
      · fun_prop
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun r => isClosed_iInter (fun i => isClosed_eq ?_ continuous_const))
      fun_prop
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun r => isClosed_iInter (fun i =>
        isClosed_iInter (fun j => isClosed_eq ?_ ?_))) <;> fun_prop
  · intro T hT
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact hT.1.1

theorem eight_or_less {e : L} (he : e^2+e+2=0) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {J : Type} [AddCommGroup J] [Finite J],
      (∀ j : J, j+j=0) → ∀ f : J → ArraySpace L, f 0=0 →
      (∀ j ≠ 0, 1/2 < ‖f j‖) → (∀ j, ‖f j‖ ≤ 1) →
      (∀ j k, ‖f (j+k) - (f j + f k)‖ ≤ 1/2) →
      (∀ (σ : L ≃ₐ[ℚ_[2]] L) (i j : Idx), ∃ k l, ∀ r, σ (f r k l) = f r i j) →
      (∀ r i, f r i i=0) → (∀ r i j, f r i j = -f r j i) →
      (∀ r i u, ‖f r i (index i (u+1)) + f r i (index i (u+2)) + f r i (index i (u+4))
            - e*f r i (index i u)‖ < ε) → Nat.card J ≤ 8 := by
  obtain ⟨ε,hε,hb⟩ := accuracy ℚ_[2] he (admissible L) compact_admissible
    (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (fun _ h => normalized_independent h.1)
  refine ⟨ε,hε,?_⟩
  intro J _ _ hd f hz hlt hle hadd hp hi hj hu
  by_contra! h
  obtain ⟨b,hb'⟩ := four_normalized hd h f hz hlt hle hadd
  have hT : f ∘ b ∈ admissible L := by
    refine ⟨hb',?_,fun r => hi (b r),fun r => hj (b r)⟩
    intro σ i j
    obtain ⟨k,l,hkl⟩ := hp σ i j
    exact ⟨k,l,fun r => hkl (b r)⟩
  exact (not_lt_of_ge (hb _ hT)) ((pi_norm_lt_iff hε).mpr (fun r =>
    (pi_norm_lt_iff hε).mpr (fun i => (pi_norm_lt_iff hε).mpr (hu (b r) i))))

end FctCubeSeven.KleinTangent

/-!
The three directed Paley neighbours of the quotient indexed by
an oriented pair of flex triangles are its geometric cyclic trace,
including multiplicities at the fixed points of the rotation.
-/
namespace FctCubeSeven.Cyclic.Family
open Matrix Octic Octic.Flex TripleTrace
open scoped Classical

def origin : Idx → Word
  | none => []
  | some i => .h :: .s :: List.replicate i.val .d

def quotientWord (i : Idx) (u : ZMod 7) : Word :=
  List.replicate u.val .d ++ origin i

set_option maxHeartbeats 9000000 in
theorem coordinates : ∀ i : Idx, ∀ u : ZMod 7,
    act (quotientWord i u) none=i ∧
    ∀ v : ZMod 7, act (quotientWord i u) (some v)=KleinTangent.index i (u+v) := by
  decide +kernel

variable {K : Type} [Field K] [CharZero K] {ζ j : K} {x v w : Fin 3 → K}

theorem recorded_row (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (i : Idx) (u : ZMod 7) : projection ζ v i (KleinTangent.index i u) =
      value (mat ζ (quotientWord i u) *ᵥ v) := by
  have h := recorded hζ hx hv (quotientWord i u)
  rw [(coordinates i u).1,(coordinates i u).2,add_zero] at h
  exact h

theorem projected_trace (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (i : Idx) (u : ZMod 7) :
    projection ζ v i (KleinTangent.index i (u+1))+
    projection ζ v i (KleinTangent.index i (u+2))+
    projection ζ v i (KleinTangent.index i (u+4)) =
      orbitSum ζ v value [.d] (quotientWord i u) := by
  let b := quotientWord i u
  have h1 := recorded hζ hx hv (.d::b)
  have h2 := recorded hζ hx hv (.d::.h::b)
  have h4 := recorded hζ hx hv (.d::.k::b)
  change projection ζ v (act b none) (act b (some 1))=_ at h1
  change projection ζ v (act b none) (act b (some 2))=_ at h2
  change projection ζ v (act b none) (act b (some 4))=_ at h4
  have hr := (coordinates i u).1
  have hn := (coordinates i u).2
  change act b none=i at hr
  change ∀ v, act b (some v)=_ at hn
  rw [hr,hn 1] at h1
  rw [hr,hn 2] at h2
  rw [hr,hn 4] at h4
  rw [h1,h2,h4]
  simp only [orbitSum,mat,gen,mul_one,←mulVec_mulVec,b]

theorem trace_edges (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j) (hv : Clean v)
    (hw : Clean w) (i : Idx) (u : ZMod 7) :
    edge ζ v w i (KleinTangent.index i (u+1))+
    edge ζ v w i (KleinTangent.index i (u+2))+
    edge ζ v w i (KleinTangent.index i (u+4)) =
      orbitSum ζ v value [.d] (quotientWord i u) -
      orbitSum ζ w value [.d] (quotientWord i u) := by
  rw [← projected_trace hζ hx hv,← projected_trace hζ hx hw]
  unfold edge
  abel

/-- The row equations on the actual image of a difference of points,
assuming the logarithm of the single geometric cyclic trace. -/
theorem edge_equations {L : Type} [Field L] [CharZero L] (e : L)
    (log : (E K).Point →+ L)
    (hζ : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (hv : Clean v) (hn : v≠0) (hw : Clean w) (hm : w≠0)
    (hφ : ∀ b : Word,
      log (orbitSum ζ v value [.d] b - orbitSum ζ w value [.d] b) =
        e * log (value (mat ζ b *ᵥ v)-value (mat ζ b *ᵥ w))) :
    KleinTangent.Satisfies e (fun i l => log (edge ζ v w i l)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [edge,projection]
  · intro i l
    dsimp only
    rw [flip hζ hx hv hn hw hm l i,map_neg]
  · intro i u
    rw [←map_add,←map_add,trace_edges hζ hx hv hw,hφ]
    unfold edge
    dsimp only
    rw [recorded_row hζ hx hv,recorded_row hζ hx hw]

end FctCubeSeven.Cyclic.Family

end

section

/-! The exact rational points centered in the two surviving C8 disks,
with rational descent of their projective equivalence. -/
namespace FctCubeSeven.Smooth.C8Actual

open Octic

def markZ (b : Bool) : Fin 3 → ℤ :=
  if b then ![2, -1, 0] else ![0, 0, 1]

def mark (b : Bool) : Pull.V ℚ :=
  fun j => (markZ b j : ℚ)

def ratio (b : Bool) : ℤ × ℕ :=
  if b then (47115753283486929654647, 61177882701934324623816) else (-8, 1)

theorem mark_quartic (b : Bool) : Pull.fi 7 (mark b) = 0 := by
  cases b <;> decide +kernel

theorem mark_primitive (b : Bool) :
    PrimitiveRep (markZ b 0) (markZ b 1) (markZ b 2) := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  cases b
  · right
    right
    simpa only [markZ, Bool.false_eq_true, if_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_one]
      using (one_ne_zero : (1 : ZMod p) ≠ 0)
  · right
    left
    simpa only [markZ, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_one]
      using (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))

theorem mark_mem (b : Bool) : (7, mark b 0, mark b 1, mark b 2, ratio b) ∈ PointTable := by
  cases b <;> decide +kernel

theorem mark_ne (b : Bool) : mark b ≠ 0 := by
  intro h
  cases b
  · have he : (1 : ℚ) = 0 := by simpa [mark, markZ] using congrFun h 2
    exact one_ne_zero he
  · have he : (-1 : ℚ) = 0 := by simpa [mark, markZ] using congrFun h 1
    exact neg_ne_zero.mpr one_ne_zero he

theorem known_of_rat_smul {q : Pull.V ℚ} (b : Bool) {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (h : q = c₀ • mark b) : KnownPoint 7 (q 0) (q 1) (q 2) := by
  subst q
  exact ⟨_, _, _, _, mark_mem b, c₀, hc₀, rfl, rfl, rfl⟩

/-- A field extension cannot produce a new projective identification
    between rational points. -/
theorem rational_smul_of_incl {K : Type} [Field K] [CharZero K]
    {q o : Pull.V ℚ} (ho : o ≠ 0) {c : K} (hc : c ≠ 0)
    (h : (Pull.incl q : Pull.V K) = c • Pull.incl o) :
    ∃ r : ℚ, r ≠ 0 ∧ q = r • o := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, o j ≠ 0 := by
    by_contra! he
    exact ho (funext he)
  let r := q j / o j
  have hj' : (o j : K) ≠ 0 := by exact_mod_cast hj
  have hr : (r : K) = c := by
    change ((q j / o j : ℚ) : K) = c
    rw [Rat.cast_div, div_eq_iff hj']
    exact congrFun h j
  refine ⟨r, ?_, ?_⟩
  · intro hr₀
    apply hc
    rw [← hr, hr₀, Rat.cast_zero]
  · funext i
    have hi : (q i : K) = (r : K) * (o i : K) := by
      rw [hr]
      exact congrFun h i
    change q i = r * o i
    exact_mod_cast hi

theorem known_of_equal_incl_rays {K : Type} [Field K] [CharZero K]
    {q : Pull.V ℚ} (b : Bool) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : c • (Pull.incl q : Pull.V K) = d • Pull.incl (mark b)) :
    KnownPoint 7 (q 0) (q 1) (q 2) := by
  have hh := congrArg (fun v : Pull.V K => c⁻¹ • v) h
  have he : (Pull.incl q : Pull.V K) = (c⁻¹ * d) • Pull.incl (mark b) := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
  obtain ⟨r, hr, hrq⟩ :=
    rational_smul_of_incl (mark_ne b) (mul_ne_zero (inv_ne_zero hc) hd) he
  exact known_of_rat_smul b hr hrq

/-- The original coefficients are recentered at either surviving mark
without selecting any new local relation. -/
theorem center_relation {G : Type} [AddCommGroup G] {P O A : G} {a h k : ℤ}
    (hR : a • (P - O) = h • (A - O) + k • (-((4 : ℕ) • O))) (b : Bool) :
    (if b then a - h else -h) • (A - O) + (-k) • (-((4 : ℕ) • O)) +
      a • (P - if b then A else O) = 0 := by
  have hz : a • (P - O) - (h • (A - O) + k • (-((4 : ℕ) • O))) = 0 :=
    sub_eq_zero.mpr hR
  cases b
  · change (-h) • (A - O) + (-k) • (-((4 : ℕ) • O)) + a • (P - O) = 0
    rw [← hz]
    simp only [neg_zsmul]
    abel
  · change (a - h) • (A - O) + (-k) • (-((4 : ℕ) • O)) + a • (P - A) = 0
    rw [← hz]
    simp only [sub_zsmul, neg_zsmul, zsmul_sub]
    abel

end FctCubeSeven.Smooth.C8Actual

end
