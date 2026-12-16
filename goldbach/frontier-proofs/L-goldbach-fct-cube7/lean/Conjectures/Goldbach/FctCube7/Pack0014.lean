import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Field
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.FctCube7.Pack0012
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube7.Pack0013
import Mathlib.RingTheory.Valuation.ValuationSubring

section

/-!
A short Weierstrass chord in the infinity chart. This extends the
sixth-quartic calculation to a nonzero constant term, including the
tangent case. The two divided differences also give the formula
over a deep two-adic ball without dividing by a small difference.
-/
namespace FctCubeSeven.C5.Formal
open WeierstrassCurve WeierstrassCurve.Affine

variable {K k : Type} [Field K] [Field k]

abbrev W (B C : K) : Affine K := ⟨0,0,0,B,C⟩

theorem eqn {B C x y : K} (p : (W B C).Equation x y) : y^2=x^3+B*x+C := by
  simpa only [W,zero_mul,add_zero] using ((W B C).equation_iff x y).mp p

theorem slope_laws [DecidableEq K] {B C x y u v : K}
    (p : (W B C).Nonsingular x y) (q : (W B C).Nonsingular u v)
    (hxy : ¬ (x=u ∧ y=(W B C).negY u v)) :
    let m := (W B C).slope x u y v
    m*(x-u)=y-v ∧ x^2+x*u+u^2+B=m*(y+v) := by
  by_cases hx : x=u
  · have hy : y ≠ (W B C).negY u v := fun h => hxy ⟨hx,h⟩
    have hyv := Y_eq_of_Y_ne p.1 q.1 hx hy
    subst u
    subst v
    have hn := sub_ne_zero.mpr hy
    dsimp only
    rw [slope_of_Y_ne rfl hy]
    constructor
    · ring
    · dsimp only [W,negY] at hn ⊢
      rw [show y+y=y-(-y-0*x-0) by ring,div_mul_cancel₀ _ hn]
      ring
  · dsimp only
    rw [slope_of_X_ne hx]
    refine ⟨div_mul_cancel₀ _ (sub_ne_zero.mpr hx),?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hx)]
    have ha := eqn p.1
    have hb := eqn q.1
    linear_combination hb-ha

set_option maxHeartbeats 1600000 in
private theorem secant (B C x u m h : k)
    (h1 : (m*x+h)^2=x^3+B*x+C)
    (h2 : x^2+x*u+u^2+B=m*((m*x+h)+(m*u+h)))
    (hy : m*x+h ≠ 0) (hv : m*u+h ≠ 0)
    (α γ : k)
    (hd : 1-B*(-x/(m*x+h))*(-1/(m*x+h)+ -1/(m*u+h))-
        C*((-1/(m*x+h))^2+(-1/(m*x+h))*(-1/(m*u+h))+(-1/(m*u+h))^2) ≠ 0)
    (ha : (1-B*(-x/(m*x+h))*(-1/(m*x+h)+ -1/(m*u+h))-
        C*((-1/(m*x+h))^2+(-1/(m*x+h))*(-1/(m*u+h))+(-1/(m*u+h))^2))*α =
      (-x/(m*x+h))^2+(-x/(m*x+h))*(-u/(m*u+h))+(-u/(m*u+h))^2+B*(-1/(m*u+h))^2)
    (hg : γ= -1/(m*x+h)-α*(-x/(m*x+h))) (he : 1+B*α^2+C*α^3 ≠ 0) :
    let t := m^2-x-u
    let r := m*t+h
    r ≠ 0 ∧ t/r= -x/(m*x+h)+ -u/(m*u+h)+(2*B*α*γ+3*C*α^2*γ)/(1+B*α^2+C*α^3) ∧ 1/r=α*(t/r)-γ := by
  let t := m^2-x-u
  let r := m*t+h
  have h3 : x*u*t=h^2-C := by
    unfold t
    linear_combination -h1-x*h2
  have hm : m+h*α=0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero,mul_add,mul_left_comm _ h,ha]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hv))
    rw [mul_zero]
    calc
      _ = m*((m*x+h)^2*(m*u+h)^2-B*x*((m*u+h)^2+(m*x+h)*(m*u+h))-
          C*((m*u+h)^2+(m*x+h)*(m*u+h)+(m*x+h)^2))+
          h*(x^2*(m*u+h)^2+x*u*(m*x+h)*(m*u+h)+u^2*(m*x+h)^2+B*(m*x+h)^2) := by
        clear h1
        field_simp; ring
      _ = 0 := by
        unfold t at h3
        linear_combination (h*(m*x+h)^2 - m*x*((m*u+h)^2+(m*x+h)*(m*u+h)))*h2 -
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
  have hprod : (m*x+h)*(m*u+h)*r=h^3*(1+B*α^2+C*α^3) := by
    calc
      _ = h*(h^2+B*m^2)-C*m^3 := by
        unfold r t
        unfold t at h3
        linear_combination m^3*h3-m^2*h*h2
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hm]; ring
  have hr : r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hprod
    exact (mul_ne_zero (pow_ne_zero 3 hh) he) hprod.symm
  have hsum : t*(m*x+h)*(m*u+h)+x*(m*u+h)*r+u*(m*x+h)*r=2*B*m*h-3*C*m^2 := by
    unfold r t
    unfold t at h3
    linear_combination 3*m^2*h3-2*m*h*h2
  have hz : t/r+x/(m*x+h)+u/(m*u+h)=(2*B*α*γ+3*C*α^2*γ)/(1+B*α^2+C*α^3) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hy hv) hr)
    conv => rhs; rw [hprod]
    calc
      _ = t*(m*x+h)*(m*u+h)+x*(m*u+h)*r+u*(m*x+h)*r := by field_simp
      _ = 2*B*m*h-3*C*m^2 := hsum
      _ = _ := by
        rw [mul_assoc (h^3),mul_div_cancel₀ _ he]
        rw [eq_neg_of_add_eq_zero_left hm]
        linear_combination -(2*B*h^2*α+3*C*h^2*α^2)*hc
  refine ⟨hr,?_,?_⟩
  · change t/r=_
    linear_combination hz
  · change 1/r=α*(t/r)-γ
    field_simp
    unfold r
    linear_combination t*hk+hc

set_option maxHeartbeats 850000 in
theorem chord [DecidableEq K] {B C x y u v : K}
    (p : (W B C).Nonsingular x y) (q : (W B C).Nonsingular u v)
    (hxy : ¬ (x=u ∧ y=(W B C).negY u v)) (hy : y ≠ 0) (hv : v ≠ 0)
    (α γ : K)
    (hd : 1-B*(-x/y)*(-1/y+ -1/v)-C*((-1/y)^2+(-1/y)*(-1/v)+(-1/v)^2) ≠ 0)
    (ha : (1-B*(-x/y)*(-1/y+ -1/v)-C*((-1/y)^2+(-1/y)*(-1/v)+(-1/v)^2))*α =
      (-x/y)^2+(-x/y)*(-u/v)+(-u/v)^2+B*(-1/v)^2)
    (hg : γ= -1/y-α*(-x/y)) (he : 1+B*α^2+C*α^3 ≠ 0) :
    let m := (W B C).slope x u y v
    let X := (W B C).addX x u m
    let Y := (W B C).addY x u y m
    Y ≠ 0 ∧ -X/Y= -x/y+ -u/v+(2*B*α*γ+3*C*α^2*γ)/(1+B*α^2+C*α^3) ∧
      -1/Y=α*(-X/Y)-γ := by
  let m := (W B C).slope x u y v
  let h := y-m*x
  obtain ⟨hm,hm2⟩ := slope_laws p q hxy
  have hy' : y=m*x+h := by unfold h; ring
  have hv' : v=m*u+h := by unfold h; linear_combination hm
  have hp := eqn p.1
  let t := m^2-x-u
  have hx3 : (W B C).addX x u m = t := by simp [addX,t]
  have hy3 : (W B C).addY x u y m = -(m*t+h) := by
    rw [addY,negAddY,negY,hx3]
    dsimp only [W,h]
    ring
  change x^2+x*u+u^2+B=m*(y+v) at hm2
  rw [hy',hv'] at hd ha hm2
  rw [hy'] at hy hg hp
  rw [hv'] at hv
  have hn := secant B C x u m h hp hm2 hy hv α γ hd ha hg he
  dsimp only
  rw [hx3,hy3,hy',hv']
  simpa only [neg_ne_zero,neg_div_neg_eq] using hn

end FctCubeSeven.C5.Formal

/-!
An ultrametric chart at infinity on the elliptic quotient of the Klein
quartic. The Vieta identities give both the first derivative of addition
and the exact norm of doubling, over every two-adic extension.
-/
noncomputable section
namespace FctCubeSeven.C5.Formal
open WeierstrassCurve WeierstrassCurve.Affine

abbrev E (L : Type) [Field L] := W (-35:L) (-98)

section
variable {L : Type} [Field L]

def t : (E L).Point → L
  | .zero => 0
  | .some x y _ => -x/y

def w : (E L).Point → L
  | .zero => 0
  | .some _ y _ => -1/y

theorem chart (P : (E L).Point) :
    w P * (1 - ((-35:L)*t P*w P + (-98:L)*w P^2)) = t P^3 := by
  cases P with
  | zero => simp [t,w]
  | some x y p =>
    by_cases hy : y = 0
    · simp [t,w,hy]
    have he := eqn p.1
    dsimp only [t,w]
    field_simp
    linear_combination -he

theorem neg_t (P : (E L).Point) : t (-P) = -t P := by
  cases P with
  | zero => change (0:L) = -0; rw [neg_zero]
  | some x y p => simp [t,negY,E,W,neg_div,div_neg]

theorem neg_w (P : (E L).Point) : w (-P) = -w P := by
  cases P with
  | zero => change (0:L) = -0; rw [neg_zero]
  | some x y p => simp [w,negY,E,W,neg_div]

end

variable {L : Type} [NormedField L] {r : ℝ} {P Q : (E L).Point}

def Near (r : ℝ) (P : (E L).Point) : Prop :=
  (P = 0 ∨ w P ≠ 0) ∧ ‖t P‖ ≤ r ∧ ‖w P‖ ≤ r

theorem origin (hr : 0 ≤ r) : Near r (0 : (E L).Point) := by
  exact ⟨Or.inl rfl, by change ‖(0:L)‖ ≤ r; rwa [norm_zero],
    by change ‖(0:L)‖ ≤ r; rwa [norm_zero]⟩

theorem Near.neg (h : Near r P) : Near r (-P) := by
  rcases h with ⟨h₀,h₁,h₂⟩
  refine ⟨?_,by rwa [neg_t,norm_neg],by rwa [neg_w,norm_neg]⟩
  rcases h₀ with h₀|h₀
  · exact Or.inl (by rw [h₀,Point.neg_zero])
  · exact Or.inr (by rwa [neg_w,neg_ne_zero])

theorem Near.increase (hp : Near r P) {s : ℝ} (h : r ≤ s) : Near s P :=
  ⟨hp.1,hp.2.1.trans h,hp.2.2.trans h⟩

private theorem product {x y : L} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x*y‖ ≤ r^2 := by
  rw [norm_mul,sq]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem times {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x*y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

private theorem square {x : L} (hx : ‖x‖ ≤ r) : ‖x^2‖ ≤ r^2 := by
  rw [sq]
  exact product hx hx

private theorem y_ne {x y : L} {p : (E L).Nonsingular x y}
    (h : Near r (.some x y p)) : y ≠ 0 := by
  intro hy
  rcases h.1 with h'|h'
  · cases h'
  · exact h' (by simp [w,hy])

variable [IsUltrametricDist L]

theorem sum {x y : L} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem diff {x y : L} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact sum hx (by rwa [norm_neg])

private theorem small {x : L} (hr : r ≤ 1/4) (hx : ‖x‖ ≤ r) : ‖1+x‖ = 1 := by
  have h : ‖x‖ < ‖(1:L)‖ := by rw [norm_one]; linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le,norm_one]

private theorem small_neg {x : L} (hr : r ≤ 1/4) (hx : ‖x‖ ≤ r) : ‖1-x‖ = 1 := by
  rw [sub_eq_add_neg]
  exact small hr (by rwa [norm_neg])

theorem scalarB : ‖(-35:L)‖ ≤ 1 := by
  rw [norm_neg]
  exact IsUltrametricDist.norm_natCast_le_one L 35

theorem scalarC : ‖(-98:L)‖ ≤ 1 := by
  rw [norm_neg]
  exact IsUltrametricDist.norm_natCast_le_one L 98

theorem Near.norm_w (hp : Near r P) (hr : r ≤ 1/4) : ‖w P‖ = ‖t P‖^3 := by
  have hr₁ : r ≤ 1 := by linarith
  have hu : ‖1 - ((-35:L)*t P*w P + (-98:L)*w P^2)‖ = 1 := small_neg hr (sum (times (times scalarB (hp.2.1.trans hr₁)) hp.2.2)
    (times scalarC (by rw [sq]; exact times (hp.2.2.trans hr₁) hp.2.2)))
  have he := congrArg norm (chart P)
  rwa [norm_mul,norm_pow,hu,mul_one] at he

theorem Near.tighter (hp : Near r P) (hr : r ≤ 1/4) : Near ‖t P‖ P := by
  refine ⟨hp.1,le_rfl,?_⟩
  have h : ‖t P‖ ≤ 1 := hp.2.1.trans (by linarith)
  rw [hp.norm_w hr,pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

theorem Near.t_nonzero (hp : Near r P) (hr : r ≤ 1/4) (hP : P ≠ 0) : t P ≠ 0 := by
  intro h
  apply hp.1.resolve_left hP
  exact norm_eq_zero.mp (by rw [hp.norm_w hr,h,norm_zero];norm_num)

variable [DecidableEq L]

set_option maxHeartbeats 1100000 in
theorem Near.plus (hr : 0 < r) (hr' : r ≤ 1/4) (hp : Near r P) (hq : Near r Q) :
    Near r (P+Q) ∧ ‖t (P+Q) - (t P + t Q)‖ ≤ r^2 := by
  have hr₁ : r ≤ 1 := by linarith
  have hr₂ : r^2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr.le hr₁
  have hr₃ := sq_nonneg r
  rcases P with _|⟨x,y,p⟩
  · change Near r (0+Q) ∧ ‖t (0+Q) - (0+t Q)‖ ≤ r^2
    rw [zero_add,zero_add,sub_self,norm_zero]
    exact ⟨hq,hr₃⟩
  rcases Q with _|⟨u,v,q⟩
  · rw [show (Point.zero : (E L).Point)=0 by rfl,add_zero]
    simpa only [show t (0:(E L).Point)=0 by rfl,add_zero,sub_self,norm_zero] using
      And.intro hp hr₃
  by_cases hxy : x=u ∧ y=(E L).negY u v
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨origin hr.le,?_⟩
    have hh : t (.some x y p) + t (.some u v q) = 0 := by
      have hy : y = -v := by simpa [E,W,negY] using hxy.2
      simp [t,hxy.1,hy,neg_div,div_neg]
    rw [hh,show t (0:(E L).Point)=0 by rfl,sub_zero,norm_zero]
    exact hr₃
  let a := -x/y
  let b := -u/v
  let d := -1/y
  let e := -1/v
  have h₁ : ‖a‖ ≤ r := hp.2.1
  have h₂ : ‖b‖ ≤ r := hq.2.1
  have h₃ : ‖d‖ ≤ r := hp.2.2
  have h₄ : ‖e‖ ≤ r := hq.2.2
  let D := 1-(-35:L)*a*(d+e)-(-98:L)*(d^2+d*e+e^2)
  let N := a^2+a*b+b^2+(-35:L)*e^2
  let α := N/D
  let γ := d-α*a
  let A := 1+(-35:L)*α^2+(-98:L)*α^3
  let β := (2*(-35:L)*α*γ+3*(-98:L)*α^2*γ)/A
  have hd : ‖D‖ = 1 := by
    unfold D
    rw [← sub_add_eq_sub_sub]
    exact small_neg hr' ((sum (product (times scalarB h₁) (sum h₃ h₄))
      (times scalarC (sum (sum (square h₃) (product h₃ h₄)) (square h₄)))).trans hr₂)
  have hd' : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hα : ‖α‖ ≤ r^2 := by
    rw [show α=N/D by rfl,norm_div,hd,div_one]
    exact sum (sum (sum (square h₁) (product h₁ h₂)) (square h₂))
      (times scalarB (square h₄))
  have hαr := hα.trans hr₂
  have hγ : ‖γ‖ ≤ r := diff h₃ (times (hαr.trans hr₁) h₁)
  have hA : ‖A‖=1 := by
    unfold A
    rw [add_assoc]
    apply small hr'
    exact sum (times scalarB ((square hαr).trans hr₂))
      (times scalarC (by rw [pow_succ];exact times ((square hαr).trans (hr₂.trans hr₁)) hαr))
  have hA' : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA];norm_num)
  have hβ : ‖β‖ ≤ r^2 := by
    unfold β
    rw [norm_div,hA,div_one]
    have hB : ‖(2:L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 2
    have hC : ‖(3:L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 3
    exact sum (product (times (times hB scalarB) hαr) hγ)
      (product (times (times hC scalarC) ((square hαr).trans hr₂)) hγ)
  obtain ⟨hy,hx,hw⟩ := chord p q hxy (y_ne hp) (y_ne hq) α γ hd'
    (mul_div_cancel₀ N hd') rfl hA'
  rw [Point.add_some hxy]
  refine ⟨⟨Or.inr (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy),?_,?_⟩,?_⟩
  · dsimp only [t]
    rw [hx]
    exact sum (sum h₁ h₂) (hβ.trans hr₂)
  · dsimp only [w]
    rw [hw,hx]
    exact diff (times (hαr.trans hr₁) (sum (sum h₁ h₂) (hβ.trans hr₂))) hγ
  · dsimp only [t]
    rw [hx,add_sub_cancel_left]
    exact hβ

variable [NormedAlgebra ℚ_[2] L]

omit [IsUltrametricDist L] [DecidableEq L] in
theorem norm_two : ‖(2:L)‖ = 1/2 := by
  have h := norm_algebraMap' L (2:ℚ_[2])
  rw [map_ofNat] at h
  have he := Padic.norm_p (p:=2)
  norm_num at he
  rw [h,he]

theorem Near.twice (_hr : 0 < r) (hr' : r ≤ 1/4) (hp : Near r P) :
    ‖t (2 • P)‖ = ‖t P‖/2 := by
  by_cases hP : P = 0
  · subst P
    simp [show t (0:(E L).Point)=0 by rfl]
  have h := hp.tighter hr'
  have hh := norm_pos_iff.mpr (hp.t_nonzero hr' hP)
  have hq := hp.2.1.trans hr'
  obtain ⟨_,he⟩ := h.plus hh hq h
  have hu : ‖t P + t P‖ = ‖t P‖/2 := by
    rw [← two_mul,norm_mul,norm_two]; ring
  rw [two_nsmul,← hu]
  by_contra hne
  have hn : ‖t (P+P)‖ ≠ ‖-(t P+t P)‖ := by rwa [norm_neg]
  rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn,norm_neg] at he
  have hf := (le_max_right _ _).trans he
  rw [hu] at hf
  nlinarith

theorem Near.doubled (hr : 0 < r) (hr' : r ≤ 1/4) (hp : Near r P) :
    Near (r/2) (2 • P) := by
  have hq : Near r (2 • P) := by rw [two_nsmul]; exact (hp.plus hr hr' hp).1
  apply (hq.tighter hr').increase
  rw [hp.twice hr hr']
  exact div_le_div_of_nonneg_right hp.2.1 (by norm_num)

end FctCubeSeven.C5.Formal
end

/-!
Compactness of the elliptic quotient over a local field. No choice of
topology on the abstract point group is needed. A sequence not converging
to infinity has bounded affine coordinates along a subsequence. A bounded
subtraction slope at coincident limits would force a singularity.
-/
noncomputable section
namespace FctCubeSeven.C5.Formal
open WeierstrassCurve WeierstrassCurve.Affine
open Filter Metric Topology

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {r : ℝ} {x y : L}

private theorem rad (hr : 0 < r) (hr' : r ≤ 1/4) : 1 ≤ 1/r^2 := by
  rw [le_div_iff₀ (by positivity),one_mul]
  nlinarith

private theorem outside (hr : 0 < r) (hr' : r ≤ 1/4)
    {p : (E L).Nonsingular x y} (h : ¬Near r (.some x y p)) : ‖x‖ ≤ 1/r^2 := by
  by_contra! hx
  have h₁ := (rad hr hr').trans_lt hx
  have hx₀ : 0 < ‖x‖ := lt_trans zero_lt_one h₁
  have hu : ‖x‖^3 ≤ ‖y‖^2 := by
    have hx' : ‖x^3‖ ≤ max (‖y‖^2) ‖x‖ := by
      have hh : x^3 = y^2-((-35:L)*x+(-98:L)) := by linear_combination -eqn p.1
      rw [hh]
      exact diff (by rw [norm_pow]; exact le_max_left _ _)
        ((sum (times scalarB le_rfl) (scalarC.trans h₁.le)).trans (le_max_right _ _))
    rw [norm_pow] at hx'
    have hl : ‖x‖ < ‖x‖^3 := by simpa using pow_lt_pow_right₀ h₁ (show 1<3 by decide)
    exact (le_max_iff.mp hx').resolve_right hl.not_ge
  have he : ‖x‖ < r * ‖y‖ := by
    apply (pow_lt_pow_iff_left₀ hx₀.le (mul_nonneg hr.le (norm_nonneg _))
      (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow]
    calc
      _ < ‖x‖^2 * (‖x‖*r^2) :=
        lt_mul_of_one_lt_right (by positivity) ((div_lt_iff₀ (by positivity)).mp hx)
      _ = r^2 * ‖x‖^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hy : y ≠ 0 := by intro hz;rw [hz,norm_zero,mul_zero] at he; exact hx₀.not_ge he.le
  apply h
  refine ⟨Or.inr (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy),?_,?_⟩
  · change ‖-x/y‖ ≤ r
    rw [norm_div,norm_neg]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr he.le
  · change ‖-1/y‖ ≤ r
    rw [norm_div,norm_neg,norm_one]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr (h₁.trans he).le

private theorem affine_bounds (hr : 0 < r) (hr' : r ≤ 1/4)
    {P : (E L).Point} (h : ¬Near r P) :
    ∃ x y : L, ∃ p : (E L).Nonsingular x y,
      P=.some x y p ∧ ‖x‖ ≤ 1/r^2 ∧ ‖y‖ ≤ (1/r^2)^3 := by
  cases P with
  | zero => exact (h (origin hr.le)).elim
  | some x y p =>
    have hx := outside hr hr' h
    have h₁ := rad hr hr'
    have h₃ := le_self_pow₀ h₁ (by decide : (3:ℕ)≠0)
    have he : ‖y^2‖ ≤ (1/r^2)^3 := by
      rw [eqn p.1]
      exact sum (sum (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _)
        (times scalarB (hx.trans h₃))) (scalarC.trans (h₁.trans h₃))
    rw [norm_pow] at he
    refine ⟨x,y,p,rfl,hx,?_⟩
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      (he.trans (le_self_pow₀ (h₁.trans h₃) (by decide)))

omit [IsUltrametricDist L] in
private theorem regular [CharZero L] (h : y^2=x^3+(-35:L)*x+(-98:L)) :
    (E L).Nonsingular x y := by
  rw [nonsingular_iff,equation_iff]
  simp only [zero_mul,add_zero,sub_zero]
  refine ⟨h,?_⟩
  by_contra! h'
  obtain ⟨hx,hy⟩ := h'
  have hy₀ : y=0 := by linear_combination hy/2
  rw [hy₀] at h
  have hx₀ : 5*x= -21 := by linear_combination (3*h-x*hx)/14
  have hh : (448:L) = 0 := by linear_combination -25*hx-3*(5*x-21)*hx₀
  norm_num at hh

private theorem bad_seq {P : ℕ → Prop} (h : ¬∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ¬ P (φ k) := by
  apply Nat.exists_strictMono_subsequence (P:=fun n => ¬P n)
  intro n
  by_contra! hn
  exact h ((eventually_gt_atTop n).mono fun k hk => hn k hk)

variable [DecidableEq L]

theorem Near.sub {P Q : (E L).Point} (hr : 0 < r) (hr' : r ≤ 1/4)
    (hp : Near r P) (hq : Near r Q) : Near r (P-Q) := by
  rw [sub_eq_add_neg]
  exact (hp.plus hr hr' hq.neg).1

def ball (L : Type) [NormedField L] [IsUltrametricDist L] [DecidableEq L]
    (hr : 0 < r) (hr' : r ≤ 1/4) : AddSubgroup (E L).Point :=
  ⟨⟨⟨{P | Near r P},fun hp hq => (Near.plus hr hr' hp hq).1⟩,origin hr.le⟩,
    fun hp => Near.neg hp⟩

private theorem slope_control (hr : 0 < r) (hr' : r ≤ 1/4)
    {u v : L} (p : (E L).Nonsingular x y) (q : (E L).Nonsingular u v)
    {R : ℝ} (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) (hR : 1/r^2 ≤ R)
    (h : ¬Near r (.some x y p - (.some u v q : (E L).Point))) :
    ∃ m : L, ‖m‖ ≤ R ∧ m*(x-u)=y+v ∧ x^2+x*u+u^2+(-35:L)=m*(y-v) := by
  have q' := (nonsingular_neg ..).mpr q
  rw [sub_eq_add_neg,Point.neg_some] at h
  have hn : ¬(x=u ∧ y=(E L).negY u ((E L).negY u v)) := by
    intro he
    rw [Point.add_of_Y_eq he.1 he.2] at h
    exact h (origin hr.le)
  rw [Point.add_some hn] at h
  let m := (E L).slope x u y ((E L).negY u v)
  have h₁ : ‖m^2-x-u‖ ≤ R := by
    have hb := (outside hr hr' h).trans hR
    simpa only [addX,E,W,zero_mul,add_zero,sub_zero,m] using hb
  have h₂ : ‖m^2‖ ≤ R := by
    rw [show m^2=m^2-x-u+u+x by ring]
    exact sum (sum h₁ hu) hx
  rw [norm_pow] at h₂
  have h₃ := (rad hr hr').trans hR
  refine ⟨m,le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (zero_le_one.trans h₃)
    (h₂.trans (le_self_pow₀ h₃ (by decide))),?_⟩
  have hh := slope_laws p q' hn
  simpa only [m,E,W,negY,zero_mul,neg_zero,add_zero,sub_eq_add_neg,neg_neg] using hh

variable [ProperSpace L]

set_option maxHeartbeats 950000 in
theorem affine_converges {x y : ℕ → L} {u v : L}
    (p : ∀ n, (E L).Nonsingular (x n) (y n)) (q : (E L).Nonsingular u v)
    {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R)
    (ht : Tendsto x atTop (𝓝 u)) (hw : Tendsto y atTop (𝓝 v))
    (hr : 0 < r) (hr' : r ≤ 1/4) :
    ∀ᶠ n in atTop, Near r (.some _ _ (p n) - (.some _ _ q : (E L).Point)) := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := bad_seq hh
  let A := max (max R ‖u‖) (1/r^2)
  choose m hm h₁ h₂ using fun n => slope_control hr hr' (p (φ n)) q
    ((hx _).trans (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _) (hbad n)
  have hc (n : ℕ) : m n ∈ closedBall (0:L) A := by rw [mem_closedBall,dist_zero_right];exact hm n
  obtain ⟨l,_,ψ,hψ,hl⟩ := (isCompact_closedBall (0:L) A).tendsto_subseq hc
  have hX := (ht.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have hY := (hw.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have he : l * (u-u) = v+v :=
    tendsto_nhds_unique_of_eventuallyEq (hl.mul (hX.sub tendsto_const_nhds))
      (hY.add tendsto_const_nhds) (Eventually.of_forall fun n => h₁ (ψ n))
  have hf : u^2+u*u+u^2+(-35:L)=l*(v-v) :=
    tendsto_nhds_unique_of_eventuallyEq
      ((((hX.pow 2).add (hX.mul tendsto_const_nhds)).add tendsto_const_nhds).add tendsto_const_nhds)
      (hl.mul (hY.sub tendsto_const_nhds)) (Eventually.of_forall fun n => h₂ (ψ n))
  have hn := ((E L).nonsingular_iff u v).mp q
  rcases hn.2 with h|h
  · apply h
    dsimp only [E,W]
    linear_combination -hf
  · apply h
    dsimp only [E,W]
    linear_combination -he

variable [CharZero L]

set_option maxHeartbeats 1000000 in
theorem sequential (X : ℕ → (E L).Point) :
    ∃ (P : (E L).Point) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ᶠ n in atTop, Near r (X (φ n)-P) := by
  by_cases h : ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ᶠ n in atTop, Near r (X n)
  · exact ⟨0,id,strictMono_id,fun r hr hr' => by simpa only [id,sub_zero] using h r hr hr'⟩
  obtain ⟨r,h⟩ := not_forall.mp h
  obtain ⟨hr,h⟩ := not_imp.mp h
  obtain ⟨hr',hh⟩ := not_imp.mp h
  obtain ⟨φ,hφ,hbad⟩ := bad_seq hh
  choose x y p he hx hy using fun n => affine_bounds hr hr' (hbad n)
  let R := 1/r^2
  have hc (n : ℕ) : x n ∈ closedBall (0:L) R := by rw [mem_closedBall,dist_zero_right];exact hx n
  have hc' (n : ℕ) : y n ∈ closedBall (0:L) (R^3) := by rw [mem_closedBall,dist_zero_right];exact hy n
  obtain ⟨u,_,ψ,hψ,hu⟩ := (isCompact_closedBall (0:L) R).tendsto_subseq hc
  obtain ⟨v,_,σ,hσ,hv⟩ := (isCompact_closedBall (0:L) (R^3)).tendsto_subseq
    (x:=y ∘ ψ) (fun n => hc' _)
  have ht := hu.comp hσ.tendsto_atTop
  have hf : v^2=u^3+(-35:L)*u+(-98:L) :=
    tendsto_nhds_unique_of_eventuallyEq (hv.pow 2)
      (((ht.pow 3).add (tendsto_const_nhds.mul ht)).add tendsto_const_nhds)
      (Eventually.of_forall fun n => eqn (p (ψ (σ n))).1)
  let q := regular hf
  refine ⟨.some u v q,(φ ∘ ψ) ∘ σ,(hφ.comp hψ).comp hσ,?_⟩
  intro s hs hs'
  have hsub := affine_converges (fun n => p (ψ (σ n))) q
    (fun n => hx (ψ (σ n))) ht hv hs hs'
  exact hsub.mono fun n hn => by simp only [Function.comp_apply,he]; exact hn

theorem finite_ball (L : Type) [NormedField L] [IsUltrametricDist L] [DecidableEq L]
    [ProperSpace L] [CharZero L] (hr : 0 < r) (hr' : r ≤ 1/4) :
    Finite ((E L).Point ⧸ ball L hr hr') := by
  classical
  by_contra hf
  let H := ball L hr hr'
  have hi : Infinite ((E L).Point ⧸ H) := ⟨hf⟩
  let e := Infinite.natEmbedding ((E L).Point ⧸ H)
  choose X hX using fun n => QuotientAddGroup.mk_surjective (e n)
  obtain ⟨P,φ,hφ,hlim⟩ := sequential X
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hlim r hr hr')
  have he (i : ℕ) (hi : n ≤ i) : e (φ i) = QuotientAddGroup.mk P := by
    rw [← hX]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (hn i hi)
  exact (hφ (Nat.lt_succ_self n)).ne (e.injective ((he n le_rfl).trans (he (n+1) (by omega)).symm))

theorem finite_mod {I G : Type} [Finite I] [AddCommGroup G]
    (hr : 0 < r) (hr' : r ≤ 1/4) (f : G →+ (I → (E L).Point))
    (H : AddSubgroup G) (h : ∀ g, g ∈ H ↔ ∀ i, Near r (f g i)) : Finite (G ⧸ H) := by
  classical
  have hfin := finite_ball L hr hr'
  choose rep hrep using fun a : G ⧸ H => QuotientAddGroup.mk_surjective a
  let g : (G ⧸ H) → I → ((E L).Point ⧸ ball L hr hr') := fun a i =>
    QuotientAddGroup.mk (f (rep a) i)
  apply Finite.of_injective g
  intro a b he
  rw [← hrep a, ← hrep b]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [h,map_sub]
  intro i
  exact QuotientAddGroup.eq_iff_sub_mem.mp (congrFun he i)

end FctCubeSeven.C5.Formal
end

/-!
Concentration of near two-torsion in a finite product of elliptic
quotients. The limiting point need only belong to the sequential
closure of the given group. A fixed radius is sharpened to the exact
dyadic radius by the first-order calculation for doubling.
-/
namespace FctCubeSeven.C5.Formal
open Filter
variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
  {I G : Type} [AddCommGroup G]

def Limit (F : G →+ (I → (E L).Point)) (p : I → (E L).Point) : Prop :=
  ∃ X : ℕ → G, ∀ r : ℝ, 0 < r → r ≤ 1/4 →
    ∀ᶠ n in atTop, ∀ i, Near r (F (X n) i - p i)

omit [DecidableEq L] in
theorem separated {p : (E L).Point}
    (h : ∀ r : ℝ, 0 < r → r ≤ 1/4 → Near r p) : p=0 := by
  by_contra hn
  have hpos := norm_pos_iff.mpr ((h _ (by norm_num : (0:ℝ)<1/4) le_rfl).t_nonzero le_rfl hn)
  have hh := (h (min (‖t p‖/2) (1/4)) (by positivity) (min_le_right _ _)).2.1
  have := hh.trans (min_le_left _ _)
  linarith

variable [ProperSpace L] [CharZero L] [Finite I]

theorem sequential_pi (X : ℕ → I → (E L).Point) :
    ∃ (p : I → (E L).Point) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ᶠ n in atTop, ∀ i, Near r (X (φ n) i - p i) := by
  classical
  let _ := Fintype.ofFinite I
  have hs (s : Finset I) :
      ∃ (p : I → (E L).Point) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ i ∈ s, ∀ᶠ n in atTop, Near r (X (φ n) i - p i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,id,strictMono_id,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨p,φ,hφ,hp⟩ := ih
      obtain ⟨q,ψ,hψ,hq⟩ := sequential (fun n => X (φ n) a)
      refine ⟨Function.update p a q,φ ∘ ψ,hφ.comp hψ,?_⟩
      intro r hr hr' i hi
      by_cases he : i=a
      · subst i
        rw [Function.update_self]
        exact hq r hr hr'
      · rw [Function.update_of_ne he]
        exact hψ.tendsto_atTop.eventually (hp r hr hr' i
          ((Finset.mem_insert.mp hi).resolve_left he))
  obtain ⟨p,φ,hφ,hp⟩ := hs Finset.univ
  exact ⟨p,φ,hφ,fun r hr hr' =>
    eventually_all.mpr fun i => hp r hr hr' i (Finset.mem_univ i)⟩

private theorem shrink {r : ℕ → ℝ} (h : ∀ n : ℕ, r n ≤ 1/((n:ℝ)+1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n in atTop, r (φ n)/2 ≤ s := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/s)
  refine (eventually_ge_atTop m).mono ?_
  intro n hn
  have hu : (m:ℝ) ≤ (φ n:ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
  have ht : 1/((φ n:ℝ)+1) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hs).mp (hm.trans_le hu)
    linarith
  linarith [h (φ n)]

variable [NormedAlgebra ℚ_[2] L]

set_option maxHeartbeats 850000 in
theorem concentration (F : G →+ (I → (E L).Point)) (T : (I → (E L).Point) → Prop)
    (h : ∀ p, Limit F p → (2:ℕ) • p = 0 → T p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : G,
      (∀ i, Near (r/2) ((2:ℕ) • F x i)) →
      ∃ p, T p ∧ ∀ i, Near r (F x i - p i) := by
  by_contra! hf
  choose r hr hr' X hX hbad using
    fun n : ℕ => hf (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨p,φ,hφ,hp⟩ := sequential_pi (fun n => F (X n))
  have hl : Limit F p := ⟨X ∘ φ,hp⟩
  have hh : (2:ℕ) • p = 0 := by
    funext i
    change (2:ℕ) • p i = 0
    apply separated
    intro s hs hs'
    obtain ⟨n,h₁,h₂⟩ := ((hp s hs hs').and (shrink hr' hφ hs)).exists
    have hz := ((hX (φ n) i).increase h₂).sub hs hs'
      (((h₁ i).doubled hs hs').increase (by linarith : s/2 ≤ s))
    rwa [smul_sub,sub_sub_cancel] at hz
  obtain ⟨n,hn⟩ := (hp _ (by norm_num : (0:ℝ)<1/4) le_rfl).exists
  obtain ⟨i,hi⟩ := hbad (φ n) p (h p hl hh)
  apply hi
  apply ((hn i).tighter le_rfl).increase
  have he := (hn i).twice (by norm_num) le_rfl
  have hq : ‖t ((2:ℕ) • (F (X (φ n)) i - p i))‖ ≤ r (φ n)/2 := by
    have hi' : (2:ℕ) • p i = 0 := congrFun hh i
    rw [smul_sub,hi',sub_zero]
    exact (hX (φ n) i).2.1
  rw [he] at hq
  linarith

end FctCubeSeven.C5.Formal

/-!
A dyadic expansion with a uniform quadratic error, independent of
the extension field. On the Klein curve use a=x/z, b=y/x, c=z/y.
In the chart with dominant c, a²+c=−b/c, so c has absolute value
exactly the square of that of a.
-/
namespace FctCubeSeven.KleinTangent.Axis
open IsUltrametricDist
variable {L : Type} [NormedField L] [IsUltrametricDist L]

private theorem small_sum {x y : L} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r := (norm_add_le_max _ _).trans (max_le hx hy)

private theorem big_add {x y : L} (hx : ‖y‖ < ‖x‖) : ‖x+y‖=‖x‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm hx.ne',max_eq_left hx.le]

theorem majorant {a b c : L} (h : a*b*c=1) (he : a^2+c= -b/c)
    (hm : ‖b‖ ≤ ‖c‖) (hc : 1 < ‖c‖) : ‖c‖=‖a‖^2 ∧ ‖b‖≤1 := by
  have cp := zero_lt_one.trans hc
  have hp : ‖a^2+c‖ ≤ 1 := by rw [he,norm_div,norm_neg]; exact (div_le_one cp).mpr hm
  have hd : ‖a‖^2=‖c‖ := by
    calc
      ‖a‖^2 = ‖-c+(a^2+c)‖ := by rw [show -c+(a^2+c)=a^2 by ring,norm_pow]
      _ = ‖c‖ := by rw [big_add (by rw [norm_neg]; exact hp.trans_lt hc),norm_neg]
  have ha : 1 < ‖a‖ := by nlinarith [norm_nonneg a]
  have hn := congrArg norm h
  rw [norm_mul,norm_mul,norm_one] at hn
  refine ⟨hd.symm,?_⟩
  exact le_trans (le_mul_of_one_le_left (norm_nonneg b) ha.le)
    ((le_mul_of_one_le_right (by positivity) hc.le).trans_eq hn)

omit [IsUltrametricDist L] in
private theorem four (h : ‖(2:L)‖=1/2) : ‖(4:L)‖=1/4 := by
  rw [show (4:L)=2^2 by norm_num,norm_pow,h]
  norm_num

omit [IsUltrametricDist L] in
private theorem eight (h : ‖(2:L)‖=1/2) : ‖(8:L)‖=1/8 := by
  rw [show (8:L)=2^3 by norm_num,norm_pow,h]
  norm_num

noncomputable def xx (a b c : L) := 3-4*(a+b+c)
noncomputable def yy (a b c : L) := 4-12*(a+b+c)+8*(a*b+b*c+c*a)

private theorem dominant {a b c : L} (ha : 4 ≤ ‖a‖) (hb : ‖b‖≤1) (hc : ‖c‖=‖a‖^2) :
    ‖a+b+c‖=‖a‖^2 ∧ ‖a*b+b*c+c*a‖=‖a‖^3 := by
  have hm : ‖a‖ < ‖a‖^2 := by nlinarith
  have hn : ‖a‖^2 < ‖a‖^3 := by
    rw [pow_succ]
    have ht : 1 < ‖a‖ := by linarith
    exact lt_mul_of_one_lt_right (by nlinarith) ht
  have hp : ‖a+b‖ ≤ ‖a‖ := small_sum le_rfl (by linarith)
  have hq : ‖a*b+b*c‖ ≤ ‖a‖^2 := by
    apply small_sum
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hm.le
    · rw [norm_mul,hc]
      exact mul_le_of_le_one_left (sq_nonneg _) hb
  have ht : ‖c*a‖=‖a‖^3 := by rw [norm_mul,hc];ring
  constructor
  · rw [add_comm,big_add (hp.trans_lt (hm.trans_eq hc.symm)),hc]
  · rw [add_comm,big_add (hq.trans_lt (hn.trans_eq ht.symm)),ht]

theorem main {a b c : L} (h : ‖(2:L)‖=1/2)
    (ha : 4 ≤ ‖a‖) (hb : ‖b‖≤1) (hc : ‖c‖=‖a‖^2) :
    ‖xx a b c‖=‖a‖^2/4 ∧ ‖yy a b c‖=‖a‖^3/8 ∧
    ‖-xx a b c/yy a b c - 1/(2*a)‖ ≤ (2/‖a‖)^2 := by
  obtain ⟨hs,hr⟩ := dominant ha hb hc
  have h3 : ‖(3:L)‖ ≤ 1 := norm_natCast_le_one L 3
  have h12 : ‖(12:L)‖ ≤ 1/4 := by
    rw [show (12:L)=3*4 by norm_num,norm_mul,four h]
    linarith
  let M := ‖a‖
  have hm : 4 ≤ M := ha
  have hsq : 1 < M^2/4 := by nlinarith
  have hcube : M^2/4 < M^3/8 := by nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ M-4 by linarith)]
  have hv : ‖4-12*(a+b+c)‖ ≤ M^2/4 := by
    rw [sub_eq_add_neg]
    apply small_sum
    · rw [four h]; linarith
    rw [norm_neg,norm_mul,hs]
    change ‖(12:L)‖ * M^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg M)]
  have hx : ‖xx a b c‖=M^2/4 := by
    unfold xx
    rw [sub_eq_add_neg,add_comm,big_add,norm_neg,norm_mul,four h,hs]
    · unfold M; ring
    rw [norm_neg,norm_mul,four h,hs]
    exact h3.trans_lt (by change (1:ℝ) < 1/4*M^2; linarith)
  have hy : ‖yy a b c‖=M^3/8 := by
    unfold yy
    rw [add_comm,big_add,norm_mul,eight h,hr]
    · unfold M; ring
    rw [norm_mul,eight h,hr]
    exact hv.trans_lt (by change M^2/4 < 1/8*M^3; linarith)
  refine ⟨hx,hy,?_⟩
  have ha0 : a≠0 := norm_pos_iff.mp (by linarith)
  have hy0 : yy a b c ≠ 0 := norm_pos_iff.mp (by rw [hy];linarith)
  have h20 : (2:L)≠0 := norm_pos_iff.mp (by rw [h];norm_num)
  have hEq : -xx a b c/yy a b c - 1/(2*a) =
      ((8*a^2-6*a)-(4-12*(a+b+c))-8*b*c) / (yy a b c*(2*a)) := by
    field_simp
    unfold xx yy
    ring
  have ht : ‖(8*a^2-6*a)-(4-12*(a+b+c))-8*b*c‖ ≤ M^2/4 := by
    rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
    apply small_sum
    · apply small_sum _ (by simpa only [norm_neg] using hv)
      apply small_sum
      · rw [norm_mul,eight h,norm_pow]
        change 1/8*M^2 ≤ _
        linarith
      · rw [norm_neg,norm_mul,show (6:L)=3*2 by norm_num,norm_mul,h]
        change ‖(3:L)‖ * (1/2) * M ≤ _
        nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ M by linarith)]
    · rw [norm_neg,norm_mul,norm_mul,eight h,hc]
      change 1/8*‖b‖*M^2 ≤ _
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg M)]
  rw [hEq,norm_div,norm_mul,hy,norm_mul,h]
  change _/(M^3/8*(1/2*M)) ≤ (2/M)^2
  have hm0 : 0<M := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  exact ht.trans_eq (by field_simp; ring)

end FctCubeSeven.KleinTangent.Axis

/-!
The expansion at a flex is in the coordinate z/x. The chart with
largest ratio z/y is found by a cyclic permutation, which does not
change the quotient point.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Axis
open Cyclic Cyclic.Family Matrix Octic Octic.Flex
open C5.Formal (t w Near)
open IsUltrametricDist
variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]

omit [CharZero L] [IsUltrametricDist L] in
private theorem coordinates_eq {x y z : L} (h : x*y*z ≠ 0) (hf : klein x y z = 0) :
    let a := x/z
    let b := y/x
    let c := z/y
    a*b*c=1 ∧ a^2+c= -b/c ∧ X x y z=xx a b c ∧ Y x y z=yy a b c := by
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨hx,hy⟩,hz⟩ := h
  dsimp only [X,Y,U,V,W,xx,yy]
  unfold klein at hf
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> first | ring1 | linear_combination hf

def Gauge (r : ℝ) (x y z : L) : Prop :=
  x*y*z≠0 ∧ 4 ≤ ‖x/z‖ ∧ ‖y/x‖ ≤ 1 ∧ ‖z/y‖=‖x/z‖^2 ∧ 2/‖x/z‖ ≤ r

theorem choose_chart {x y z : L} {r : ℝ} (h : ‖(2:L)‖=1/2)
    (hr : r ≤ 1/4) (hn : x*y*z≠0) (hf : klein x y z=0)
    (hp : Near r (image x y z hf)) (hac : ‖x/z‖ ≤ ‖z/y‖) (hbc : ‖y/x‖ ≤ ‖z/y‖) :
    Gauge r x y z := by
  rw [image_finite hf hn] at hp
  let P := WeierstrassCurve.Affine.Point.some _ _ (finite_lift hf hn)
  have ht := hp.t_nonzero hr (by intro hh; cases hh)
  change t P ≠ 0 at ht
  have hx : t P = X x y z * w P := by
    change -X x y z/Y x y z = X x y z * (-1/Y x y z)
    ring
  have ht0 := norm_pos_iff.mpr ht
  have hEq : ‖X x y z‖ * ‖t P‖^2 = 1 := by
    apply mul_right_cancel₀ ht0.ne'
    have he := congrArg norm hx
    rw [norm_mul,hp.norm_w hr] at he
    rw [mul_assoc,←pow_succ,←he,one_mul]
  have ht1 : ‖t P‖ ≤ 1/4 := hp.2.1.trans hr
  have hX : 16 ≤ ‖X x y z‖ := by
    by_contra! h'
    have hu := mul_lt_mul_of_pos_right h' (pow_pos ht0 2)
    nlinarith [sq_le_sq₀ ht0.le (by norm_num) |>.mpr ht1]
  obtain ⟨hprod,hrel,hx',hy'⟩ := coordinates_eq hn hf
  have hc : 1 < ‖z/y‖ := by
    by_contra! he
    have hs := (norm_add_le_max (x/z) (y/x)).trans (max_le (hac.trans he) (hbc.trans he))
    have hh := (norm_add_le_max (x/z+y/x) (z/y)).trans (max_le hs he)
    have ht' : ‖X x y z‖≤1 := by
      rw [hx',xx,sub_eq_add_neg]
      apply (norm_add_le_max _ _).trans
      refine max_le (norm_natCast_le_one L 3) ?_
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans (norm_natCast_le_one L 4)
    linarith
  obtain ⟨hd,hb⟩ := majorant hprod hrel hbc hc

  have hh : ‖x/z‖ > 1 := by nlinarith [norm_nonneg (x/z)]
  have hsa : ‖x/z+y/x+(z/y)‖=‖x/z‖^2 := by
    rw [add_comm, norm_add_eq_max_of_norm_ne_norm,max_eq_left,hd]
    · rw [hd]
      exact (norm_add_le_max _ _).trans (max_le (by nlinarith) (by nlinarith))
    · exact (lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (by rw [hd];nlinarith)
        (by linarith))).ne'
  have h4 : ‖(4:L)‖=1/4 := by rw [show (4:L)=2^2 by norm_num,norm_pow,h];norm_num
  have hm : 4 ≤ ‖x/z‖ := by
    rw [hx',xx,sub_eq_add_neg] at hX
    have hh' := hX.trans (norm_add_le_max _ _)
    rw [norm_neg,norm_mul,h4,hsa] at hh'
    rcases le_max_iff.mp hh' with hh'|hh'
    · have ht' : ‖(3:L)‖≤1 := norm_natCast_le_one L 3
      linarith
    nlinarith
  refine ⟨hn,hm,hb,hd,?_⟩
  have hq : ‖t P‖ = 2/‖x/z‖ := by
    change ‖-X x y z/Y x y z‖=_
    obtain ⟨h1,h2,_⟩ := main h hm hb hd
    rw [norm_div,norm_neg,hx',hy',h1,h2]
    have hh0 : ‖x/z‖≠0 := by linarith
    field_simp;norm_num
  rw [←hq]
  exact hp.2.1

theorem near_gauge {x y z : L} {r : ℝ}
    (h : ‖(2:L)‖=1/2) (hf : klein x y z = 0) (hg : Gauge r x y z) :
    Near r (image x y z hf) ∧ ‖t (image x y z hf) - 1/(2*(x/z))‖ ≤ r^2 := by
  obtain ⟨hn,ha,hb,hc,hd⟩ := hg
  obtain ⟨_,_,hx,hy⟩ := coordinates_eq hn hf
  obtain ⟨hf1,hf2,hf3⟩ := main h ha hb hc
  rw [image_finite hf hn]
  let M := ‖x/z‖
  change 4 ≤ M at ha
  have hm : 0 < M := by linarith
  have hy0 : Y x y z ≠ 0 := norm_pos_iff.mp (by rw [hy,hf2]; change 0<M^3/8;positivity)
  have hu : 2/M ≤ r := hd
  constructor
  · refine ⟨Or.inr (show -1/Y x y z ≠ 0 by exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy0),?_,?_⟩
    · change ‖-X x y z/Y x y z‖ ≤ _
      rw [norm_div,norm_neg,hx,hy,hf1,hf2]
      change M^2/4 / (M^3/8) ≤ _
      apply le_trans _ hu
      apply le_of_eq
      field_simp;norm_num
    · change ‖-1/Y x y z‖ ≤ _
      rw [norm_div,norm_neg,norm_one,hy,hf2]
      change 1/(M^3/8) ≤ _
      apply le_trans _ hu
      field_simp
      nlinarith
  · change ‖-X x y z/Y x y z-1/(2*(x/z))‖ ≤ _
    rw [hx,hy]
    exact hf3.trans (pow_le_pow_left₀ (by change 0 ≤ 2/M; positivity) hd 2)

omit [IsUltrametricDist L] [CharZero L] in
theorem rotated {v : Fin 3 → L} (hv : Clean v) :
    Clean (cycleM L *ᵥ v) := by
  rw [cycle_vec]
  change klein (v 1) (v 2) (v 0)=0
  unfold Clean klein at *
  linear_combination hv

omit [CharZero L] [IsUltrametricDist L] in
theorem diagonal_clean {v : Fin 3 → L} (hv : Clean v) {u : L} (hu : u^7=1) :
    Clean (diagonalM u *ᵥ v) := by
  rw [diagonal_vec]
  change klein (u*v 0) (u^4*v 1) (u^2*v 2)=0
  rw [(diagonal u hu _ _ _).1]
  exact hv

omit [IsUltrametricDist L] [CharZero L] in
theorem turn_thrice (v : Fin 3 → L) : cycleM L *ᵥ (cycleM L *ᵥ (cycleM L *ᵥ v))=v := by
  rw [cycle_vec,cycle_vec,cycle_vec]
  funext i
  fin_cases i <;> rfl

omit [IsUltrametricDist L] [CharZero L] in
theorem scale_chart {r : ℝ} {u x y z : L} (hu : ‖u‖=1) (hg : Gauge r x y z) :
    Gauge r (u*x) (u^4*y) (u^2*z) := by
  obtain ⟨hh,h1,h2,h3,h4⟩ := hg
  have hu0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [mul_ne_zero_iff] at hh
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hh.1.1) (mul_ne_zero
      (pow_ne_zero 4 hu0) hh.1.2)) (mul_ne_zero (pow_ne_zero 2 hu0) hh.2)
  all_goals simp only [norm_div,norm_mul,norm_pow,hu,one_pow,one_mul] at * ; assumption

end FctCubeSeven.KleinTangent.Axis

/-!
For the genuine orbit of a lift of a deep point, the trace in the
cyclic quotient has first derivative ζ+ζ²+ζ⁴. In the proof each
of the three translated points already belongs to the same ball.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Axis
open Cyclic Cyclic.Family Matrix Octic Octic.Flex
open C5.Formal (t w Near)
open IsUltrametricDist
variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
  {r : ℝ} {u : L} {v : Fin 3 → L}

def dilate (u : L) (v : Fin 3 → L) := value (diagonalM u *ᵥ v)

private theorem translated (h : ‖(2:L)‖=1/2) (hf : Clean v)
    (hg : Gauge r (v 0) (v 1) (v 2)) (hu : u^7=1) :
    Near r (dilate u v) ∧ ‖t (dilate u v) - u*t (value v)‖ ≤ r^2 := by
  have hu₁ : ‖u‖=1 := by
    apply (show Odd 7 from ⟨3,rfl⟩).strictMono_pow.injective
    dsimp only
    rw [←norm_pow,hu,norm_one,one_pow]
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (hu₁.trans_ne one_ne_zero)
  have hp := near_gauge h (show klein (v 0) (v 1) (v 2) = 0 from hf) hg
  have hd := diagonal_clean hf hu
  have hd' := hd
  rw [diagonal_vec] at hd'
  have ht := near_gauge h (show klein (u*v 0) (u^4*v 1) (u^2*v 2)=0 from hd')
    (scale_chart hu₁ hg)
  have he : dilate u v = image (u*v 0) (u^4*v 1) (u^2*v 2) hd' := by
    rw [dilate,diagonal_vec,value_eq hd']
    rfl
  rw [he,value_eq hf]
  refine ⟨ht.1,?_⟩
  have hX : v 0 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg.1).1).1
  have hZ : v 2 ≠ 0 := (mul_ne_zero_iff.mp hg.1).2
  let a := 1/(2*(v 0 / v 2))
  have heq : 1/(2*(u*v 0/(u^2*v 2))) = u*a := by
    unfold a
    field_simp
  have ht' := ht.2
  rw [heq] at ht'
  rw [show ∀ b c : L, b-u*c=(b-u*a)+-(u*(c-a)) from fun b c => by ring]
  apply (norm_add_le_max _ _).trans
  refine max_le ht' ?_
  rw [norm_neg,norm_mul,hu₁,one_mul]
  exact hp.2

omit [IsUltrametricDist L] in
theorem translate_turn (u : L) (hu : u^7=1) (hf : Clean v) :
    dilate u (cycleM L *ᵥ v) = dilate (u^2) v := by
  have he : diagonalM u *ᵥ (cycleM L *ᵥ v) =
      cycleM L *ᵥ (diagonalM (u^2) *ᵥ v) := by
    rw [diagonal_vec,cycle_vec,cycle_vec,diagonal_vec]
    change ![u*v 1,u^4*v 2,u^2*v 0] = ![(u^2)^4*v 1,(u^2)^2*v 2,u^2*v 0]
    rw [←pow_mul,show 2*4=7+1 by decide,pow_succ u 7,hu,one_mul,←pow_mul]
  have h2 : (u^2)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
  rw [dilate,he,rotate (diagonal_clean hf h2)]
  rfl

variable [DecidableEq L]

def traceSum (u : L) (v : Fin 3 → L) :=
  dilate u v+dilate u (cycleM L *ᵥ v)+dilate u (cycleM L *ᵥ (cycleM L *ᵥ v))

omit [IsUltrametricDist L] in
theorem trace_turn (u : L) (v : Fin 3 → L) :
    traceSum u (cycleM L *ᵥ v)=traceSum u v := by
  unfold traceSum
  rw [turn_thrice]
  abel

omit [CharZero L] in
private theorem joined {P Q : (Cyclic.E L).Point} {a b : L}
    (hr : 0<r) (hr' : r≤1/4)
    (hp : Near r P ∧ ‖t P-a‖ ≤ r^2) (hq : Near r Q ∧ ‖t Q-b‖ ≤ r^2) :
    Near r (P+Q) ∧ ‖t (P+Q)-(a+b)‖ ≤ r^2 := by
  obtain ⟨hpq,hh⟩ := C5.Formal.Near.plus hr hr' hp.1 hq.1
  refine ⟨hpq,?_⟩
  have he : t (P+Q)-(a+b) = (t (P+Q)-(t P+t Q)) + ((t P-a)+(t Q-b)) := by ring
  rw [he]
  exact (norm_add_le_max _ _).trans (max_le hh
    ((norm_add_le_max _ _).trans (max_le hp.2 hq.2)))

theorem gauge_trace (h : ‖(2:L)‖=1/2) (hr : 0<r) (hr' : r≤1/4)
    (hf : Clean v) (hg : Gauge r (v 0) (v 1) (v 2)) (hu : u^7=1) :
    Near r (traceSum u v) ∧ ‖t (traceSum u v) - (u+u^2+u^4)*t (value v)‖ ≤ r^2 := by
  have h2 : (u^2)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
  have h4 : (u^4)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
  rw [traceSum,translate_turn u hu hf,translate_turn u hu (rotated hf),translate_turn _ h2 hf,
    ←pow_mul u 2 2,show 2*2=4 by decide,add_mul,add_mul]
  exact joined hr hr' (joined hr hr' (translated h hf hg hu) (translated h hf hg h2))
    (translated h hf hg h4)

private theorem full_chart (h : ‖(2:L)‖=1/2) (hr : 0<r) (hr' : r≤1/4)
    (hf : Clean v) (hp : Near r (value v)) (hu : u^7=1)
    (hn : v 0*v 1*v 2≠0) (hac : ‖v 0/v 2‖ ≤ ‖v 2/v 1‖)
    (hbc : ‖v 1/v 0‖ ≤ ‖v 2/v 1‖) :
    Near r (traceSum u v) ∧ ‖t (traceSum u v) - (u+u^2+u^4)*t (value v)‖ ≤ r^2 := by
  rw [value_eq hf] at hp
  exact gauge_trace h hr hr' hf (choose_chart h hr' hn hf hp hac hbc) hu

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem trivial_dilate (hu : u^7=1) (hf : Clean v) (hn : v 0*v 1*v 2=0) :
    dilate u v=0 := by
  rw [dilate,value_eq (diagonal_clean hf hu)]
  apply image_infty
  rw [diagonal_vec]
  change u*v 0*(u^4*v 1)*(u^2*v 2)=0
  linear_combination u^7 * hn

theorem trace_derivative (h : ‖(2:L)‖=1/2) (hr : 0<r) (hr' : r≤1/4)
    (hf : Clean v) (hp : Near r (value v)) (hu : u^7=1) :
    Near r (traceSum u v) ∧ ‖t (traceSum u v) - (u+u^2+u^4)*t (value v)‖ ≤ r^2 := by
  by_cases hn : v 0 * v 1 * v 2 = 0
  · have h2 : (u^2)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
    have h4 : ((u^2)^2)^7=1 := by rw [←pow_mul,mul_comm,pow_mul,h2,one_pow]
    rw [traceSum,translate_turn u hu hf,translate_turn u hu (rotated hf),translate_turn _ h2 hf,
      trivial_dilate hu hf hn,trivial_dilate h2 hf hn,trivial_dilate h4 hf hn,zero_add,zero_add,
      value_eq hf,image_infty hf hn]
    refine ⟨C5.Formal.origin hr.le,?_⟩
    change ‖(0:L)-_*(0:L)‖ ≤ _
    simpa only [mul_zero,sub_self,norm_zero] using sq_nonneg r
  by_cases hac : ‖v 0/v 2‖ ≤ ‖v 2/v 1‖
  · by_cases hbc : ‖v 1/v 0‖ ≤ ‖v 2/v 1‖
    · exact full_chart h hr hr' hf hp hu hn hac hbc
    have hb := le_of_not_ge hbc
    have hw := rotated (rotated hf)
    have hp' : Near r (value (cycleM L *ᵥ (cycleM L *ᵥ v))) := by
      rw [rotate (rotated hf),rotate hf];exact hp
    rw [←trace_turn u v,←trace_turn u (cycleM L *ᵥ v),←rotate hf,←rotate (rotated hf)]
    refine full_chart h hr hr' hw hp' hu ?_ ?_ ?_
    · rw [cycle_vec,cycle_vec]
      change v 2 *v 0*v 1≠0
      rwa [mul_assoc,mul_comm]
    · rw [cycle_vec,cycle_vec];exact hb
    · rw [cycle_vec,cycle_vec];exact hac.trans hb
  have hca := le_of_not_ge hac
  by_cases hba : ‖v 1/v 0‖ ≤ ‖v 0/v 2‖
  · have hp' : Near r (value (cycleM L *ᵥ v)) := by rw [rotate hf];exact hp
    rw [←trace_turn u v,←rotate hf]
    refine full_chart h hr hr' (rotated hf) hp' hu ?_ ?_ ?_
    · rw [cycle_vec]
      change v 1 *v 2*v 0≠0
      rwa [mul_comm,←mul_assoc]
    · rw [cycle_vec];exact hba
    · rw [cycle_vec];exact hca
  have hab := le_of_not_ge hba
  have hp' : Near r (value (cycleM L *ᵥ (cycleM L *ᵥ v))) := by
    rw [rotate (rotated hf),rotate hf];exact hp
  rw [←trace_turn u v,←trace_turn u (cycleM L *ᵥ v),←rotate hf,←rotate (rotated hf)]
  refine full_chart h hr hr' (rotated (rotated hf)) hp' hu ?_ ?_ ?_
  · rw [cycle_vec,cycle_vec]
    change v 2 *v 0*v 1≠0
    rwa [mul_assoc,mul_comm]
  · rw [cycle_vec,cycle_vec];exact hca.trans hab
  · rw [cycle_vec,cycle_vec];exact hab

end FctCubeSeven.KleinTangent.Axis

/-!
Passing from a dyadic chart to a finite layer. Representatives of
distinct cosets have separated first digits. Carries cost at least
one binary digit, by the quadratic estimate on the chart.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Octic.Flex C5.Formal IsUltrametricDist

variable {L : Type} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
  [IsUltrametricDist L] [DecidableEq L]
  {r : ℝ} {P Q : (E L).Point}

omit [CharZero L] [NormedAlgebra ℚ_[2] L] [DecidableEq L] in
private theorem smaller (hr : 0<r) (hr' : r≤1/4) (hp : Near r P)
    (ht : ‖t P‖ ≤ r/2) : Near (r/2) P := by
  refine ⟨hp.1,ht,?_⟩
  rw [hp.norm_w hr',pow_succ]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg (t P)) (by linarith))).trans ht

omit [CharZero L] [NormedAlgebra ℚ_[2] L] in
theorem close_digits (hr : 0<r) (hr' : r≤1/4)
    (hp : Near r P) (hq : Near r Q) (hs : Near (r/2) (P-Q)) :
    ‖t P - t Q‖ ≤ r/2 := by
  have he := (Near.plus hr hr' hp hq.neg).2
  rw [neg_t,←sub_eq_add_neg,←sub_eq_add_neg] at he
  rw [←sub_sub_cancel (t (P-Q)) (t P-t Q),sub_eq_add_neg]
  apply (norm_add_le_max _ _).trans
  rw [norm_neg]
  exact max_le hs.2.1 (he.trans (by nlinarith))

omit [CharZero L] [NormedAlgebra ℚ_[2] L] in
private theorem add_digits (hr : 0<r) (hr' : r≤1/4)
    {R : (E L).Point} (hp : Near r P) (hq : Near r Q) (ht : Near r R)
    (hs : Near (r/2) (R-(P+Q))) :
    ‖t R - (t P + t Q)‖ ≤ r/2 := by
  obtain ⟨hsum,he⟩ := Near.plus hr hr' hp hq
  have hh := close_digits hr hr' ht hsum hs
  rw [←sub_add_sub_cancel (t R) (t (P+Q)) (t P+t Q)]
  exact (norm_add_le_max _ _).trans (max_le hh (he.trans (by nlinarith)))

variable {G : Type} [AddCommGroup G]

def array (F : G →+ (Idx → Idx → (E L).Point)) (x : G) (a : L) : ArraySpace L :=
  fun i j => t (F x i j) / a

structure Radius (F : G →+ (Idx → Idx → (E L).Point)) (r : ℝ)
    (U V : AddSubgroup G) : Prop where
  positive : 0 < r
  small : r ≤ 1/4
  big : ∀ x : G, x∈U ↔ ∀ i j, Near r (F x i j)
  little : ∀ x : G, x∈V ↔ ∀ i j, Near (r/2) (F x i j)

variable {F : G →+ (Idx → Idx → (E L).Point)} {U V : AddSubgroup G}

omit [CharZero L] in
theorem Radius.doubles (hr : Radius F r U V) {x : G} (hx : x ∈ U) : x+x ∈ V := by
  rw [hr.little]
  intro i j
  rw [map_add,Pi.add_apply,Pi.add_apply,←two_nsmul]
  exact Near.doubled hr.positive hr.small ((hr.big x).mp hx i j)

omit [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] in
theorem Radius.bound (hr : Radius F r U V) {a : L} (ha : ‖a‖=r) {x : G} (hx : x ∈ U) :
    ‖array F x a‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i j
  rw [array,norm_div,ha,div_le_one hr.positive]
  exact ((hr.big x).mp hx i j).2.1

omit [CharZero L] [NormedAlgebra ℚ_[2] L] in
theorem Radius.test (hr : Radius F r U V) {a : L} (ha : ‖a‖=r) {x : G} (hx : x ∈ U)
    (hs : ‖array F x a‖ ≤ 1/2) : x∈V := by
  rw [hr.little]
  simp only [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hs
  intro i j
  apply smaller hr.positive hr.small ((hr.big x).mp hx i j)
  have h := hs i j
  rw [array,norm_div,ha,div_le_iff₀ hr.positive] at h
  linarith

omit [CharZero L] [NormedAlgebra ℚ_[2] L] in
theorem Radius.difference (hr : Radius F r U V) {a : L} (ha : ‖a‖=r)
    {x y z : G} (hx : x∈U) (hy : y∈U) (hz : z∈U) (hd : z-(x+y)∈V) :
    ‖array F z a-(array F x a + array F y a)‖ ≤ 1/2 := by
  simp only [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  intro i j
  have h := (hr.little _).mp hd i j
  rw [map_sub,map_add,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply] at h
  have hu := add_digits hr.positive hr.small ((hr.big _).mp hx i j) ((hr.big _).mp hy i j)
    ((hr.big _).mp hz i j) h
  simp only [Pi.sub_apply,Pi.add_apply,array,←add_div,←sub_div,norm_div,ha]
  rw [div_le_iff₀ hr.positive]
  exact hu.trans_eq (by ring)

variable [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]

theorem residue_bound {e : L} (he : e^2+e+2=0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ {G : Type} [AddCommGroup G] (F : G →+ (Idx → Idx → (E L).Point))
      (U V : AddSubgroup G) [Finite (G ⧸ V)] {r : ℝ}, Radius F r U V →
      ∀ a : L, ‖a‖=r →
      (∀ (σ : L ≃ₐ[ℚ_[2]] L) (i j : Idx), ∃ k l, ∀ x ∈ U,
          σ (array F x a k l) = array F x a i j) →
      (∀ x ∈ U, ∀ i, F x i i=0) → (∀ x ∈ U, ∀ i j, F x i j = -F x j i) →
      (∀ x ∈ U, ∀ i u, let g := array F x a
        ‖g i (index i (u+1)) + g i (index i (u+2)) + g i (index i (u+4))
            - e*g i (index i u)‖ < ε) →
      Nat.card (U.map (QuotientAddGroup.mk' V)) ≤ 8 := by
  classical
  obtain ⟨ε,hε,ht⟩ := eight_or_less he
  refine ⟨ε,hε,?_⟩
  intro G _ F U V _ r hr a ha hσ hd hs happ
  let π := QuotientAddGroup.mk' V
  let J := U.map π
  have pick (j : J) : ∃ g ∈ U, π g=j.val ∧ (j=0 → g=0) := by
    by_cases hj : j=0
    · subst j; exact ⟨0,U.zero_mem,π.map_zero,fun _ => rfl⟩
    obtain ⟨g,hg,heq⟩ := j.property
    exact ⟨g,hg,heq,fun h => (hj h).elim⟩
  choose b hb hπ hzero using pick

  have htest (x : G) : π x=0 ↔ x ∈ V := QuotientAddGroup.eq_zero_iff x
  refine ht (J:=J) ?_ (fun y => array F (b y) a) ?_ ?_
    (fun y => hr.bound ha (hb y)) ?_ ?_ ?_ ?_ ?_
  · intro j
    apply Subtype.ext
    change j.val+j.val=0
    rw [←hπ j,←map_add]
    exact (htest _).mpr (hr.doubles (hb j))
  · funext i j
    rw [hzero 0 rfl,array,map_zero]
    exact zero_div _
  · intro j hj
    by_contra! h
    apply hj
    apply Subtype.ext
    change j.val=0
    rw [←hπ]
    exact (htest _).mpr (hr.test ha (hb j) h)
  · intro j k
    apply hr.difference ha (hb j) (hb k) (hb _)
    rw [←htest,map_sub,map_add,hπ,hπ,hπ]
    exact sub_self _
  · intro σ i j
    obtain ⟨k,l,hkl⟩ := hσ σ i j
    exact ⟨k,l,fun r => hkl _ (hb r)⟩
  · intro j i
    dsimp only [array]
    rw [hd _ (hb j)]
    exact zero_div _
  · intro j i l
    dsimp only [array]
    rw [hs _ (hb j),neg_t,neg_div]
  · exact fun j => happ (b j) (hb j)

end FctCubeSeven.KleinTangent

/-!
The row law on an actual cyclic quotient is nonlinear. The following
bounds use the geometric law on a lift over an extension, but all
the digits counted live in the ground field.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Octic.Flex Cyclic.Family C5.Formal
open IsUltrametricDist

variable {L M : Type} [NormedField L] [NormedField M]
  [CharZero L] [CharZero M] [IsUltrametricDist L] [IsUltrametricDist M]
  [DecidableEq L] [DecidableEq M]

omit [CharZero L] [IsUltrametricDist L] [DecidableEq L] in
theorem gauss_period {z : L} (hz : z^7=1) (hne : z≠1) :
    (z+z^2+z^4)^2+(z+z^2+z^4)+2=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination (z^2-z+2)*hz

variable {e : L} {z : M} {φ : L →+* M}
  {r : ℝ} {P Q R S : (E L).Point}

def Lift (φ : L →+* M) (z : M) (P Q : (E L).Point) : Prop :=
  ∃ v : Fin 3 → M, Clean v ∧
    (∀ s : ℝ, Near s P → Near s (value v)) ∧
    t (value v)=φ (t P) ∧ t (Axis.traceSum z v)=φ (t Q)

omit [CharZero L] in
theorem lifted_error (h₂ : ‖(2:M)‖=1/2)
    (hn : ∀ x, ‖φ x‖=‖x‖) (hz : z^7=1) (he : φ e=z+z^2+z^4)
    (hr : 0<r) (hr' : r≤1/4) (hp : Near r P)
    (hq : Near r Q) (hj : Near r R) (hk : Near r S)
    (hl : Lift φ z P (Q+R+S)) :
    ‖t Q + t R + t S - e*t P‖ ≤ r^2 := by
  obtain ⟨v,hv,hclose,hv1,hv2⟩ := hl
  have hb := (Axis.trace_derivative h₂ hr hr' hv (hclose r hp) hz).2
  rw [hv1,hv2,←he,←map_mul,←map_sub,hn] at hb
  obtain ⟨hq',he1⟩ := Near.plus hr hr' hq hj
  have he2 := (Near.plus hr hr' hq' hk).2
  have hsum := C5.Formal.sum he1 he2
  have hfin := C5.Formal.diff hb hsum
  convert hfin using 2
  ring

variable [NormedAlgebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
    [IsGalois ℚ_[2] L] {G : Type} [AddCommGroup G]

structure GeometricLaw (F : G →+ (Idx → Idx → (E L).Point))
    (φ : L →+* M) (z : M) : Prop where
  diagonal : ∀ x i, F x i i=0
  skew : ∀ x i j, F x i j= - F x j i
  action : ∀ (σ : L ≃ₐ[ℚ_[2]] L) i j, ∃ k l, ∀ x,
    σ (t (F x k l)) = t (F x i j)
  row : ∀ x i u, Lift φ z (F x i (index i u))
    (F x i (index i (u+1))+F x i (index i (u+2))+F x i (index i (u+4)))

theorem count_digits (F : G →+ (Idx → Idx → (E L).Point))
    (law : GeometricLaw F φ z) (hn : ∀ x, ‖φ x‖=‖x‖)
    (hz : z^7=1) (hne : z≠1) (he : φ e=z+z^2+z^4) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (U V : AddSubgroup G) [Finite (G ⧸ V)] {r : ℝ},
      Radius F r U V → r < ε → ∀ a : ℚ_[2], ‖algebraMap ℚ_[2] L a‖=r →
      Nat.card (U.map (QuotientAddGroup.mk' V)) ≤ 8 := by
  have he' : e^2+e+2=0 := by
    apply φ.injective
    rw [map_add,map_add,map_pow,map_ofNat,map_zero,he]
    exact gauss_period hz hne
  have h₂ : ‖(2:M)‖=1/2 := by
    rw [←map_ofNat φ 2,hn,C5.Formal.norm_two]
  obtain ⟨ε,hε,ht⟩ := residue_bound he'
  refine ⟨ε,hε,?_⟩
  intro U V _ r hr hsmall a ha
  refine ht F U V hr _ ha ?_ (fun x _ => law.diagonal x)
    (fun x _ => law.skew x) ?_
  · intro σ i j
    obtain ⟨k,l,haction⟩ := law.action σ i j
    refine ⟨k,l,?_⟩
    intro x _
    rw [array,array,map_div₀,σ.commutes,haction]
  · intro x hx i u
    have hb := (hr.big x).mp hx i
    have hm := lifted_error h₂ hn hz he hr.positive hr.small
      (hb _) (hb _) (hb _) (hb _) (law.row x i u)
    simp only [array,←add_div,←mul_div_assoc,←sub_div,norm_div,ha]
    rw [div_lt_iff₀ hr.positive]
    exact hm.trans_lt (by rw [pow_two]; exact mul_lt_mul_of_pos_right hsmall hr.positive)

end FctCubeSeven.KleinTangent

/-!
A version of the counting argument where the comparison torsion
points need not belong to the input subgroup.
-/
namespace FctCubeSeven.KleinTangent

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

private theorem finite_cover_bound {J : Type*} [AddCommGroup J] [Finite J] (f : J →+ A)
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

theorem cover_bound {I : Type*} [Finite I] (U V : AddSubgroup G) [Finite (G ⧸ V)]
    (hstep : Nat.card (U.map (QuotientAddGroup.mk' V)) ≤ 8)
    (D : G → I → Prop)
    (hchoose : ∀ x : G, x+x ∈ V → ∃ i, D x i)
    (hsep : ∀ x y i, D x i → D y i → x-y ∈ U)
    (f : G →+ A) (hs : Function.Surjective f) (h₂ : ∀ x : A, x+x=0)
    (hV : V ≤ f.ker) : Nat.card A ≤ 8 * Nat.card I := by
  classical
  let π := QuotientAddGroup.mk' V
  let g := QuotientAddGroup.lift V f hV
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨π a,rfl⟩
  refine (finite_cover_bound g hg h₂).trans ?_
  let H := U.map π
  have hc (z : torsion (G ⧸ V)) : ∃ x : G, ∃ i, π x=z.val ∧ D x i := by
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective V z.val
    have he : x+x ∈ V := by
      rw [←QuotientAddGroup.eq_zero_iff]
      change π (x+x)=0
      rw [map_add,hx]
      exact z.property
    obtain ⟨i,hi⟩ := hchoose x he
    exact ⟨x,i,hx,hi⟩
  choose x i hx hi using hc
  have sel (j : I) : ∃ t : G, ∀ y : G, D y j → y-t ∈ U := by
    by_cases he : ∃ y, D y j
    · obtain ⟨y,hy⟩ := he
      exact ⟨y,fun w hw => hsep w y j hw hy⟩
    · exact ⟨0,fun w hw => (he ⟨w,hw⟩).elim⟩
  choose t ht using sel
  let a (z : torsion (G ⧸ V)) : H :=
    ⟨π (x z-t (i z)),x z-t (i z),ht _ _ (hi z),rfl⟩
  have inj : Function.Injective (fun z => (a z,i z)) := by
    intro u v he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have he' : π (x u-t (i u))=π (x v-t (i v)) := congrArg Subtype.val he₁
    rw [map_sub,map_sub,hx,hx,he₂] at he'
    exact Subtype.ext (sub_left_inj.mp he')
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ hstep

end FctCubeSeven.KleinTangent

/-!
Bound the dimension of the dyadic image in terms of the number of
two-torsion limits, rather than an a priori rank on a Jacobian.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Octic.Flex C5.Formal Filter

variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
    [DecidableEq L] {G : Type} [AddCommGroup G]

def flatten (F : G →+ (Idx → Idx → (E L).Point)) :
    G →+ ((Idx × Idx) → (E L).Point) where
  toFun x i := F x i.1 i.2
  map_add' x y := by funext p;rw [map_add];rfl
  map_zero' := by funext p;rw [map_zero];rfl

def Chart (F : G →+ (Idx → Idx → (E L).Point)) {r : ℝ}
    (hr : 0<r) (hr' : r ≤ 1/4) : AddSubgroup G :=
  ⟨⟨⟨{x | ∀ i j, Near r (F x i j)},by
    intro x y hx hy i j
    rw [map_add];exact (Near.plus hr hr' (hx i j) (hy i j)).1⟩,by
    intro i j
    rw [map_zero];exact origin hr.le⟩,by
    intro x hx i j
    rw [map_neg]; exact (hx i j).neg⟩

def SmallKernel {A : Type} [AddCommGroup A]
    (F : G →+ (Idx → Idx → (E L).Point)) (f : G →+ A) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, (∀ i j, Near δ (F x i j)) → f x = 0

variable [NormedAlgebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    [ProperSpace L] {M : Type} [NormedField M] [CharZero M] [IsUltrametricDist M]
    [DecidableEq M] {e : L} {z : M} {φ : L →+* M}

omit [CharZero L] [IsUltrametricDist L] [DecidableEq L] [FiniteDimensional ℚ_[2] L]
  [IsGalois ℚ_[2] L] [ProperSpace L] in
private theorem small_power (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ (r : ℝ) (s : ℚ_[2]), 0<r ∧ r≤1/4 ∧ r<a ∧ r≤b ∧ r≤c ∧ ‖algebraMap ℚ_[2] L s‖=r := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds
    (show (0:ℝ) < min (1/4) (min a (min b c)) by positivity))).exists
  change ((1:ℝ)/2)^n < min (1/4) (min a (min b c)) at hn
  simp only [lt_min_iff] at hn
  refine ⟨(1/2)^n,2^n,by positivity,hn.1.le,hn.2.1,hn.2.2.1.le,hn.2.2.2.le,?_⟩
  rw [map_pow,map_ofNat,norm_pow,norm_two]

theorem geometric_bound {A : Type} [AddCommGroup A]
    (F : G →+ (Idx → Idx → (E L).Point))
    (law : GeometricLaw F φ z) (hn : ∀ x, ‖φ x‖=‖x‖)
    (hz : z^7=1) (hne : z≠1) (he : φ e=z+z^2+z^4)
    {I : Type} [Finite I] (P : I → (Idx × Idx) → (E L).Point)
    (hp : ∀ p, Limit (flatten F) p → (2:ℕ) • p = 0 → ∃ i, P i=p)
    (f : G →+ A) (hs : Function.Surjective f) (h₂ : ∀ x : A, x+x=0)
    (hk : SmallKernel F f) : Nat.card A ≤ 8 * Nat.card I := by
  obtain ⟨ε,hε,hstep⟩ := count_digits F law hn hz hne he
  obtain ⟨δ,hδ,hnear⟩ := concentration (flatten F) (fun p => ∃ i, P i=p) hp
  obtain ⟨η,hη,hker⟩ := hk
  obtain ⟨r,s,hr,hr',hrε,hrδ,hrη,hsr⟩ := small_power (L:=L) ε δ η hε hδ hη
  have hr2 : 0<r/2 := half_pos hr
  have hr2' : r/2≤1/4 := (half_le_self hr.le).trans hr'
  let U := Chart F hr hr'
  let V := Chart F hr2 hr2'
  have fin : Finite (G ⧸ V) := finite_mod hr2 hr2' (flatten F) V
    (fun x => ⟨fun hv p => hv p.1 p.2,fun hv i j => hv (i,j)⟩)
  have hw := hstep U V ⟨hr,hr',fun _ => Iff.rfl,fun _ => Iff.rfl⟩ hrε s hsr
  let D : G → I → Prop := fun x l => ∀ i j, Near r (F x i j-P l (i,j))
  refine cover_bound U V hw D ?_ ?_ f hs h₂ ?_
  · intro x hx
    obtain ⟨p,⟨i,rfl⟩,hi⟩ := hnear r hr hrδ x (fun q => by
      have hy := hx q.1 q.2
      rw [map_add,Pi.add_apply,Pi.add_apply,←two_nsmul] at hy
      exact hy)
    exact ⟨i,fun i j => hi (i,j)⟩
  · intro x y l hx hy i j
    rw [map_sub,Pi.sub_apply,Pi.sub_apply,←sub_sub_sub_cancel_right _ _ (P l (i,j))]
    exact (hx i j).sub hr hr' (hy i j)
  · intro x hx
    exact hker x (fun i j => (hx i j).increase ((half_le_self hr.le).trans hrη))

end FctCubeSeven.KleinTangent

/-!
Good reduction for the two-division torsor on the elliptic quotient.
At a prime away from two and seven, the translate by a nontrivial
two-torsion point cannot have the same reduction as the original point.
This is the inertia step in the unramified support argument.
-/
namespace FctCubeSeven.C5.Formal
open WeierstrassCurve WeierstrassCurve.Affine
open WithZero

namespace Good
variable {L : Type} [Field L] {x y u z r : L} {v : Valuation L ℤᵐ⁰}

private theorem small_nat (v : Valuation L ℤᵐ⁰) (n : ℕ) : v (n:L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (map_one v).le

private theorem smallB (v : Valuation L ℤᵐ⁰) : v (-35) ≤ 1 := by
  rw [v.map_neg]
  exact small_nat v 35

private theorem smallC (v : Valuation L ℤᵐ⁰) : v (-98) ≤ 1 := by
  rw [v.map_neg]
  exact small_nat v 98

private theorem times_le (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x*y) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hx).trans hy

private theorem times_lt (hx : v x ≤ 1) (hy : v y < 1) : v (x*y) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hx).trans_lt hy

private theorem pow_le (hx : v x ≤ 1) (n : ℕ) : v (x^n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le hx

private theorem good (h : v 42 = 1) : v 2 = 1 ∧ v 7 = 1 := by
  constructor
  · have he : 1 = v 2*v 21 := by rw [← map_mul,← h];norm_num
    exact (small_nat v 2).antisymm (he.trans_le
      (mul_le_of_le_one_right zero_le (small_nat v 21)))
  · have he : 1 = v 7*v 6 := by rw [← map_mul,← h];norm_num
    exact (small_nat v 7).antisymm (he.trans_le
      (mul_le_of_le_one_right zero_le (small_nat v 6)))

private theorem nonsingular_mod (h : v 42=1) (hx : v x ≤ 1)
    (hF : v (x^3+(-35:L)*x+(-98:L)) < 1)
    (hD : v (3*x^2+(-35:L)) < 1) : False := by
  obtain ⟨h₂,h₇⟩ := good h
  have hv : v ((2:L)^8 * 7^3) < 1 := by
    rw [show (2:L)^8*7^3 =
      (4*(-35)^2)*(3*x^2+(-35)) -
      (3*(2*(-35)*x-3*(-98)))*
        (3*(x^3+(-35)*x+(-98))-x*(3*x^2+(-35))) by ring]
    exact v.map_sub_lt
      (times_lt (times_le (small_nat v 4) (pow_le (smallB v) 2)) hD)
      (times_lt (times_le (small_nat v 3)
        (v.map_sub_le (times_le (times_le (small_nat v 2) (smallB v)) hx)
          (times_le (small_nat v 3) (smallC v))))
        (v.map_sub_lt (times_lt (small_nat v 3) hF) (times_lt hx hD)))
  rw [map_mul,map_pow,map_pow,h₂,h₇,one_pow,one_pow,one_mul] at hv
  exact lt_irrefl _ hv

private theorem root_integral (v : Valuation L ℤᵐ⁰)
    (a : (E L).Nonsingular r 0) : v r ≤ 1 := by
  by_contra! hr
  have he : r^3 = -((-35)*r + (-98)) := by linear_combination -eqn a.1
  have hv : v (r^3) ≤ v r := by
    rw [he,v.map_neg]
    apply v.map_add_le _ ((smallC v).trans hr.le)
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (smallB v)
  rw [map_pow] at hv
  exact (pow_lt_pow_right₀ hr (show 1 < 3 by decide)).not_ge (by rwa [pow_one])

variable [DecidableEq L]

private theorem translate (p : (E L).Nonsingular x y) (a : (E L).Nonsingular r 0)
    (q : (E L).Nonsingular u z) (h : (.some _ _ p : (E L).Point) + Point.some _ _ a = Point.some _ _ q) :
    (x-r)*(u-r)=3*r^2+(-35:L) := by
  have hn : ¬ (x=r ∧ y=(E L).negY r 0) := by
    rintro ⟨hx,hy⟩
    rw [Point.add_of_Y_eq hx hy] at h
    cases h
  rw [Point.add_some hn] at h
  let m := (E L).slope x r y 0
  have hu : m^2-x-r=u := by
    have h' := (Point.some.inj h).1
    simpa only [addX,E,W,zero_mul,add_zero,sub_zero,m] using h'
  obtain ⟨h₁,h₂⟩ := slope_laws p a hn
  linear_combination -(x-r)*hu+m*h₁-h₂

private theorem integral_pair (p : (E L).Nonsingular x y) (a : (E L).Nonsingular r 0)
    (q : (E L).Nonsingular u z) (h : (.some _ _ p : (E L).Point) + Point.some _ _ a = Point.some _ _ q)
    (hσ : v u ≤ 1 ↔ v x ≤ 1) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hr := root_integral v a
  have hx : v x ≤ 1 := by
    by_contra! hx
    have he : v ((x-r)*(u-r)) ≤ 1 := by
      rw [translate p a q h]
      exact v.map_add_le (times_le (small_nat v 3) (pow_le hr 2)) (smallB v)
    have hu : 1 < v u := lt_of_not_ge fun h => hx.not_ge (hσ.mp h)
    rw [map_mul,v.map_sub_eq_of_lt_left (hr.trans_lt hx),
      v.map_sub_eq_of_lt_left (hr.trans_lt hu)] at he
    exact (one_lt_mul_of_lt_of_le hx hu.le).not_ge he
  have hy : v (y^2) ≤ 1 := by
    rw [eqn p.1]
    exact v.map_add_le (v.map_add_le (pow_le hx 3) (times_le (smallB v) hx)) (smallC v)
  rw [map_pow] at hy
  exact ⟨hx,le_of_not_gt fun h' => (one_lt_pow₀ h' (by decide : (2:ℕ)≠0)).not_ge hy⟩

private theorem bounded_slope (p : (E L).Nonsingular x y) (a : (E L).Nonsingular r 0)
    (q : (E L).Nonsingular u z) (h : (.some _ _ q : (E L).Point) - Point.some _ _ p = Point.some _ _ a)
    (hx : v x ≤ 1) (hu : v u ≤ 1) :
    ∃ m : L, v m ≤ 1 ∧ m*(u-x)=z+y ∧ u^2+u*x+x^2+(-35:L)=m*(z-y) := by
  have p' := (nonsingular_neg ..).mpr p
  rw [sub_eq_add_neg,Point.neg_some] at h
  have hn : ¬(u=x ∧ z=(E L).negY x ((E L).negY x y)) := by
    rintro ⟨hu,hz⟩
    rw [Point.add_of_Y_eq hu hz] at h
    cases h
  rw [Point.add_some hn] at h
  let m := (E L).slope u x z ((E L).negY x y)
  have he : m^2-u-x=r := by
    have h' := (Point.some.inj h).1
    simpa only [m,addX,E,W,zero_mul,add_zero,sub_zero] using h'
  have hm : v (m^2) ≤ 1 := by
    rw [show m^2=r+x+u by linear_combination he]
    exact v.map_add_le (v.map_add_le (root_integral v a) hx) hu
  rw [map_pow] at hm
  refine ⟨m,le_of_not_gt fun h' => (one_lt_pow₀ h' (by decide : (2:ℕ)≠0)).not_ge hm,?_⟩
  have hh := slope_laws q p' hn
  simpa only [m,E,W,negY,zero_mul,neg_zero,add_zero,sub_eq_add_neg,neg_neg] using hh

private theorem separate (p : (E L).Nonsingular x y) (a : (E L).Nonsingular r 0)
    (q : (E L).Nonsingular u z) (h : (.some _ _ q : (E L).Point) - Point.some _ _ p = Point.some _ _ a)
    (hgood : v 42=1) (hσ : v u ≤ 1 ↔ v x ≤ 1)
    (hi : v x ≤ 1 → v (u-x)<1) (hj : v y ≤ 1 → v (z-y)<1) : False := by
  have h' : (.some _ _ p : (E L).Point) + Point.some _ _ a = Point.some _ _ q := by
    rw [← h,add_comm,sub_add_cancel]
  obtain ⟨hx,hy⟩ := integral_pair p a q h' hσ
  have hu := hσ.mpr hx
  obtain ⟨m,hm,h₁,h₂⟩ := bounded_slope p a q h hx hu
  have h₃ := times_lt hm (hi hx)
  rw [h₁] at h₃
  have h₄ : v y < 1 := by
    have ht := v.map_sub_lt h₃ (hj hy)
    rwa [show z+y-(z-y)=2*y by ring,map_mul,(good hgood).1,one_mul] at ht
  apply nonsingular_mod hgood hx
  · rw [← eqn p.1,sq]
    exact times_lt hy h₄
  · rw [show 3*x^2+(-35:L)=(u^2+u*x+x^2+(-35:L))-(u+2*x)*(u-x) by ring,h₂]
    exact v.map_sub_lt (times_lt hm (hj hy))
      (times_lt (v.map_add_le hu (times_le (small_nat v 2) hx)) (hi hx))

private theorem two_torsion (v : Valuation L ℤᵐ⁰) (hgood : v 42=1)
    (D : (E L).Point) (hd : (2:ℕ) • D = 0) (hn : D ≠ 0) :
    ∃ r, ∃ a : (E L).Nonsingular r 0, D = Point.some _ _ a := by
  rw [two_nsmul] at hd
  have h := eq_neg_of_add_eq_zero_left hd
  cases D with
  | zero => exact (hn rfl).elim
  | some x y p =>
    rw [Point.neg_some] at h
    have he := (Point.some.inj h).2
    have h₂ : (2:L) ≠ 0 := by
      intro hz
      have ht := (good hgood).1
      rw [hz,map_zero] at ht
      exact zero_ne_one ht
    have hy : 2*y=0 := by
      dsimp only [E,W,negY] at he
      linear_combination he
    have hy' := (mul_eq_zero.mp hy).resolve_left h₂
    subst y
    exact ⟨x,p,rfl⟩

end Good

theorem inertia_half {L : Type} [Field L] [DecidableEq L]
    (v : Valuation L ℤᵐ⁰) (σ : L →+* L)
    (hgood : v 42 = 1)
    (hi : ∀ x, v x ≤ 1 → v (σ x-x)<1)
    {x y : L} (p : (E L).Nonsingular x y) (q : (E L).Nonsingular (σ x) (σ y))
    (h : (2:ℕ) • (.some _ _ p : (E L).Point) = (2:ℕ) • Point.some _ _ q) :
    (.some _ _ p : (E L).Point) = .some _ _ q := by
  by_contra hn
  let D := (.some _ _ q : (E L).Point) - .some _ _ p
  have hd : (2:ℕ) • D = 0 := by unfold D; rw [smul_sub,← h,sub_self]
  obtain ⟨r,a,ha⟩ := Good.two_torsion v hgood D hd (sub_ne_zero.mpr (Ne.symm hn))
  have hh : v (σ x) ≤ 1 ↔ v x ≤ 1 := by
    constructor
    · intro hu
      by_contra! hx
      have xn : x ≠ 0 := by intro h;rw [h,map_zero] at hx;exact hx.not_ge zero_le_one
      have hr := (v.one_lt_val_iff xn).mp hx
      have hm := v.map_add_lt (hi x⁻¹ hr.le) hr
      rw [sub_add_cancel,map_inv₀] at hm
      exact ((v.one_lt_val_iff ((map_ne_zero σ).mpr xn)).mpr hm).not_ge hu
    · intro hx
      have hh := v.map_add_le (hi x hx).le hx
      rwa [sub_add_cancel] at hh
  exact Good.separate p a q ha hgood hh (hi x) (hi y)

end FctCubeSeven.C5.Formal

/-!
Local support of the triangle labels. In the inertia field the square
root is already present. The ramification index from that field to the
full splitting field is the cardinality of the same inertia group,
so one can cancel the common positive exponent in the valuation.
-/
namespace FctCubeSeven.C5.Formal
open NumberField IsDedekindDomain WithZero
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L]

omit [NumberField K] in
theorem inertia_small (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/K))
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/K)) (x : L) (hx : w.valuation L x ≤ 1) :
    w.valuation L (σ x-x) < 1 := by
  let v := w.valuation L
  have small (n : 𝓞 L) : v (σ (n:L) - (n:L)) < 1 := by
    have hh := (w.valuation_lt_one_iff_mem (K:=L) (σ • n - n)).mpr (hσ n)
    exact hh
  obtain ⟨n,d,hd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  let a := ((d:𝓞 L):L)
  have ha : v a=1 := (w.valuation_eq_one_iff_notMem (K:=L)).mpr d.property
  have hb : v (σ a)=1 := by
    have hlt : v (σ a-a)<v a := (small d).trans_eq ha.symm
    have he := v.map_add_eq_of_lt_right hlt
    rwa [sub_add_cancel,ha] at he
  have hp : v (x*(σ a-a)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt (small d)
  have h := v.map_sub_lt (small n) hp
  have he : ((σ (n:L) - (n:L)) - x*(σ a-a))=(σ x-x)*σ a := by
    change x*a=(n:L) at hd
    rw [← hd,map_mul]
    ring
  rw [he,map_mul,hb,mul_one] at h
  exact h

private theorem index_card (G : Type) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = Nat.card (w.asIdeal.inertia G) := by
  have hf := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal G]

variable [IsGalois K L]

set_option maxHeartbeats 1600000 in
theorem inertia_square (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] {x : K} {y : L} (he : algebraMap K L x = y^2)
    (hfix : ∀ σ : Gal(L/K), σ ∈ w.asIdeal.inertia Gal(L/K) → σ y=y) :
    IsSquare (v.valuation K x) := by
  let I := w.asIdeal.inertia Gal(L/K)
  let M : IntermediateField K L := FixedPoints.intermediateField I
  let u := w.under (𝓞 M)
  have hu : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hI : w.asIdeal.inertia I = ⊤ := by
    apply top_unique
    intro σ _
    exact σ.property
  have hram : w.asIdeal.ramificationIdx (𝓞 K) = w.asIdeal.ramificationIdx (𝓞 M) := by
    rw [index_card Gal(L/K) v w,index_card I u w]
    change Nat.card I = Nat.card (w.asIdeal.inertia I)
    rw [hI,Subgroup.card_top]
  let z : M := ⟨y,fun σ : I => hfix σ.val σ.property⟩
  have h₁ := v.valuation_liesOver L w x
  have h₂ := u.valuation_liesOver L w (z^2)
  rw [map_pow, map_pow (algebraMap M L),show algebraMap M L z=y by rfl] at h₂
  rw [he] at h₁
  rw [← hram] at h₂
  have hpos := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  exact (isSquare_iff_exists_sq _).mpr
    ⟨u.valuation M z,(pow_left_inj₀ zero_le zero_le hpos.ne').mp (h₁.trans h₂.symm)⟩

theorem inertia_support (v : HeightOneSpectrum (𝓞 K))
    (hv : (42 : 𝓞 K) ∉ v.asIdeal) {x : K} {y : L}
    (he : algebraMap K L x = y^2)
    (hfix : ∀ (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/K)),
      w.valuation L 42=1 → (∀ a : L, w.valuation L a ≤ 1 → w.valuation L (σ a-a)<1) →
      σ y=y) : IsSquare (v.valuation K x) := by
  obtain ⟨⟨J,hJ,hvJ⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 L)
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨J,hJ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩
  have h : w.asIdeal.LiesOver v.asIdeal := hvJ
  have hg : w.valuation L 42=1 := by
    have hnot := mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal 42).mpr hv
    rw [map_ofNat] at hnot
    have hh := (w.valuation_eq_one_iff_notMem (K:=L)).mpr hnot
    rwa [map_ofNat] at hh
  exact inertia_square v w he fun σ hσ => hfix w σ hg (inertia_small w σ hσ)

end FctCubeSeven.C5.Formal

/-!
Descent of octic labels modulo rational scalars. Pairwise ratios of
the proposed roots are enough: a nonzero twisted trace gives a covariant
root on one embedding, whose stabilizer descends it to the octic field.
This is the elementary independence-of-characters proof of Hilbert 90.
-/
noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra ℚ L]
  [IsAlgClosure ℚ L]

theorem norm_square (x : K) (hd : Module.finrank ℚ K = 8) (c : L)
    (u : (K →ₐ[ℚ] L) → L)
    (hs : ∀ σ : K →ₐ[ℚ] L, σ x=c*(u σ)^2)
    (hf : ∀ g : Gal(L/ℚ), g ((∏ σ, u σ)*c^4)=(∏ σ, u σ)*c^4) :
    IsSquare (Algebra.norm ℚ x) := by
  have hL : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  refine (isSquare_iff_exists_sq _).mpr ⟨r,?_⟩
  apply (algebraMap ℚ L).injective
  rw [Algebra.norm_eq_prod_embeddings ℚ L,map_pow,hr]
  simp_rw [hs]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    AlgHom.card ℚ K L,hd,Finset.prod_pow]
  ring

private def act (g : Gal(L/ℚ)) : Equiv.Perm (K →ₐ[ℚ] L) where
  toFun σ := g.toAlgHom.comp σ
  invFun σ := g.symm.toAlgHom.comp σ
  left_inv σ := AlgHom.ext fun x => g.symm_apply_apply (σ x)
  right_inv σ := AlgHom.ext fun x => g.apply_symm_apply (σ x)

omit [IsAlgClosure ℚ L] in
private theorem trace_ne (ι : K →ₐ[ℚ] L) (u : (K →ₐ[ℚ] L) → L) (hu : u ι ≠ 0) :
    ∃ z : K, (∑ σ : K →ₐ[ℚ] L, u ι/u σ*σ z) ≠ 0 := by
  by_contra! he
  have hh : (∑ σ : K →ₐ[ℚ] L, (u ι/u σ) • σ.toLinearMap) = 0 := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
      smul_eq_mul,LinearMap.zero_apply]
    exact he z
  have h := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap ℚ K L)
    (fun σ => u ι/u σ) hh ι
  exact (div_ne_zero hu hu) h

private theorem pull (ι : K →ₐ[ℚ] L) {u : (K →ₐ[ℚ] L) → L}
    (hu : ∀ σ, u σ ≠ 0)
    (hc : ∀ (g : Gal(L/ℚ)) (σ τ : K →ₐ[ℚ] L),
      g (u σ/u τ) = u (g.toAlgHom.comp σ)/u (g.toAlgHom.comp τ)) :
    ∃ y : K, ι y ≠ 0 ∧ ∀ g : Gal(L/ℚ),
      g (ι y)=u (g.toAlgHom.comp ι)/u ι * ι y := by
  obtain ⟨z,hz⟩ := trace_ne ι u (hu ι)
  let t := ∑ σ : K →ₐ[ℚ] L, u ι/u σ*σ z
  have he (g : Gal(L/ℚ)) : g t = u (g.toAlgHom.comp ι)/u ι * t := by
    unfold t
    rw [map_sum,Finset.mul_sum]
    apply Fintype.sum_equiv (act g)
    intro σ
    rw [map_mul,hc]
    change u (g.toAlgHom.comp ι)/u (g.toAlgHom.comp σ)*(g.toAlgHom.comp σ) z =
      u (g.toAlgHom.comp ι)/u ι*(u ι/u (g.toAlgHom.comp σ)*(g.toAlgHom.comp σ) z)
    rw [← mul_assoc,div_mul_div_cancel₀ (hu ι)]
  have ht : t ∈ ι.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange,
      IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg' : g.toAlgHom.comp ι = ι :=
      AlgHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg (ι x)
        (ι.mem_fieldRange.mpr ⟨x,rfl⟩)
    rw [he,hg',div_self (hu ι),one_mul]
  obtain ⟨y,hy⟩ := ι.mem_fieldRange.mp ht
  refine ⟨y,hy.trans_ne hz,?_⟩
  intro g
  rw [hy,he]

theorem ratio_descent (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosure ℚ L]
    (x : K) (hx : x ≠ 0) :
    (∃ q : ℚ, q ≠ 0 ∧ IsSquare (x*(q:K))) ↔
      ∃ u : (K →ₐ[ℚ] L) → L,
        (∀ σ τ : K →ₐ[ℚ] L, σ x/τ x=(u σ/u τ)^2) ∧
        ∀ (g : Gal(L/ℚ)) (σ τ : K →ₐ[ℚ] L),
          g (u σ/u τ) = u (g.toAlgHom.comp σ)/u (g.toAlgHom.comp τ) := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp h
    refine ⟨fun σ => σ y,?_,?_⟩
    · intro σ τ
      change x*algebraMap ℚ K q=y^2 at hy
      rw [div_pow,← map_pow,← map_pow,← hy,map_mul,map_mul,σ.commutes,τ.commutes,
        mul_div_mul_right _ _ ((map_ne_zero _).mpr hq)]
    · intro g σ τ
      rw [map_div₀];rfl
  · rintro ⟨u,h,hc⟩
    have hn (σ : K →ₐ[ℚ] L) : σ x ≠ 0 := (map_ne_zero σ).mpr hx
    have hu (σ : K →ₐ[ℚ] L) : u σ ≠ 0 := by
      intro he
      have hh := h σ σ
      rw [div_self (hn σ),he,zero_div,zero_pow (by decide : (2:ℕ)≠0)] at hh
      exact one_ne_zero hh
    have hL : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    let ι : K →ₐ[ℚ] L := IsAlgClosed.lift
    obtain ⟨y,hy,he⟩ := pull ι hu hc
    have ht : (ι y)^2 / ι x ∈ Set.range (algebraMap ℚ L) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro g
      rw [map_div₀,map_pow,he,mul_pow,← h (g.toAlgHom.comp ι) ι]
      change ((g.toAlgHom.comp ι) x/ι x*(ι y)^2)/(g.toAlgHom.comp ι) x = _
      have hn₁ := hn ι
      have hn₂ := hn (g.toAlgHom.comp ι)
      field_simp
    obtain ⟨q,hq⟩ := ht
    refine ⟨q,(map_ne_zero (algebraMap ℚ L)).mp (hq.trans_ne
      (div_ne_zero (pow_ne_zero _ hy) (hn ι))),(isSquare_iff_exists_sq _).mpr ⟨y,?_⟩⟩
    change x*algebraMap ℚ K q=y^2
    apply ι.injective
    change ι (x*algebraMap ℚ K q)=ι (y^2)
    rw [map_mul,map_pow,ι.commutes,hq,mul_div_cancel₀ _ (hn ι)]

end FctCubeSeven.C5.Octic
end

end
end
end
end
end
end

section

/-!
An infinitesimal affine coordinate for differences of neighboring points
on the cyclic elliptic quotient. The ordinate at the reference point
is a unit. No claim about the residue classes of rational points is used.
-/
noncomputable section

namespace FctCubeSeven.Smooth.AffineJet

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ} {x y u v : L}

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem norm_product {a b : L} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
    ‖a * b‖ ≤ c * d := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

omit [DecidableEq L] in
private theorem norm_unit_add {a b : L} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ‖a + b‖ = 1 := by
  have hh : ‖b‖ < ‖a‖ := by rwa [ha]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh.ne', max_eq_left hh.le, ha]

/-- On a nonvertical reduction disk, the infinity-chart difference equals the
affine horizontal difference divided by twice the reference ordinate, up to
an error of order two. The estimate applies at every sufficiently small radius. -/
theorem affine_difference
    (p : (E L).Nonsingular x y) (q : (E L).Nonsingular u v)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (h₂ : ‖(2 : L)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ r) (hv : ‖v - y‖ ≤ r) :
    let S : (E L).Point := .some u v q - .some x y p
    Near r S ∧ ‖t S - (u - x) / (2 * y)‖ ≤ r ^ 2 := by
  dsimp only
  have hr₁ : r < 1 := by linarith
  have hr₂ : r ^ 2 ≤ r := by
    rw [sq]
    exact mul_le_of_le_one_left hr.le hr₁.le
  have hr₃ : r ^ 3 ≤ r ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr₁.le
  have hu₁ : ‖u‖ ≤ 1 := by
    rw [← sub_add_cancel u x]
    exact sum (hu.trans hr₁.le) hx
  have hv₁ : ‖v‖ ≤ 1 := by
    rw [← sub_add_cancel v y]
    exact sum (hv.trans hr₁.le) hy.le
  have hTwo : ‖2 * y‖ = 1 := by rw [norm_mul, h₂, hy, one_mul]
  have hY : ‖v + y‖ = 1 := by
    rw [show v + y = 2 * y + (v - y) by ring]
    exact norm_unit_add hTwo (hv.trans_lt hr₁)
  have hTwo0 : 2 * y ≠ 0 := norm_ne_zero_iff.mp (by rw [hTwo]; norm_num)
  have hY0 : v + y ≠ 0 := norm_ne_zero_iff.mp (by rw [hY]; norm_num)
  by_cases he : u = x
  · have hne : v ≠ (E L).negY x y := by
      intro hh
      have hh' : v = -y := by simpa only [E, W, negY, zero_mul, sub_zero] using hh
      exact hY0 (by rw [hh', neg_add_cancel])
    have hEqY : v = y := Y_eq_of_Y_ne q.1 p.1 he hne
    have hEq : (.some u v q : (E L).Point) = .some x y p := by
      subst u
      subst v
      rfl
    rw [hEq, sub_self]
    refine ⟨origin hr.le, ?_⟩
    rw [he, sub_self, zero_div, sub_zero, show t (0 : (E L).Point) = 0 by rfl, norm_zero]
    exact sq_nonneg r
  let δ : L := (u - x) / (v + y)
  let J : L := 1 - (2 * u + x) * δ ^ 2 + v * δ ^ 3
  let M : L := (v + y) / (u - x)
  let X : L := M ^ 2 - u - x
  let Y : L := -(M * (X - u) + v)
  let S : (E L).Point := .some u v q - .some x y p
  have hδ : ‖δ‖ ≤ r := by rw [show δ = (u - x) / (v + y) by rfl, norm_div, hY, div_one]; exact hu
  have hδ0 : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) hY0
  have hδ₂ : ‖δ ^ 2‖ ≤ r ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hδ₃ : ‖δ ^ 3‖ ≤ r ^ 3 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hδ 3
  have h2ux : ‖2 * u + x‖ ≤ 1 := sum (times h₂.le hu₁) hx
  have hJ : ‖J‖ = 1 := by
    rw [show J = 1 + (v * δ ^ 3 - (2 * u + x) * δ ^ 2) by dsimp only [J]; ring]
    apply norm_unit_add (norm_one : ‖(1 : L)‖ = 1)
    exact (diff (times hv₁ (hδ₃.trans hr₃)) (times h2ux hδ₂)).trans_lt (hr₂.trans_lt hr₁)
  have hJ0 : J ≠ 0 := norm_ne_zero_iff.mp (by rw [hJ]; norm_num)
  have hM : M * δ = 1 := by
    dsimp only [M, δ]
    field_simp [hY0, sub_ne_zero.mpr he]
  have hX : -X * δ ^ 3 = -(δ * (1 - (u + x) * δ ^ 2)) := by
    calc
      _ = -((M * δ) ^ 2 * δ - (u + x) * δ ^ 3) := by dsimp only [X]; ring
      _ = _ := by rw [hM]; ring
  have hYY : Y * δ ^ 3 = -J := by
    calc
      _ = -((M * δ) ^ 3 - (M * δ) * (2 * u + x) * δ ^ 2 + v * δ ^ 3) := by
        dsimp only [X, Y]
        ring
      _ = _ := by rw [hM]; dsimp only [J]; ring
  have hAdd : ∃ h : (E L).Nonsingular X Y, S = .some X Y h := by
    have hm : (E L).slope u x v ((E L).negY x y) = M := by
      rw [slope_of_X_ne he]
      simp only [negY, zero_mul, sub_zero, sub_neg_eq_add, M]
    have hX' : (E L).addX u x M = X := by simp only [addX, zero_mul, add_zero, sub_zero, X]
    have hY' : (E L).addY u x v M = Y := by
      rw [addY, negAddY, hX']
      simp only [negY, zero_mul, sub_zero, Y]
    have hb : ¬ (u = x ∧ v = (E L).negY x ((E L).negY x y)) := fun e => he e.1
    have hh := nonsingular_add q ((nonsingular_neg ..).mpr p) hb
    have h : (E L).Nonsingular X Y := by simpa only [hm, hX', hY'] using hh
    refine ⟨h, ?_⟩
    unfold S
    rw [sub_eq_add_neg, Point.neg_some, Point.add_some hb, Point.some.injEq]
    exact ⟨by rw [hm, hX'], by rw [hm, hY']⟩
  obtain ⟨h, hS⟩ := hAdd
  have ht : t S = δ * (1 - (u + x) * δ ^ 2) / J := by
    rw [hS]
    change (-X) / Y = _
    calc
      _ = ((-X) * δ ^ 3) / (Y * δ ^ 3) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 3 hδ0)]
      _ = _ := by rw [hX, hYY, neg_div_neg_eq]
  have hw : w S = δ ^ 3 / J := by
    rw [hS]
    change (-1 : L) / Y = _
    calc
      _ = ((-1 : L) * δ ^ 3) / (Y * δ ^ 3) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 3 hδ0)]
      _ = _ := by rw [neg_one_mul, hYY, neg_div_neg_eq]
  have hQ : ‖1 - (u + x) * δ ^ 2‖ ≤ 1 := by
    exact diff norm_one.le (times (sum hu₁ hx) (hδ₂.trans (hr₂.trans hr₁.le)))
  have hn : Near r S := by
    refine ⟨Or.inr (by rw [hw]; exact div_ne_zero (pow_ne_zero 3 hδ0) hJ0), ?_, ?_⟩
    · rw [ht, norm_div, hJ, div_one]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hQ).trans hδ
    · rw [hw, norm_div, hJ, div_one]
      exact hδ₃.trans (hr₃.trans hr₂)
  have htδ : ‖t S - δ‖ ≤ r ^ 2 := by
    rw [ht, show δ * (1 - (u + x) * δ ^ 2) / J - δ =
      δ * δ ^ 2 * (u - v * δ) / J by field_simp [hJ0]; dsimp only [J]; ring,
      norm_div, hJ, div_one]
    have hi : ‖u - v * δ‖ ≤ 1 := diff hu₁ (times hv₁ (hδ.trans hr₁.le))
    have hh := norm_product hδ hδ₂
    calc
      _ ≤ r * (r ^ 2) := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans hh
      _ = r ^ 3 := by ring
      _ ≤ r ^ 2 := hr₃
  have hδ' : ‖δ - (u - x) / (2 * y)‖ ≤ r ^ 2 := by
    rw [show δ - (u - x) / (2 * y) = (u - x) * (y - v) / ((v + y) * (2 * y)) by
      dsimp only [δ]
      rw [div_sub_div _ _ hY0 hTwo0]
      congr 1
      ring,
      norm_div, norm_mul (v + y) (2 * y), hY, hTwo, one_mul, div_one, sq]
    have hv' : ‖y - v‖ ≤ r := by rwa [norm_sub_rev]
    exact norm_product hu hv'
  change Near r S ∧ ‖t S - (u - x) / (2 * y)‖ ≤ r ^ 2
  refine ⟨hn, ?_⟩
  rw [← sub_add_sub_cancel (t S) δ ((u - x) / (2 * y))]
  exact sum htδ hδ'

end FctCubeSeven.Smooth.AffineJet

end
end

section

/-!
Compare two first-order directions of potentially different depths.
Arithmetic in a unit-denominator chart preserves their agreement.
Thus the 251² check can be compared with an arbitrary separating
depth without treating the unknown point's depth as discrete.
-/
noncomputable section

namespace FctCubeSeven.Smooth.ProjectionJet

open C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {d e x y z u v w : L}

def Parallel (d e x y z : L) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖y - x‖ ≤ ‖d‖ ∧ ‖z - x‖ ≤ ‖e‖ ∧
    ‖(y - x) / d - (z - x) / e‖ < 1

namespace Parallel

omit [IsUltrametricDist L] in
theorem const (d e : L) {x : L} (hx : ‖x‖ ≤ 1) : Parallel d e x x x := by
  exact ⟨hx, by simpa only [sub_self, norm_zero] using norm_nonneg d,
    by simpa only [sub_self, norm_zero] using norm_nonneg e, by simp⟩

private theorem norm_add_lt {a b : L} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)

private theorem norm_sub_lt {a b : L} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact norm_add_lt ha (by rwa [norm_neg])

private theorem norm_perturb_le {a b d : L} (ha : ‖a‖ ≤ 1) (h : ‖b - a‖ ≤ ‖d‖)
    (hd : ‖d‖ < 1) : ‖b‖ ≤ 1 := by
  rw [← sub_add_cancel b a]
  exact sum (h.trans hd.le) ha

private theorem norm_perturb_eq {a b d : L} (ha : ‖a‖ = 1) (h : ‖b - a‖ ≤ ‖d‖)
    (hd : ‖d‖ < 1) : ‖b‖ = 1 := by
  have hh : ‖b - a‖ < ‖a‖ := by rw [ha]; exact h.trans_lt hd
  rw [← sub_add_cancel b a,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh.ne, max_eq_right hh.le, ha]

theorem add (h : Parallel d e x y z) (g : Parallel d e u v w) :
    Parallel d e (x + u) (y + v) (z + w) := by
  refine ⟨sum h.1 g.1, ?_, ?_, ?_⟩
  · rw [show y + v - (x + u) = (y - x) + (v - u) by ring]
    exact sum h.2.1 g.2.1
  · rw [show z + w - (x + u) = (z - x) + (w - u) by ring]
    exact sum h.2.2.1 g.2.2.1
  · rw [show (y + v - (x + u)) / d - (z + w - (x + u)) / e =
      ((y - x) / d - (z - x) / e) + ((v - u) / d - (w - u) / e) by
      simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt h.2.2.2 g.2.2.2

theorem neg (h : Parallel d e x y z) : Parallel d e (-x) (-y) (-z) := by
  have he (a b : L) : -a - -b = -(a - b) := by ring
  refine ⟨by rw [norm_neg]; exact h.1, by rw [he, norm_neg]; exact h.2.1,
    by rw [he, norm_neg]; exact h.2.2.1, ?_⟩
  rw [he, he, neg_div, neg_div, he, norm_neg]
  exact h.2.2.2

theorem sub (h : Parallel d e x y z) (g : Parallel d e u v w) :
    Parallel d e (x - u) (y - v) (z - w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Parallel d e x y z) (g : Parallel d e u v w) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) :
    Parallel d e (x * u) (y * v) (z * w) := by
  have hv := norm_perturb_le g.1 g.2.1 hd₁
  have hw := norm_perturb_le g.1 g.2.2.1 he₁
  refine ⟨times h.1 g.1, ?_, ?_, ?_⟩
  · rw [show y * v - x * u = v * (y - x) + x * (v - u) by ring]
    exact sum (times hv h.2.1) (times h.1 g.2.1)
  · rw [show z * w - x * u = w * (z - x) + x * (w - u) by ring]
    exact sum (times hw h.2.2.1) (times h.1 g.2.2.1)
  · have hZ : ‖(z - x) / e‖ ≤ 1 := by
      rw [norm_div, div_le_one₀ (norm_pos_iff.mpr he)]
      exact h.2.2.1
    have hVW : ‖v - w‖ < 1 := by
      rw [show v - w = (v - u) - (w - u) by ring]
      exact norm_sub_lt (g.2.1.trans_lt hd₁) (g.2.2.1.trans_lt he₁)
    rw [show (y * v - x * u) / d - (z * w - x * u) / e =
      v * ((y - x) / d - (z - x) / e) + ((z - x) / e) * (v - w) +
        x * ((v - u) / d - (w - u) / e) by simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt (norm_add_lt ((times hv le_rfl).trans_lt h.2.2.2)
      ((times hZ le_rfl).trans_lt hVW)) ((times h.1 le_rfl).trans_lt g.2.2.2)

theorem inv (h : Parallel d e x y z) (hx : ‖x‖ = 1) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) : Parallel d e x⁻¹ y⁻¹ z⁻¹ := by
  have hy := norm_perturb_eq hx h.2.1 hd₁
  have hz := norm_perturb_eq hx h.2.2.1 he₁
  have hX : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have hY : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; norm_num)
  have hZ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have hxy : y⁻¹ - x⁻¹ = -(y - x) / (x * y) := by field_simp [hX, hY]; ring
  have hxz : z⁻¹ - x⁻¹ = -(z - x) / (x * z) := by field_simp [hX, hZ]; ring
  have hYZ : ‖y - z‖ < 1 := by
    rw [show y - z = (y - x) - (z - x) by ring]
    exact norm_sub_lt (h.2.1.trans_lt hd₁) (h.2.2.1.trans_lt he₁)
  have hxy' : ‖(x * y)⁻¹‖ = 1 := by rw [norm_inv, norm_mul, hx, hy, mul_one, inv_one]
  have hInv : ‖(x * z)⁻¹ - (x * y)⁻¹‖ < 1 := by
    rw [show (x * z)⁻¹ - (x * y)⁻¹ = x * (y - z) / ((x * z) * (x * y)) by
      field_simp [hX, hY, hZ],
      norm_div, norm_mul x _, norm_mul (x * z) _, norm_mul x z, norm_mul x y, hx, hy, hz]
    simpa only [one_mul, div_one] using hYZ
  have hZ' : ‖(z - x) / e‖ ≤ 1 := by
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr he)]
    exact h.2.2.1
  refine ⟨by rw [norm_inv, hx, inv_one], ?_, ?_, ?_⟩
  · rw [hxy, norm_div, norm_neg, norm_mul, hx, hy, one_mul, div_one]
    exact h.2.1
  · rw [hxz, norm_div, norm_neg, norm_mul, hx, hz, one_mul, div_one]
    exact h.2.2.1
  · rw [hxy, hxz, show -(y - x) / (x * y) / d - -(z - x) / (x * z) / e =
      (x * y)⁻¹ * -((y - x) / d - (z - x) / e) +
        ((z - x) / e) * ((x * z)⁻¹ - (x * y)⁻¹) by
        simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt
      ((times hxy'.le (le_refl _)).trans_lt (by rw [norm_neg]; exact h.2.2.2))
      ((times hZ' (le_refl _)).trans_lt hInv)

theorem pow (h : Parallel d e x y z) (he : e ≠ 0) (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1)
    (n : ℕ) : Parallel d e (x ^ n) (y ^ n) (z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const d e (norm_one : ‖(1 : L)‖ = 1).le
  | succ n ih => simpa only [pow_succ] using ih.mul h he hd₁ he₁

end Parallel

/-- Comparison of the horizontal coordinates of the true cyclic
quotient, after its three integral chart coordinates have been matched. -/
theorem cyclic_x (h : Parallel d e x y z) (g : Parallel d e u v w)
    {a b c : L} (k : Parallel d e a b c) (hUnit : ‖x * u * a‖ = 1) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) :
    Parallel d e (Cyclic.X x u a) (Cyclic.X y v b) (Cyclic.X z w c) := by
  have ht := (h.mul g he hd₁ he₁).mul k he hd₁ he₁
  have h₁ := (h.pow he hd₁ he₁ 2).mul g he hd₁ he₁
  have h₂ := (g.pow he hd₁ he₁ 2).mul k he hd₁ he₁
  have h₃ := (k.pow he hd₁ he₁ 2).mul h he hd₁ he₁
  have hU := ((h₁.add h₂).add h₃).add ht
  have hinv := ht.inv hUnit he hd₁ he₁
  have h4 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 4)
  have h7 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 7)
  simpa only [Cyclic.X, Cyclic.U, div_eq_mul_inv, Nat.cast_ofNat] using
    h7.sub ((h4.mul hU he hd₁ he₁).mul hinv he hd₁ he₁)

end FctCubeSeven.Smooth.ProjectionJet

end
end

section

/-!
The tangent direction of two distinct Klein points in the affine x = 1
disk, at their actual distance. The depth need not be discrete.
-/
noncomputable section

namespace FctCubeSeven.Smooth.KleinJet
open C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]

def f (y z : L) : L := y + y ^ 3 * z + z ^ 3

def dy (y z : L) : L := 1 + 3 * y ^ 2 * z

def dz (y z : L) : L := y ^ 3 + 3 * z ^ 2

private theorem normalize_second {Y Z a b : L} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hYZ : r = max ‖Y‖ ‖Z‖)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1) (hLin : ‖a * Y + b * Z‖ ≤ r ^ 2) :
    ∃ d : L, d ≠ 0 ∧ ‖d‖ = r ∧ ‖Y / d - b‖ < 1 ∧ ‖Z / d + a‖ < 1 := by
  have hrr : r ^ 2 < r := by
    rw [sq]
    exact mul_lt_of_lt_one_left hr hr'
  have hZ : ‖Z‖ ≤ max (r ^ 2) ‖Y‖ := by
    have h : ‖b * Z‖ ≤ max (r ^ 2) ‖Y‖ := by
      rw [show b * Z = (a * Y + b * Z) + -(a * Y) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max hLin (by rw [norm_neg]; exact times ha le_rfl))
    simpa only [norm_mul, hb, one_mul] using h
  have hY : ‖Y‖ = r := by
    apply le_antisymm (by rw [hYZ]; exact le_max_left _ _)
    by_contra! h
    have h' := hZ.trans_lt (max_lt hrr h)
    exact (not_lt_of_ge hYZ.le) (max_lt h h')
  have hY₀ : Y ≠ 0 := norm_pos_iff.mp (by rw [hY]; exact hr)
  have hb₀ : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
  let d := Y / b
  have hd : d ≠ 0 := div_ne_zero hY₀ hb₀
  have hd' : ‖d‖ = r := by rw [show d = Y / b by rfl, norm_div, hY, hb, div_one]
  have hA : Y / d = b := by dsimp only [d]; field_simp [hY₀, hb₀]
  have hB : Z + a * d = (a * Y + b * Z) / b := by
    dsimp only [d]
    field_simp [hb₀]
    ring
  refine ⟨d, hd, hd', by rw [hA, sub_self, norm_zero]; norm_num, ?_⟩
  rw [show Z / d + a = (Z + a * d) / d by field_simp [hd],
    norm_div, hd', div_lt_one₀ hr, hB, norm_div, hb, div_one]
  exact hLin.trans_lt hrr

/-- Every nonzero separation in a smooth (x=1) Klein disk is, after
rescaling by its own radius, proportional modulo norm (<1) to the
explicit tangent ((f_z,-f_y)). -/
theorem tangent {y z u v : L} {r : ℝ}
    (hp : f y z = 0) (hq : f u v = 0)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hr : 0 < r) (hr' : r < 1) (hR : r = max ‖u - y‖ ‖v - z‖)
    (hsmooth : ‖dy y z‖ = 1 ∨ ‖dz y z‖ = 1) :
    ∃ d : L, d ≠ 0 ∧ ‖d‖ = r ∧
      ‖(u - y) / d - dz y z‖ < 1 ∧ ‖(v - z) / d + dy y z‖ < 1 := by
  let Y := u - y
  let Z := v - z
  change r = max ‖Y‖ ‖Z‖ at hR
  have hY : ‖Y‖ ≤ r := by rw [hR]; exact le_max_left _ _
  have hZ : ‖Z‖ ≤ r := by rw [hR]; exact le_max_right _ _
  have hY₁ := hY.trans hr'.le
  have hZ₁ := hZ.trans hr'.le
  have h3 := IsUltrametricDist.norm_natCast_le_one L 3
  have hY₂ : ‖Y ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hY 2
  have hZ₂ : ‖Z ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have hy₂ : ‖y ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  have hy₃ : ‖y ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  have hz₂ : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hsmall : ‖Y * Z‖ ≤ r ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul hY hZ (norm_nonneg _) hr.le
  have ha : ‖dy y z‖ ≤ 1 := sum norm_one.le (times (times h3 hy₂) hz)
  have hb : ‖dz y z‖ ≤ 1 := sum hy₃ (times h3 hz₂)
  have hAlg :
      f u v - f y z - (dy y z * Y + dz y z * Z) =
        (3 * y * z + z * Y + 3 * y * Z + Y * Z) * Y ^ 2 +
        (3 * y ^ 2) * (Y * Z) + (3 * z + Z) * Z ^ 2 := by
    dsimp only [f, dy, dz, Y, Z]
    ring
  rw [hq, hp, sub_self, zero_sub] at hAlg
  have hLin : ‖dy y z * Y + dz y z * Z‖ ≤ r ^ 2 := by
    rw [← norm_neg, hAlg]
    exact sum (sum (times (sum (sum (sum (times (times h3 hy) hz) (times hz hY₁))
      (times (times h3 hy) hZ₁)) (times hY₁ hZ₁)) hY₂) (times (times h3 hy₂) hsmall))
      (times (sum (times h3 hz) hZ₁) hZ₂)
  rcases hsmooth with ha₁ | hb₁
  · obtain ⟨d, hd, hn, h₁, h₂⟩ := normalize_second hr hr'
      (hR.trans (max_comm _ _)) hb ha₁ (by simpa only [add_comm] using hLin)
    refine ⟨-d, neg_ne_zero.mpr hd, by rwa [norm_neg], ?_, ?_⟩
    · change ‖Y / (-d) - dz y z‖ < 1
      rw [div_neg, show -(Y / d) - dz y z = -(Y / d + dz y z) by ring, norm_neg]
      exact h₂
    · change ‖Z / (-d) + dy y z‖ < 1
      rw [div_neg, show -(Z / d) + dy y z = -(Z / d - dy y z) by ring, norm_neg]
      exact h₁
  · exact normalize_second hr hr' hR ha hb₁ hLin

end FctCubeSeven.Smooth.KleinJet

end
end

section

/-! The three degree-zero dyadic test points for the eighth curve
come from simple Hensel roots, with three distinct residue conditions. -/
namespace FctCubeSeven.C8.Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartX : Fin 3 → ℤ := ![0,2,1]
def chartY : Fin 3 → ℤ := ![2,-1,-3]
def chartZ : Fin 3 → ℤ := ![-1,-2,-3]
def stride : Fin 3 → ℤ := ![2,4,8]
def factor : Fin 3 → ℤ := ![8,8,64]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  2*x^4 - x^3*y - 12*x^2*y^2 + 3*x^2*z^2 - 5*x*y^3 - 6*x*y^2*z +
    2*x*z^3 - 2*y^4 + 6*y^3*z + 3*y^2*z^2 + 2*y*z^3

def cubic : Fin 3 → ℤ[X] := ![(C (-9 : ℤ) + C (9 : ℤ)*X^1 + C (4 : ℤ)*X^3),(C (10 : ℤ) + C (-27 : ℤ)*X^1 + C (6 : ℤ)*X^2 + C (16 : ℤ)*X^3),(C (14 : ℤ) + C (-63 : ℤ)*X^1 + C (66 : ℤ)*X^2 + C (-32 : ℤ)*X^3)]
def centre : Fin 3 → ℤ := ![856369897549,273269805894,947429874858]
private def shifted : Fin 3 → ℤ[X] := ![(C (2284779763309562975208328 : ℤ) + C (8800432817137017074488821 : ℤ)*X^1 + C (11299063920389608112652288 : ℤ)*X^2 + C (4835703278458516698824704 : ℤ)*X^3),(C (296958048847968154456732 : ℤ) + C (3584466567043812220354029 : ℤ)*X^1 + C (14422239796832685017530368 : ℤ)*X^2 + C (19342813113834066795298816 : ℤ)*X^3),(C (-24750921729642451692910000 : ℤ) + C (-86171843306125711146454551 : ℤ)*X^1 + C (-100004175735165661690724352 : ℤ)*X^2 + C (-38685626227668133590597632 : ℤ)*X^3)]
private def constant : Fin 3 → ℤ := ![2284779763309562975208328,296958048847968154456732,-24750921729642451692910000]
private def linear : Fin 3 → ℤ := ![8800432817137017074488821,3584466567043812220354029,-86171843306125711146454551]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (chartX i : R) (chartY i : R) ((chartZ i : R)+(stride i : R)*w)
      = (factor i : R)*(cubic i).aeval w := by
  fin_cases i <;>
    simp [curve,chartX,chartY,chartZ,stride,factor,cubic,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (cubic j).comp (C (centre j)+C ((2:ℤ)^40)*X)=C ((2:ℤ)^40)*shifted j := by
  fin_cases j <;> simp [cubic,shifted,centre,add_comp,mul_comp,pow_comp] <;> ring

private theorem atZero (j : Fin 3) : (shifted j).aeval (0:ℤ_[2])=(constant j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,constant,map_ofNat]

private theorem derivZero (j : Fin 3) :
    (shifted j).derivative.aeval (0:ℤ_[2])=(linear j:ℤ_[2]) := by
  fin_cases j <;> simp [shifted,linear,derivative_mul,derivative_pow,map_ofNat]

private theorem constant_even (j : Fin 3) : (2:ℤ)∣constant j := by
  fin_cases j <;> decide +kernel

private theorem linear_odd (j : Fin 3) : ¬ (2:ℤ)∣linear j := by
  fin_cases j <;> decide +kernel

theorem root_near (j : Fin 3) :
    ∃ w : ℤ_[2], (cubic j).aeval ((centre j:ℤ_[2])+2^40*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^40)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^40*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^40:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartZ i+stride i*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (chartX i : ℤ_[2]) (chartY i : ℤ_[2])
      ((seed i : ℤ_[2])+((stride i : ℤ_[2])*2^40)*w) = 0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hz : (seed i : ℤ_[2])+((stride i : ℤ_[2])*2^40)*w =
      (chartZ i:ℤ_[2])+(stride i:ℤ_[2])*((centre i:ℤ_[2])+2^40*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul]
    ring
  rw [hz,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C8.Dyadic

end

section

noncomputable section
namespace FctCubeSeven.Cyclic.Local
open Polynomial
variable {k : Type} [Field k] [IsAlgClosed k] (V : ValuationSubring k)

theorem root_mod (f : V[X]) (hf : f.Monic) (a c : V) (hd : f.derivative.eval a ≠ 0)
    (hm : c * f.derivative.eval a ∣ f.eval a) :
    ∃ x : V, f.eval x = 0 ∧ c ∣ a-x := by
  let φ : V →+* k := V.subtype
  have he (F : V[X]) (u : V) : (F.map φ).eval (φ u) = φ (F.eval u) := by
    rw [eval_map,eval₂_at_apply]
  have hd' : (f.map φ).derivative.eval (φ a) = φ (f.derivative.eval a) := by
    rw [derivative_map,he]
  obtain ⟨x,hx,hax⟩ := close_root V.valuation (f.map φ) (hf.map φ) (φ a)
    (V.valuation (φ c)) (by
      rw [hd']
      exact (V.valuation.pos_iff).2 (show φ (f.derivative.eval a) ≠ 0 from fun eq =>
        hd (Subtype.ext eq))) (by
      rw [hd',he,← map_mul,← map_mul,V.valuation_le_iff]
      obtain ⟨r,hr⟩ := hm
      refine ⟨r,?_⟩
      rw [hr,map_mul,mul_comm]; rfl)
  obtain ⟨r,hr⟩ := (V.valuation_le_iff _ _).mp hax
  have hx' : φ (a-c*r) = x := by
    rw [map_sub,map_mul,mul_comm,show φ r * φ c = φ a-x from hr,sub_sub_cancel]
  refine ⟨a-c*r,?_,r,by rw [sub_sub_cancel]⟩
  apply Subtype.ext
  change φ (f.eval (a-c*r)) = 0
  rw [← he,hx',hx]

end FctCubeSeven.Cyclic.Local

end
end
