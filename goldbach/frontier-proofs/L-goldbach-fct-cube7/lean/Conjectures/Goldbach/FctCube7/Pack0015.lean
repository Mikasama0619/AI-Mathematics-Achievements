import Conjectures.Goldbach.FctCube7.Pack0013
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.Goldbach.FctCube7.Pack0012
import Conjectures.Goldbach.FctCube7.Pack0014
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section

/-!
An explicit torsion pairing by walking along a signed sum of points.
The product of chords has prescribed divisor and prescribed values
after adjustment at infinity. The residual tangent ratio gives the
sign on two-torsion. This argument uses no Jacobian pairing theory.
-/

noncomputable section
namespace FctCubeSeven.KleinDiv.Fibre

open Cyclic Cyclic.Special WeierstrassCurve WeierstrassCurve.Affine Filter

variable {k L : Type} [Field k] [CharZero k] [DecidableEq k] [Field L]
  (ι : k →+* L) {x y : L}

private def Clear (P : (E k).Point) := P≠0 ∧ P≠T₀ k

omit [DecidableEq k] in
private theorem clear_of_inj (r : k → (E k).Point) (hr : Function.Injective r) :
    ∀ᶠ t in cofinite, Clear (r t) :=
  (hr.tendsto_cofinite.eventually (eventually_cofinite_ne 0)).and
    (hr.tendsto_cofinite.eventually (eventually_cofinite_ne (T₀ k)))

open Polynomial in
private theorem moving [IsAlgClosed k] :
    ∃ r : k → (E k).Point, Function.Injective r ∧
      ∀ᶠ t in cofinite, Clear ((2:ℕ) • r t) := by
  have hy (t : k) : ∃ y:k, y^2=t^3-35*t-98 :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide : 0<(2:ℕ))
  choose z hz using hy
  have hn (t:k) : (E k).Nonsingular t (z t) := by
    have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination hz t
  let r (t:k) := Point.some _ _ (hn t)
  refine ⟨r,fun a b h => (Point.some.inj h).1,?_⟩
  let p : k[X] := Polynomial.X^3-C 35*Polynomial.X-C 98
  let q : k[X] := (Polynomial.X-C 7)^2-C 112
  have hp : p≠0 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num [p] at h'
  have hq : q≠0 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num [q] at h'
  filter_upwards [eventually_eval_ne_zero_cofinite hp,
    eventually_eval_ne_zero_cofinite hq] with t h₁ h₂
  simp only [p,q,eval_sub,eval_mul,eval_C,eval_X,eval_pow] at h₁ h₂
  have h₃ : z t ≠ 0 := by
    intro h
    exact h₁ (by rw [←hz t,h,zero_pow two_ne_zero])
  have h₄ : torsionX ((2:ℕ) • r t) ≠ 0 := by
    rw [←radical_sq]
    exact pow_ne_zero _ (div_ne_zero h₂ (mul_ne_zero two_ne_zero h₃))
  constructor
  · intro h; exact h₄ (by rw [h,Point.zero_def,torsionX])
  · intro h; exact h₄ (by rw [h,T₀,torsionX,sub_self])

private def Path (x y : L) (R : (E k).Point) (D : List ((E k).Point × Bool)) : Prop :=
  Clear R ∧ Clear (R+signedSum D) ∧
  ∃ g:L, ∃ j:k, g≠0 ∧ j≠0 ∧
    (∀ V:ValuationSubring L, Base ι V →
      let δ := EDist V.valuation ι x y
      V.valuation g = δ R * mulAt δ D / (δ (R+signedSum D) * (δ 0)^weight D)) ∧
    ResidueAt ι x y 0 (g * (x/y)^weight D) 1 ∧
    ResidueAt ι x y (T₀ k) g j ∧
    j^2 = torsionX R * mulAt torsionX D / torsionX (R+signedSum D)

omit [DecidableEq k] [CharZero k] in
private theorem unit_at (x y : L) (P : (E k).Point) :
    ResidueAt ι x y P 1 1 := by
  intro V _ _
  rw [map_one,sub_self,map_zero]
  exact zero_lt_one

omit [DecidableEq k] [CharZero k] in
private theorem nonzero_param [IsAlgClosed k]
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a) : x/y≠0 := by
  obtain ⟨V,_,h⟩ := Special.pole ι hn
  apply div_ne_zero
  · exact (V.valuation.pos_iff).mp (zero_lt_one.trans h)
  · exact (V.valuation.pos_iff).mp
      ((zero_lt_one.trans h).trans ((sizes V.valuation he).2 h).2)

private theorem rz (he : y^2=x^3-35*x-98) {P R : (E k).Point}
    (h : Clear R) (hp : Clear P) (h' : Clear (R+P)) :
    ResidueAt ι x y 0 (chord ι x y R P * (x/y)) 1 := by
  intro V hV h0
  rw [map_one]
  exact at_zero V.valuation ι hV he h.1 hp.1 h'.1 h0

private theorem rt {P R : (E k).Point} (h : Clear R) (hp : Clear P)
    (h' : Clear (R+P)) :
    ResidueAt ι x y (T₀ k) (chord ι x y R P) (intercept R P) :=
  fun V hV hT => at_seven V.valuation ι hV h.1 hp.1 h'.1 h'.2 hT

private theorem intercept_ratio {P R : (E k).Point}
    (h : Clear R) (hp : Clear P) (h' : Clear (R+P)) :
    intercept R P ^ 2 = torsionX R * torsionX P / torsionX (R+P) :=
  (eq_div_iff (torsionX_ne h'.1 h'.2)).mpr (intercept_sq h.1 hp.1 h'.1 h'.2)

private theorem intercept_nz {P R : (E k).Point}
    (h : Clear R) (hp : Clear P) (h' : Clear (R+P)) : intercept R P≠0 :=
  intercept_ne h.1 hp.1 h'.1 h.2 hp.2 h'.2

private theorem next_sum {α : Type} [AddCommGroup α] (P:α) (b:Bool)
    (D : List (α × Bool)) : signedSum ((P,b)::D)=(if b then P else -P)+signedSum D :=
  by simp only [signedSum,List.map_cons,List.sum_cons]

private theorem next_weight {α : Type} (P:α) (b:Bool)
    (D : List (α × Bool)) : weight ((P,b)::D)=(if b then 1 else -1)+weight D :=
  by simp only [weight,List.map_cons,List.sum_cons]

private theorem next_mul {α Γ : Type} [CommGroupWithZero Γ] (δ:α→Γ) (P:α) (b:Bool)
    (D : List (α × Bool)) :
    mulAt δ ((P,b)::D)=(if b then δ P else (δ P)⁻¹)*mulAt δ D :=
  by simp only [mulAt,List.map_cons,List.prod_cons]

private theorem proceed [IsAlgClosed k]
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a)
    {R P : (E k).Point} (hr : Clear R) (hp : Clear P)
    {D : List ((E k).Point × Bool)} (h : Path ι x y (R+P) D) :
    Path ι x y R ((P,true)::D) := by
  obtain ⟨h₁,h₂,g,j,hg,hj,hv,ha,hb,hc⟩ := h
  simp only [Path,next_sum,next_mul,next_weight,↓reduceIte,←add_assoc]
  refine ⟨hr,h₂,chord ι x y R P*g,intercept R P*j,
    mul_ne_zero (chord_ne ι he hn R P) hg,mul_ne_zero (intercept_nz hr hp h₁) hj,
    ?_,?_,?_,?_⟩
  · intro V hV
    have hδ := edist_ne ι V.valuation he hn
    rw [V.valuation.map_mul,chord_div V.valuation ι hV he hn,hv V hV,zpow_add₀ (hδ 0),zpow_one]
    field_simp [hδ]
  · rw [zpow_add₀ (nonzero_param ι he hn),zpow_one,mul_mul_mul_comm]
    simpa only [mul_one] using (rz ι he hr hp h₁).mul ha
  · exact (rt ι hr hp h₁).mul hb
  · rw [mul_pow,hc,intercept_ratio hr hp h₁]
    field_simp [torsionX_ne h₁.1 h₁.2,torsionX_ne h₂.1 h₂.2]

private theorem retreat [IsAlgClosed k]
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a)
    {R P : (E k).Point} (hr : Clear R) (hp : Clear P)
    {D : List ((E k).Point × Bool)} (h : Path ι x y (R-P) D) :
    Path ι x y R ((P,false)::D) := by
  obtain ⟨h₁,h₂,g,j,hg,hj,hv,ha,hb,hc⟩ := h
  have h₃ : Clear (R-P+P) := by rwa [sub_add_cancel]
  have hi := intercept_nz h₁ hp h₃
  have hm : R+(-P+signedSum D)=R-P+signedSum D := by rw [←add_assoc,sub_eq_add_neg]
  simp only [Path,next_sum,next_mul,next_weight,Bool.false_eq_true,↓reduceIte,hm]
  refine ⟨hr,h₂,(chord ι x y (R-P) P)⁻¹*g,(intercept (R-P) P)⁻¹*j,
    mul_ne_zero (inv_ne_zero (chord_ne ι he hn (R-P) P)) hg,
    mul_ne_zero (inv_ne_zero hi) hj,?_,?_,?_,?_⟩
  · intro V hV
    have hδ := edist_ne ι V.valuation he hn
    rw [V.valuation.map_mul,V.valuation.map_inv,chord_div V.valuation ι hV he hn,
      hv V hV,sub_add_cancel,zpow_add₀ (hδ 0),zpow_neg,zpow_one]
    field_simp [hδ]
  · rw [zpow_add₀ (nonzero_param ι he hn),zpow_neg,zpow_one,mul_mul_mul_comm,←mul_inv]
    simpa only [inv_one,mul_one] using ((rz ι he h₁ hp h₃).inv one_ne_zero).mul ha
  · exact ((rt ι h₁ hp h₃).inv hi).mul hb
  · rw [mul_pow,hc,inv_pow,intercept_ratio h₁ hp h₃,sub_add_cancel]
    field_simp [torsionX_ne h₁.1 h₁.2,torsionX_ne h₂.1 h₂.2,
      torsionX_ne hr.1 hr.2,torsionX_ne hp.1 hp.2]

private theorem walk [IsAlgClosed k]
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a)
    (D : List ((E k).Point × Bool)) (hD : ∀ p∈D, Clear p.1)
    (r : k → (E k).Point) (hr : Function.Injective r) :
    ∀ᶠ t in cofinite, Path ι x y (r t) D := by
  induction D generalizing r with
  | nil =>
    filter_upwards [clear_of_inj r hr] with t ht
    simp only [Path,signedSum,mulAt,weight,List.map_nil,List.sum_nil,List.prod_nil,add_zero,
      zpow_zero,mul_one]
    refine ⟨ht,ht,1,1,one_ne_zero,one_ne_zero,?_,unit_at ι x y _,unit_at ι x y _,?_⟩
    · intro V _
      rw [V.valuation.map_one,div_self (edist_ne ι V.valuation he hn _)]
    · rw [one_pow,div_self (torsionX_ne ht.1 ht.2)]
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    have hp : Clear P := hD _ List.mem_cons_self
    have hh : ∀ p∈D, Clear p.1 := fun p h => hD p (List.mem_cons_of_mem _ h)
    cases b with
    | true =>
      have hf : Function.Injective (fun t => r t + P) :=
        fun _ _ ht => hr (add_right_cancel ht)
      filter_upwards [clear_of_inj r hr,ih hh _ hf] with t ht hs
      exact proceed ι he hn ht hp hs
    | false =>
      have hf : Function.Injective (fun t => r t - P) :=
        by
        intro a b h
        apply hr
        simpa only [sub_add_cancel] using congrArg (·+P) h
      filter_upwards [clear_of_inj r hr,ih hh _ hf] with t ht hs
      exact retreat ι he hn ht hp hs

private theorem tangent [IsAlgClosed k] (he : y^2=x^3-35*x-98)
    {R S : (E k).Point} (hr:Clear R) (hs:Clear S) (h : R+R=S+S)
    (hn:Clear (R+R)) (hd : ∀ a, x≠ι a) :
    ResidueAt ι x y 0 (chord ι x y S S / chord ι x y R R) 1 ∧
    ResidueAt ι x y (T₀ k) (chord ι x y S S / chord ι x y R R)
      (intercept S S / intercept R R) := by
  have h' : Clear (S+S) := h ▸ hn
  have hz := (rz ι he hs hs h').mul ((rz ι he hr hr hn).inv one_ne_zero)
  have hu := (rt ι (x:=x) (y:=y) hs hs h').mul ((rt ι hr hr hn).inv (intercept_nz hr hr hn))
  have hx := nonzero_param ι he hd
  rw [←div_eq_mul_inv,mul_div_mul_right _ _ hx,inv_one,mul_one] at hz
  rw [←div_eq_mul_inv,←div_eq_mul_inv] at hu
  exact ⟨hz,hu⟩

set_option maxHeartbeats 900000 in
theorem specialization [IsAlgClosed k]
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a)
    (D : List ((E k).Point × Bool)) (hd : weight D=0)
    (hD : ∀ p∈D, p.1≠0 ∧ p.1≠T₀ k) (ht : (2:ℕ) • signedSum D=0)
    {g:L} {a b:k} (hv : ∀ V:ValuationSubring L, Base ι V →
      V.valuation g = (mulAt (EDist V.valuation ι x y) D)^2)
    (h₀ : ResidueAt ι x y 0 g a) (h₇ : ResidueAt ι x y (T₀ k) g b) :
    b = a * character (signedSum D) * mulAt torsionX D := by
  obtain ⟨r,hr,htw⟩ := moving (k:=k)
  obtain ⟨t,h₂,hR,hS,f,j,hf,hj,hv',ha,hb,hc⟩ :=
    (htw.and (walk ι he hn D hD r hr)).exists
  let R := r t
  let S := R+signedSum D
  have heq : R+R=S+S := by
    have hh : (2:ℕ) • R=(2:ℕ) • S := by unfold S; rw [smul_add,ht,add_zero]
    simpa only [two_smul] using hh
  have hdR : Clear (R+R) := by simpa only [two_smul,R] using h₂
  rw [hd,zpow_zero,mul_one] at ha
  have hcR := chord_ne ι he hn R R
  have hcS := chord_ne ι he hn S S
  have hnR : intercept R R≠0 := intercept_nz hR hR hdR
  let H := f^2 * (chord ι x y S S / chord ι x y R R)
  have hH : H≠0 := mul_ne_zero (pow_ne_zero _ hf) (div_ne_zero hcS hcR)
  have hval (V:ValuationSubring L) (hV:Base ι V) : V.valuation g=V.valuation H := by
    have hδ := edist_ne ι V.valuation he hn
    have hvf := hv' V hV
    dsimp only at hvf
    rw [hd,zpow_zero,mul_one] at hvf
    rw [hv V hV]
    unfold H
    rw [V.valuation.map_mul,V.valuation.map_pow,hvf,V.valuation.map_div,
      chord_div V.valuation ι hV he hn,chord_div V.valuation ι hV he hn,←heq]
    change _ = (EDist V.valuation ι x y R * _ / EDist V.valuation ι x y S)^2 * _
    field_simp [hδ]
  obtain ⟨hm,hn'⟩ := tangent ι he hR hS heq hdR hn
  have hz : ResidueAt ι x y 0 H 1 := by
    simpa only [H,pow_two,mul_one] using (ha.mul ha).mul hm
  have ht' : ResidueAt ι x y (T₀ k) H (j^2 * (intercept S S / intercept R R)) := by
    simpa only [H,pow_two] using (hb.mul hb).mul hn'
  have hi : j^2 * (intercept S S / intercept R R)
      = character (signedSum D) * mulAt torsionX D := by
    have hs : torsionX S ≠ 0 := torsionX_ne hS.1 hS.2
    have hs' : torsionX R ≠ 0 := torsionX_ne hR.1 hR.2
    have hr' : intercept S S * torsionX R =
        character (signedSum D) * torsionX S * intercept R R :=
      residual ht h₂.1 h₂.2
    have hj' : j^2=torsionX R * mulAt torsionX D / torsionX S := hc
    rw [hj']
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero hs hnR)]
    linear_combination mulAt torsionX D * hr'
  have h := Special.ratio he hn hH hval h₀ h₇ hz ht'
  rwa [mul_one,hi,←mul_assoc] at h

end FctCubeSeven.KleinDiv.Fibre

/-!
Projection of a signed degree zero relation and its special values.
The norm uses all three points of the cyclic orbit, whether or not
the given point is fixed. No hypothesis on a Jacobian is required.
-/
namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L]
  {ι : k →+* L} {A B : Mat k} {u : Vec L} {P : Vec k} {g : Vec L → L}

abbrev Divisor (k : Type) := List (Vec k × Bool)

def valid (D : Divisor k) : Prop := ∀ p ∈ D, Clean p.1 ∧ p.1≠0

def divImage [CharZero k] (A : Mat k) (D : Divisor k) : List ((E k).Point × Bool) :=
  D.map (fun p => (value (A *ᵥ p.1),p.2))

def curveDiv (ι : k →+* L) (g : Vec L → L) (D : Divisor k) (n : ℕ) : Prop :=
  ∀ V : ValuationSubring L, Base ι V → ∀ w : Vec L, Clean w → Moves ι w →
    V.valuation (g w) = (mulAt (KDist V.valuation ι w) D)^n

def normOf (ι : k →+* L) (B : Mat k) (g : Vec L → L) (u : Vec L) :=
  orbitProd (fun w => g (B.map ι *ᵥ w)) u

theorem weight_image [CharZero k] (A : Mat k) (D : Divisor k) : weight (divImage A D)=weight D := by
  simp only [weight,divImage,List.map_map,Function.comp_def]

theorem valid_cons {p : Vec k × Bool} {D : Divisor k} :
    valid (p::D) ↔ (Clean p.1 ∧ p.1≠0) ∧ valid D := by
  simp only [valid,List.forall_mem_cons]

section
variable {T Γ : Type} [CommGroupWithZero Γ]

private theorem mult_cons (f : T → Γ) (P : T) (b : Bool) (D : List (T × Bool)) :
    mulAt f ((P,b)::D) = (if b then f P else (f P)⁻¹) * mulAt f D := by
  simp only [mulAt,List.map_cons,List.prod_cons]

private theorem triple (a b c : T → Γ) (D : List (T × Bool)) :
    mulAt a D * mulAt b D * mulAt c D = mulAt (fun P => a P*b P*c P) D := by
  induction D with
  | nil => simp [mulAt]
  | cons p D ih =>
    obtain ⟨P,e⟩ := p
    simp only [mult_cons]
    rw [← ih]
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_inv] <;> ac_rfl

theorem mulAt_image [CharZero k] (A : Mat k) (D : Divisor k) (f : (E k).Point → Γ) :
    mulAt f (divImage A D) = mulAt (fun P => f (value (A *ᵥ P))) D := by
  simp only [mulAt,divImage,List.map_map,Function.comp_def]

theorem mulAt_equal (D : List (T × Bool)) (f h : T → Γ)
    (he : ∀ p ∈ D, f p.1 = h p.1) : mulAt f D = mulAt h D := by
  unfold mulAt
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [he p hp]
end

variable [CharZero k] [CharZero L]
  {D : Divisor k} {n : ℕ} {a b c : k}

theorem norm_div (h : Transport ι A B) (hu : Clean u) (hn : Moves ι u)
    (hd : valid D) (hg : curveDiv ι g D n)
    (V : ValuationSubring L) (hv : Base ι V) :
    V.valuation (normOf ι B g u) =
      (mulAt (EDist V.valuation ι (xc u) (yc u)) (divImage A D))^n := by
  have hc {w : Vec L} (hw : Clean w) (hm : Moves ι w) :=
    hg V hv _ (h.source w hw) (h.maps hm)
  rw [normOf,orbitProd,V.valuation.map_mul,V.valuation.map_mul,
    hc hu hn,hc (clean_rot hu) hn.rotate,hc (clean_rot (clean_rot hu)) hn.rotate.rotate,
    ← mul_pow,← mul_pow,triple,mulAt_image]
  exact congrArg (fun t => t^n) (mulAt_equal D _ _ (fun p hp =>
    move_one V.valuation hv h hu hn (hd p hp).1 (hd p hp).2))

theorem norm_regular (h : Transport ι A B) (hu : Clean u) (hn : Moves ι u)
    (hp : Clean P) (hP : P≠0)
    (ha : RegularAt ι g (B *ᵥ P) a) (hb : RegularAt ι g (B *ᵥ rot P) b)
    (hc : RegularAt ι g (B *ᵥ rot (rot P)) c) :
    ResidueAt ι (xc u) (yc u) (value P) (normOf ι B g u) (a*b*c) :=
  residue_norm hu hn hp hP (RegularAt.pull h ha) (RegularAt.pull h hb) (RegularAt.pull h hc)

open TripleTrace Octic.Flex
def dpair (ζ : k) (i l : Idx) (D : Divisor k) :=
  mulAt torsionX (divImage (mat ζ (code i l)) D)


end
end FctCubeSeven.Cyclic.Special

/-!
An explicit calculation of the two-torsion character by the values
of a function on a pair of flex triangles. The norm carries the
divisor and both special values along the ramified cubic quotient.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm KleinDiv.Fibre TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L]

def Corner (P : Vec k) : Prop :=
  Clean P ∧ P≠0 ∧ phi6 (P 0) (P 1) (P 2)=0

def marked (ι : k →+* L) (g : Vec L → L) (f : Vec k → k) : Prop :=
  ∀ P, Corner P → RegularAt ι g P (f P)

theorem axis_corner : Corner (axis k) := by
  refine ⟨?_,?_,?_⟩
  · simp [Clean,axis,klein]
  · intro h
    have h0 := congrFun h 0
    simp [axis] at h0
  simp [axis,phi6]

theorem Corner.cycle {P : Vec k} (h : Corner P) : Corner (rot P) := by
  refine ⟨clean_rot h.1,rot_ne h.2.1,?_⟩
  have hs := h.2.2
  change phi6 (P 1) (P 2) (P 0)=0
  unfold phi6 at *
  linear_combination hs

theorem Corner.inverse {P : Vec k} {ζ : k} {A : Mat k} {σ : Idx → Idx}
    (h : Corner P) (hc : CompanionCompatible ζ A σ) : Corner (A⁻¹ *ᵥ P) := by
  have he : A *ᵥ (A⁻¹ *ᵥ P)=P := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hc.unit),one_mulVec]
  have h1 := hc.quartic (A⁻¹ *ᵥ P)
  have h2 := hc.six (A⁻¹ *ᵥ P)
  rw [he] at h1 h2
  refine ⟨h1.symm.trans h.1,?_,h2.symm.trans h.2.2⟩
  intro hz
  apply h.2.1
  rw [hz,mulVec_zero] at he
  exact he.symm

variable [CharZero k] [CharZero L] {ι : k →+* L} {ζ j : k}
  {v : Vec k} {u : Vec L} {f : Vec k → k} {g : Vec L → L}

private theorem take_corner (hz : IsPrimitiveRoot ζ 7)
    (hu : Clean u) (hn : Moves ι u) (hm : marked ι g f) (w : Word)
    (P : Vec k) (hp : Corner P) :
    ResidueAt ι (xc u) (yc u) (value P) (normOf ι (mat ζ w)⁻¹ g u)
      (orbitProd (fun p => f ((mat ζ w)⁻¹ *ᵥ p)) P) :=
  norm_regular (word_transport ι hz w) hu hn hp.1 hp.2.1
    (hm _ (hp.inverse (compatible hz w))) (hm _ (hp.cycle.inverse (compatible hz w)))
    (hm _ (hp.cycle.cycle.inverse (compatible hz w)))

theorem at_first (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hu : Clean u) (hn : Moves ι u) (hf : invariant f) (hm : marked ι g f) (w : Word) :
    ResidueAt ι (xc u) (yc u) 0 (normOf ι (mat ζ w)⁻¹ g u) (eAt ζ f (act w none)) := by
  have h0 : value (axis k)=0 := by
    rw [value_eq axis_corner.1,image_infty axis_corner.1 (by simp [axis])]
  rw [← triangle_eq hz hv hf w,← h0]
  exact take_corner hz hu hn hm w _ axis_corner

omit [CharZero k] in
private theorem flip_rot (t : k) (p : Vec k) :
    reflectionM t *ᵥ rot p=rot (rot (reflectionM t *ᵥ p)) := by
  rw [reflectionM,smul_mulVec,smul_mulVec,raw_vec,raw_vec]
  funext i
  fin_cases i <;> rfl

private theorem inv_rot (hz : IsPrimitiveRoot ζ 7) (p : Vec k) :
    rot ((gen ζ .s)⁻¹ *ᵥ p)=(gen ζ .s)⁻¹ *ᵥ rot (rot p) := by
  have h : IsUnit (gen ζ .s) := (compatible_reverse ζ hz).unit
  have he := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  apply mulVec_injective_iff_isUnit.mpr h
  rw [gen,flip_rot]
  simp only [gen] at he
  rw [mulVec_mulVec,mulVec_mulVec,he,one_mulVec,one_mulVec]

theorem at_second (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hu : Clean u) (hn : Moves ι u) (hf : invariant f) (hm : marked ι g f) (w : Word) :
    ResidueAt ι (xc u) (yc u) (T₀ k) (normOf ι (mat ζ w)⁻¹ g u)
      (eAt ζ f (act w (some 0))) := by
  let P := (gen ζ .s)⁻¹ *ᵥ axis k
  have hS := compatible_reverse ζ hz
  have hp : Corner P := axis_corner.inverse hS
  have he : gen ζ .s *ᵥ P=axis k := by
    unfold P
    rw [gen,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.unit),
      one_mulVec]
  have h0 : value (axis k)=0 := by
    rw [value_eq axis_corner.1,image_infty axis_corner.1 (by simp [axis])]
  have hr : value (gen ζ .s *ᵥ P)=T₀ k-value P :=
    reflect hp.1 hp.2.1 _ (row_parameter ζ hz.pow_eq_one (hz.ne_one (by decide)))
  rw [he,h0] at hr
  have ht := take_corner hz hu hn hm w P hp
  rw [(sub_eq_zero.mp hr.symm).symm] at ht
  have hx : eAt ζ f (act w (some 0)) =
      orbitProd (fun p => f ((mat ζ w)⁻¹ *ᵥ p)) P := by
    change eAt ζ f (act (.s::w) none)=_
    rw [← triangle_eq hz hv hf (.s::w)]
    simp only [triangle,orbitProd,P,mat,Matrix.mul_inv_rev,←mulVec_mulVec,inv_rot hz,rot3]
    ac_rfl
  rwa [hx]

variable [IsAlgClosed k]

theorem pair_character (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hu : Clean u) (hn : Moves ι u) (hf : invariant f) (hm : marked ι g f)
    (i l : Idx) (hi : i≠l) (D : Divisor k) (hd : valid D) (hw : weight D=0)
    (he : ∀ p∈divImage (mat ζ (code i l)) D, p.1≠0 ∧ p.1≠T₀ k)
    (ht : (2:ℕ) • signedSum (divImage (mat ζ (code i l)) D)=0)
    (hg : curveDiv ι g D 2) :
    eAt ζ f l = eAt ζ f i * character (signedSum (divImage (mat ζ (code i l)) D)) *
      dpair ζ i l D := by
  have h0 := at_first hz hv hu hn hf hm (code i l)
  have h1 := at_second hz hv hu hn hf hm (code i l)
  rw [(Family.index _ _ hi).1] at h0
  rw [(Family.index _ _ hi).2] at h1
  exact specialization ι (equation hu (hn.finite hu)) (hn.outside hu) _
    ((weight_image _ _).trans hw) he ht (norm_div (word_transport ι hz _) hu hn hd hg) h0 h1

end
end FctCubeSeven.Cyclic.Special

/-!
The precise equation of the projected flex set. It is a section
with a pole of order seven on the elliptic quotient. In particular
a moving chord may avoid all projected flexes and their negatives.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Octic Octic.Flex WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped Classical
noncomputable section

variable {k : Type} [Field k]

def cut (x y : k) := -7*x^3+7*x^2+147*x+1029+(x^2+14*x-35)*y

def sectionE : (E k).Point → k
  | .zero => 0
  | .some x y _ => cut x y

def Sharp (P : (E k).Point) := sectionE P ≠ 0

theorem Sharp.finite {P : (E k).Point} (hp : Sharp P) : P≠0 := by
  intro he
  exact hp (by rw [he,Point.zero_def,sectionE])

variable [CharZero k]

theorem Sharp.seven {P : (E k).Point} (hp : Sharp P) : P≠T₀ k := by
  intro he
  exact hp (by rw [he,T₀,sectionE];norm_num [cut])

set_option maxHeartbeats 2000000 in
omit [CharZero k] in
private theorem section_formula {x y z : k} (hf : klein x y z=0) (hn : x*y*z≠0) :
    (x*y*z)^2*cut (X x y z) (Y x y z) + 128*phi6 x y z=0 := by
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  obtain ⟨⟨hx,hy⟩,hz⟩ := (show (x≠0 ∧ y≠0) ∧ z≠0 by simpa only [mul_ne_zero_iff] using hn)
  unfold cut X Y W U V phi6
  field_simp
  unfold klein at hf
  linear_combination 128*(2*x^3*y^2+x^3*y*z+x^3*z^2+x^2*y^3+x^2*y^2*z+
    x^2*y*z^2+2*x^2*z^3+x*y^3*z+x*y^2*z^2+x*y*z^3+2*y^3*z^2+y^2*z^3)*hf

theorem sharp_iff {P : Vec k} (hp : Clean P) :
    Sharp (value P) ↔ phi6 (P 0) (P 1) (P 2)≠0 := by
  rw [value_eq hp]
  by_cases hn : P 0*P 1*P 2=0
  · rw [image_infty hp hn]
    exact iff_of_false (fun h => h.finite rfl) (fun h => no_zero _ _ _ hp h hn)
  rw [image_finite hp hn,Sharp,sectionE]
  have he := section_formula hp hn
  constructor
  · intro hh hz
    rw [hz,mul_zero,add_zero] at he
    exact mul_ne_zero (pow_ne_zero _ hn) hh he
  intro hh hz
  rw [hz,mul_zero,zero_add] at he
  exact mul_ne_zero (by norm_num) hh he

private theorem same_x {x y z : k} (h : cut x y=0) (h' : cut x z=0) : y=z := by
  have hh : x^2+14*x-35 ≠ 0 := by
    intro hx
    have hs : (25088:k)=0 := by
      unfold cut at h
      linear_combination (x+17)*h + (7*(x^2+2*x-31)-(x+17)*y)*hx
    norm_num at hs
  apply mul_left_cancel₀ hh
  unfold cut at *
  linear_combination h-h'

open Polynomial in
theorem cofinite_sharp : ∀ᶠ P : (E k).Point in cofinite, Sharp P := by
  let S : Set (E k).Point := {P | sectionE P=0 ∧ P≠0}
  let p : Polynomial k := (-(7:Polynomial k)*Polynomial.X^3+7*Polynomial.X^2+
    147*Polynomial.X+1029)^2 -
    (Polynomial.X^2+14*Polynomial.X-35)^2*(Polynomial.X^3-35*Polynomial.X-98)
  have hn : p≠0 := by
    intro he
    have hv := congrArg (Polynomial.eval 0) he
    norm_num [p] at hv
  let u (P : (E k).Point) := torsionX P+7
  have hg : (u '' S).Finite := by
    apply (finite_setOfPred_isRoot hn).subset
    rintro _ ⟨Q,⟨h,hq⟩,rfl⟩
    cases Q with
    | zero => exact (hq rfl).elim
    | some x y hy =>
      have he : y^2=x^3-35*x-98 := by
        have h' := (equation_iff x y).mp hy.1
        dsimp only [E] at h'
        linear_combination h'
      rw [sectionE] at h
      simp only [Set.mem_ofPred_eq,u,torsionX,sub_add_cancel,IsRoot,p,eval_sub,eval_add,eval_mul,eval_pow,
        eval_neg,eval_ofNat,eval_X]
      unfold cut at h
      linear_combination (-7*x^3+7*x^2+147*x+1029-(x^2+14*x-35)*y)*h +
        (x^2+14*x-35)^2*he
  have hs : S.Finite := by
    refine Set.Finite.of_finite_image hg ?_
    rintro Q ⟨hq,hq'⟩ R ⟨hr,hr'⟩ he
    cases Q with
    | zero => exact (hq' rfl).elim
    | some x y hy =>
      cases R with
      | zero => exact (hr' rfl).elim
      | some a b hb =>
        simp only [u,torsionX,sub_add_cancel] at he
        subst a
        rw [Point.some.injEq]
        exact ⟨rfl,same_x hq hr⟩
  filter_upwards [hs.compl_mem_cofinite,eventually_cofinite_ne 0] with P hp hp'
  exact fun h => hp ⟨h,hp'⟩

def Fresh (P : (E k).Point) := Sharp P ∧ Sharp (-P)

theorem cofinite_fresh :
    ∀ᶠ P : (E k).Point in cofinite, Fresh P :=
  cofinite_sharp.and (neg_injective.tendsto_cofinite.eventually cofinite_sharp)

omit [CharZero k] in
theorem fresh_x {x y t : k} (h : (E k).Nonsingular x y) (h' : (E k).Nonsingular x t)
    (hf : Fresh (Point.some _ _ h)) (hz : sectionE (Point.some _ _ h')=0) : False := by
  have he : t=y ∨ t= -y := by
    have he₁ := (equation_iff x y).mp h.1
    have he₂ := (equation_iff x t).mp h'.1
    dsimp only [E] at he₁ he₂
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination he₂-he₁)
  rcases he with rfl|he
  · exact hf.1 hz
  apply hf.2
  rw [Point.neg_some,sectionE]
  rw [sectionE,he] at hz
  simpa [E,negY] using hz

end
end FctCubeSeven.Cyclic.Special

/-!
Each chord of a moving path is regular and nonzero at the
projected flexes. At infinity the chosen normalization is X/Y.
In the finite charts the denominator avoids all flexes, and the
numerator is checked with the exact cubic intersection formula.
-/

namespace FctCubeSeven.Cyclic.Special
open KleinDiv.Fibre WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [DecidableEq k] [Field L]

def lineValue (R P : (E k).Point) : (E k).Point → k
  | .zero => 1
  | .some x y _ => chord (RingHom.id k) x y R P

def parameter (Q : (E k).Point) (x y : L) : L := if Q=0 then x/y else 1

private theorem slanted {a b c d : k} {ha : (E k).Nonsingular a b}
    {hc : (E k).Nonsingular c d}
    (h : Point.some _ _ ha + Point.some _ _ hc ≠ 0) :
    ¬(a=c ∧ b=(E k).negY c d) :=
  fun e => h (Point.add_of_Y_eq e.1 e.2)

variable [CharZero k] {R P Q : (E k).Point}

def SpecialPoint (Z Q : (E k).Point) : Prop := sectionE Q=0 ∨ Q=Z

def Suitable (Z Q : (E k).Point) : Prop := ¬SpecialPoint Z Q

omit [CharZero k] [DecidableEq k] in
theorem Suitable.finite {Z Q : (E k).Point} (h : Suitable Z Q) : Q≠0 := by
  intro hh
  exact h (Or.inl (by rw [hh,Point.zero_def,sectionE]))

def OpenAt (Z Q : (E k).Point) := Suitable Z Q ∧ Suitable Z (-Q)

omit [DecidableEq k] in
theorem cofinite_open (Z : (E k).Point) :
    ∀ᶠ Q : (E k).Point in Filter.cofinite, OpenAt Z Q := by
  have h : ∀ᶠ Q : (E k).Point in Filter.cofinite, Suitable Z Q := by
    filter_upwards [cofinite_sharp,Filter.eventually_cofinite_ne Z] with Q h₁ h₂
    exact fun he => he.elim h₁ h₂
  exact h.and (neg_injective.tendsto_cofinite.eventually h)

variable {Z : (E k).Point}

omit [DecidableEq k] [CharZero k] in
private theorem avoid {a b x y : k} {ha : (E k).Nonsingular a b}
    {hx : (E k).Nonsingular x y} (h : OpenAt Z (Point.some _ _ ha))
    (hq : SpecialPoint Z (Point.some _ _ hx)) : x-a≠0 := by
  intro hh
  have he := sub_eq_zero.mp hh
  subst x
  have hty : y=b ∨ y= -b := by
    have he₁ := (equation_iff a b).mp ha.1
    have he₂ := (equation_iff a y).mp hx.1
    dsimp only [E] at he₁ he₂
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination he₂-he₁)
  rcases hty with rfl|hy
  · exact h.1 hq
  apply h.2
  have he : -(Point.some _ _ ha) = Point.some _ _ hx := by
    rw [Point.neg_some,Point.some.injEq]
    exact ⟨rfl,by simp [negY,E,hy]⟩
  rwa [he]

theorem lineValue_ne (hr : OpenAt Z R) (hp : Suitable Z P) (hs : OpenAt Z (R+P)) (hq : SpecialPoint Z Q) :
    lineValue R P Q ≠ 0 := by
  cases Q with
  | zero => exact one_ne_zero
  | some x y hx =>
    cases R with
    | zero => exact (hr.1.finite rfl).elim
    | some a b ha =>
      cases P with
      | zero => exact (hp.finite rfl).elim
      | some c d hc =>
        have hj := slanted hs.1.finite
        rw [Point.add_some hj] at hs
        have hn := avoid hr hq
        have hd := avoid hs hq
        rw [lineValue,chord,ite_eq_right hj]
        apply div_ne_zero _ hd
        intro he
        change y-((E k).slope a c b d*(x-a)+b)=0 at he
        have hw := sub_eq_zero.mp he
        have hh := congrArg (Polynomial.eval x) (addPolynomial_slope ha.1 hc.1 hj)
        simp only [addPolynomial,polynomial,linePolynomial,eval_sub,eval_add,eval_pow,eval_C,
          eval_mul,eval_X,eval_neg,← hw] at hh
        rw [add_mul,←add_assoc,(equation_iff x y).mp hx.1,sub_self,eq_comm,neg_eq_zero,mul_eq_zero,
          mul_eq_zero,or_iff_left hd,or_iff_right hn,sub_eq_zero] at hh
        subst c
        have hy : y=d := by
          rw [hw,slope_of_X_ne (sub_ne_zero.mp hn).symm]
          field_simp [sub_ne_zero.mpr (sub_ne_zero.mp hn).symm]
          ring
        subst d
        exact hp hq

omit [CharZero k] in
theorem lineValue_near (ι : k →+* L) (V : ValuationSubring L) (hv : Base ι V)
    {x y : L} (he : y^2=x^3-35*x-98)
    (hr : OpenAt Z R) (hp : Suitable Z P) (hs : OpenAt Z (R+P)) (hq : SpecialPoint Z Q)
    (hδ : EDist V.valuation ι x y Q<1) :
    Near ι V (chord ι x y R P * parameter Q x y) (lineValue R P Q) := by
  cases Q with
  | zero =>
    rw [← Point.zero_def,parameter,ite_eq_left rfl,Point.zero_def,lineValue,Near,map_one]
    exact at_zero V.valuation ι hv he hr.1.finite hp.finite hs.1.finite hδ
  | some u v hu =>
    rw [KleinDiv.Fibre.EDist] at hδ
    split at hδ
    case isFalse => exact (lt_irrefl _ hδ).elim
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hδ
    have hX : Near ι V x u := h₁
    have hY : Near ι V y v := h₂
    cases R with
    | zero => exact (hr.1.finite rfl).elim
    | some a b ha =>
      cases P with
      | zero => exact (hp.finite rfl).elim
      | some c d hc =>
        have hj := slanted hs.1.finite
        rw [Point.add_some hj] at hs
        have hd := avoid hs hq
        have hno : Point.some _ _ hu ≠ 0 := by rw [Point.zero_def]; intro h; contradiction
        rw [lineValue,parameter,ite_eq_right hno,mul_one,chord,chord,
          ite_eq_right hj,ite_eq_right hj,div_eq_mul_inv,div_eq_mul_inv]
        exact (hY.sub (((Near.fixed ι V _).mul (hX.sub (Near.fixed ι V a)) hv).add
          (Near.fixed ι V b))).mul ((hX.sub (Near.fixed ι V _)).inv hv hd) hv

end
end FctCubeSeven.Cyclic.Special

/-!
The moving-chord construction used to pull principal relations back
to the Klein curve. A single path has well-defined evaluations on
every projected flex, uniformly in the embedding of the base field.
-/

namespace FctCubeSeven.Cyclic.Special
open KleinDiv.Fibre WeierstrassCurve WeierstrassCurve.Affine Filter
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] [CharZero k]
  (L : Type) [Field L]

abbrev Lines (k L : Type) [Field k] [Field L] := (k →+* L) → L → L → L

def Route (Z R : (E k).Point) (D : List ((E k).Point × Bool)) : Prop :=
  OpenAt Z R ∧ OpenAt Z (R+signedSum D) ∧
  ∃ g : Lines k L, ∃ f : (E k).Point → k,
    (∀ Q, SpecialPoint Z Q → f Q≠0) ∧
    ∀ (ι : k →+* L) (x y : L), y^2=x^3-35*x-98 → (∀ a, x≠ι a) →
      g ι x y ≠ 0 ∧
      ∀ V : ValuationSubring L, Base ι V →
        let δ := EDist V.valuation ι x y
        V.valuation (g ι x y) =
          δ R * mulAt δ D / (δ (R+signedSum D) * (δ 0)^weight D) ∧
        ∀ Q, SpecialPoint Z Q → δ Q<1 →
          Near ι V (g ι x y * (parameter Q x y)^weight D) (f Q)

variable {L} {Z R P : (E k).Point} {D : List ((E k).Point × Bool)}

omit [CharZero k] in
private theorem param_ne [IsAlgClosed k] (ι : k →+* L) {x y : L}
    (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a) (Q : (E k).Point) :
    parameter Q x y ≠ 0 := by
  unfold parameter
  split
  · obtain ⟨V,_,h⟩ := Special.pole ι hn
    exact div_ne_zero ((V.valuation.pos_iff).mp (zero_lt_one.trans h))
      ((V.valuation.pos_iff).mp ((zero_lt_one.trans h).trans ((sizes V.valuation he).2 h).2))
  exact one_ne_zero

omit [CharZero k] in
private theorem sum_head (P : (E k).Point) (b : Bool) (D : List ((E k).Point × Bool)) :
    signedSum ((P,b)::D)=(if b then P else -P)+signedSum D :=
  by simp only [signedSum,List.map_cons,List.sum_cons]

private theorem wt_head {T : Type} (P : T) (b : Bool) (D : List (T × Bool)) :
    weight ((P,b)::D)=(if b then 1 else -1)+weight D :=
  by simp only [weight,List.map_cons,List.sum_cons]

private theorem prod_head {T Γ : Type} [CommGroupWithZero Γ] (δ : T → Γ)
    (P : T) (b : Bool) (D : List (T × Bool)) :
    mulAt δ ((P,b)::D)=(if b then δ P else (δ P)⁻¹)*mulAt δ D :=
  by simp only [mulAt,List.map_cons,List.prod_cons]

variable [IsAlgClosed k]

theorem Route.forward (hr : OpenAt Z R) (hp : Suitable Z P) (h : Route L Z (R+P) D) :
    Route L Z R ((P,true)::D) := by
  obtain ⟨hs,ht,g,f,hf,hg⟩ := h
  simp only [Route,sum_head,prod_head,wt_head,↓reduceIte,←add_assoc]
  refine ⟨hr,ht,fun ι x y => chord ι x y R P * g ι x y,
    fun Q => lineValue R P Q * f Q,
    fun Q hQ => mul_ne_zero (lineValue_ne hr hp hs hQ) (hf Q hQ),?_⟩
  intro ι x y he hn
  obtain ⟨h₁,h₂⟩ := hg ι x y he hn
  refine ⟨mul_ne_zero (chord_ne ι he hn _ _) h₁,?_⟩
  intro V hv
  have hδ := edist_ne ι V.valuation he hn
  obtain ⟨h₃,h₄⟩ := h₂ V hv
  dsimp only at h₃ h₄ ⊢
  constructor
  · rw [V.valuation.map_mul,chord_div V.valuation ι hv he hn,h₃,zpow_add₀ (hδ 0),zpow_one]
    field_simp [hδ]
  intro Q hQ hq
  rw [zpow_add₀ (param_ne ι he hn Q),zpow_one,mul_mul_mul_comm]
  exact (lineValue_near ι V hv he hr hp hs hQ hq).mul (h₄ Q hQ hq) hv

theorem Route.backward (hr : OpenAt Z R) (hp : Suitable Z P) (h : Route L Z (R-P) D) :
    Route L Z R ((P,false)::D) := by
  obtain ⟨hs,ht,g,f,hf,hg⟩ := h
  have hr' : OpenAt Z (R-P+P) := by rwa [sub_add_cancel]
  have hm : R+(-P+signedSum D)=R-P+signedSum D := by rw [←add_assoc,sub_eq_add_neg]
  simp only [Route,sum_head,prod_head,wt_head,Bool.false_eq_true,↓reduceIte,hm]
  refine ⟨hr,ht,fun ι x y => (chord ι x y (R-P) P)⁻¹ * g ι x y,
    fun Q => (lineValue (R-P) P Q)⁻¹ * f Q,
    fun Q hQ => mul_ne_zero (inv_ne_zero (lineValue_ne hs hp hr' hQ)) (hf Q hQ),?_⟩
  intro ι x y he hn
  obtain ⟨h₁,h₂⟩ := hg ι x y he hn
  refine ⟨mul_ne_zero (inv_ne_zero (chord_ne ι he hn _ _)) h₁,?_⟩
  intro V hv
  have hδ := edist_ne ι V.valuation he hn
  obtain ⟨h₃,h₄⟩ := h₂ V hv
  dsimp only at h₃ h₄ ⊢
  constructor
  · rw [V.valuation.map_mul,V.valuation.map_inv,chord_div V.valuation ι hv he hn,h₃,
      sub_add_cancel,zpow_add₀ (hδ 0),zpow_neg,zpow_one]
    field_simp [hδ]
  intro Q hQ hq
  rw [zpow_add₀ (param_ne ι he hn Q),zpow_neg,zpow_one,mul_mul_mul_comm,←mul_inv]
  exact ((lineValue_near ι V hv he hs hp hr' hQ hq).inv hv
    (lineValue_ne hs hp hr' hQ)).mul (h₄ Q hQ hq) hv

theorem routes (L : Type) [Field L] (Z : (E k).Point) (D : List ((E k).Point × Bool))
    (hD : ∀ p∈D, Suitable Z p.1) : ∀ᶠ R : (E k).Point in cofinite, Route L Z R D := by
  induction D with
  | nil =>
    filter_upwards [cofinite_open Z] with R hr
    simp only [Route,signedSum,mulAt,weight,List.map_nil,List.sum_nil,List.prod_nil,add_zero,
      zpow_zero,mul_one]
    refine ⟨hr,hr,fun _ _ _ => 1,fun _ => 1,fun _ _ => one_ne_zero,?_⟩
    intro ι x y he hn
    refine ⟨one_ne_zero,?_⟩
    intro V _
    refine ⟨?_,?_⟩
    · rw [V.valuation.map_one,div_self (edist_ne ι V.valuation he hn _)]
    intro Q _ _
    simpa only [map_one] using Near.fixed ι V 1
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    have hp : Suitable Z P := hD _ List.mem_cons_self
    have hh := ih (fun p h => hD p (List.mem_cons_of_mem _ h))
    cases b with
    | true =>
      have hi : Function.Injective (fun R : (E k).Point => R+P) :=
        fun _ _ h => add_right_cancel h
      filter_upwards [cofinite_open Z,hi.tendsto_cofinite.eventually hh] with R hr hs
      exact Route.forward hr hp hs
    | false =>
      have hi : Function.Injective (fun R : (E k).Point => R-P) := by
        intro a b h
        simpa only [sub_add_cancel] using congrArg (·+P) h
      filter_upwards [cofinite_open Z,hi.tendsto_cofinite.eventually hh] with R hr hs
      exact Route.backward hr hp hs

omit [DecidableEq k] in
theorem infinite_points : Infinite (E k).Point := by
  have hy (t:k) : ∃ y:k, y^2=t^3-35*t-98 :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide : 0<(2:ℕ))
  choose z hz using hy
  have hn (t:k) : (E k).Nonsingular t (z t) := by
    have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination hz t
  exact Infinite.of_injective (fun t => Point.some _ _ (hn t)) (fun _ _ h => (Point.some.inj h).1)

theorem section_exists (L : Type) [Field L] (Z : (E k).Point) (D : List ((E k).Point × Bool))
    (hd : ∀ p∈D, Suitable Z p.1) (hw : weight D=0) (hs : signedSum D=0) :
    ∃ g : Lines k L, ∃ f : (E k).Point → k,
      (∀ Q, SpecialPoint Z Q → f Q≠0) ∧
      ∀ (ι : k →+* L) (x y : L), y^2=x^3-35*x-98 → (∀ a, x≠ι a) →
        g ι x y ≠ 0 ∧
        ∀ V : ValuationSubring L, Base ι V →
          V.valuation (g ι x y) = mulAt (EDist V.valuation ι x y) D ∧
          ∀ Q, SpecialPoint Z Q → EDist V.valuation ι x y Q<1 → Near ι V (g ι x y) (f Q) := by
  have : Infinite (E k).Point := infinite_points
  obtain ⟨R,_,_,g,f,hf,hg⟩ := (routes L Z D hd).exists
  refine ⟨g,f,hf,?_⟩
  intro ι x y he hn
  obtain ⟨h₁,h₂⟩ := hg ι x y he hn
  refine ⟨h₁,?_⟩
  intro V hv
  have h := h₂ V hv
  dsimp only at h
  rw [hw,hs,add_zero,zpow_zero,mul_one,mul_div_cancel_left₀ _
    (edist_ne ι V.valuation he hn R)] at h
  simpa only [zpow_zero,mul_one] using h

end
end FctCubeSeven.Cyclic.Special

/-!
The multiplicative form of the Klein group-ring identity. All
products are defined in the field rather than in units; nonzero
factors are supplied where a character or a specialization needs them.
-/
namespace FctCubeSeven.Cyclic.Special
open TripleTrace TripleTrace.Step
noncomputable section

section
variable {G : Type} [CommGroupWithZero G]

def win (r : Word → Word → G) :=
  r [s] [] *
  r [d,s,d] [e,e] *
  r [h,d] [d,s,d,s] *
  r [h,d,s,d] [e] *
  r [d] [e,s,e,k] *
  r [k,d,s,d] [e,k] *
  r [d,d] [e,s,e] *
  r [h,e] [d,k] *
  r [e,e] [d,d] *
  r [e] [d]

def lose (r : Word → Word → G) :=
  r [d,k,s,d] [e,s,d,k] *
  r [e,s,d] [e,s,d,k,d] *
  r [s,e,s,d,d] [e,s,d] *
  r [d,d,s,e] [d,k,s,e] *
  r [h,e,s,d] [e,k,s,e] *
  r [d,k,s,e] [d,s,e,e] *
  r [s,d,s,e] [d,s,e,k] *
  r [k,d,s,e] [e,k,s,d] *
  r [d,s,e,s] [d,s,e]

def quotient (r : Word → Word → G) := win r / lose r

theorem quotient_ne (r : Word → Word → G) (h : ∀ a b, r a b ≠ 0) :
    quotient r ≠ 0 := by
  unfold quotient win lose
  apply div_ne_zero <;> repeat' first | apply mul_ne_zero | exact h _ _

def triples (g : Word → G) (a b : Word) := g (a++b)*g (a++[h]++b)*g (a++[k]++b)

theorem triple_value (g : Word → G) (hn : ∀ a, g a≠0)
    (he : ∀ a b, serial a=serial b → g a=g b) : quotient (triples g) = g []^3 := by
  let r (a : Word) := Additive.ofMul (Units.mk0 (g a) (hn a))
  have hh : ∀ a b, serial a=serial b → r a=r b := by
    intro a b hab
    apply Additive.ofMul.injective
    apply Units.ext
    exact he a b hab
  have hu := congrArg (fun x : Additive Gˣ => (x.toMul : G)) (TripleTrace.count r hh)
  simp only [TripleTrace.pos,TripleTrace.neg,threefold,toMul_sub,
    toMul_add,toMul_nsmul,Units.val_div_eq_div_val,Units.val_mul,
    Units.val_pow_eq_pow_val,r,toMul_ofMul] at hu
  exact hu
end

variable {k L Γ : Type} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
  {ι : k →+* L} {V : ValuationSubring L}

theorem quotient_map (v : Valuation L Γ) (r : Word → Word → L) :
    v (quotient r) = quotient (fun a b => v (r a b)) := by
  simp only [quotient,win,lose,v.map_div,v.map_mul]

theorem quotient_near (hv : Base ι V) (g : Word → Word → L) (f : Word → Word → k)
    (he : ∀ a b, Near ι V (g a b) (f a b)) (hn : ∀ a b, f a b≠0) :
    Near ι V (quotient g) (quotient f) := by
  have hw : Near ι V (win g) (win f) := by
    unfold win
    repeat' first | exact he _ _ | refine Near.mul ?_ ?_ hv
  have hl : Near ι V (lose g) (lose f) := by
    unfold lose
    repeat' first | exact he _ _ | refine Near.mul ?_ ?_ hv
  have hne : lose f ≠ 0 := by
    unfold lose
    repeat' first | apply mul_ne_zero | exact hn _ _
  simp only [quotient,div_eq_mul_inv]
  exact hw.mul (hl.inv hv hne) hv

end
end FctCubeSeven.Cyclic.Special

/-!
Collection of the three cyclic distances in the nineteen terms of
the Klein identity. The conclusion is the third power of the
original projective distance product, with no hidden scalar.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k L Γ : Type} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {ι : k →+* L} {u : Vec L} {P : Vec k} {V : ValuationSubring L}
    {ζ j : k} {v : Vec k} {D : Divisor k}

def Away (D : Divisor k) : Prop :=
  ∀ p∈D, Clean p.1 ∧ phi6 (p.1 0) (p.1 1) (p.1 2)≠0

theorem Away.valid (hd : Away D) : valid D := by
  intro p hp
  refine ⟨(hd _ hp).1,?_⟩
  intro h
  exact (hd _ hp).2 (by simp [h,phi6])

private theorem rescale_dist (hV : Base ι V) (d : k) (hd : d≠0) :
    KDist V.valuation ι u (d • P)=KDist V.valuation ι u P := by
  have he (i l : Fin 3) :
      V.valuation (u i*ι (d*P l)-u l*ι (d*P i)) = V.valuation (u i*ι (P l)-u l*ι (P i)) := by
    rw [map_mul ι,map_mul ι,show u i*(ι d*ι (P l))-u l*(ι d*ι (P i))=
      ι d*(u i*ι (P l)-u l*ι (P i)) by ring,V.valuation.map_mul,hV d hd,one_mul]
  simp only [KDist,Pi.smul_apply,smul_eq_mul,he]

private theorem mulAt_nonzero {T : Type} (f : T → Γ) (D : List (T × Bool))
    (he : ∀ p∈D, f p.1≠0) : mulAt f D ≠ 0 := by
  induction D with
  | nil => simp [mulAt]
  | cons p D ih =>
    have hp := he p List.mem_cons_self
    have hr := ih (fun p h => he p (List.mem_cons_of_mem _ h))
    simp only [mulAt,List.map_cons,List.prod_cons]
    exact mul_ne_zero (by split; exact hp; exact inv_ne_zero hp) hr

private theorem mulAt_three {T : Type} (a b c : T → Γ) (D : List (T × Bool)) :
    mulAt a D * mulAt b D * mulAt c D = mulAt (fun P => a P*b P*c P) D := by
  induction D with
  | nil => simp [mulAt]
  | cons p D ih =>
    obtain ⟨P,e⟩ := p
    cases e <;> simp only [mulAt,List.map_cons,List.prod_cons,Bool.false_eq_true,
      ite_false,ite_true,mul_inv] at ih ⊢ <;> rw [←ih] <;>
      simp only [mul_assoc,mul_left_comm,mul_comm]

variable [CharZero k] [CharZero L]

theorem Away.image (hd : Away D) (hz : IsPrimitiveRoot ζ 7) (b : Word) :
    ∀ p∈divImage (mat ζ b) D, Sharp p.1 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have he := hd q hq
  apply (sharp_iff (word_ok hz he.1 b)).mpr
  rw [(compatible hz b).six]
  exact he.2

theorem value_invariant (d : k) (hd : d ≠ 0) (P : Vec k) : value (d • P)=value P := by
  by_cases hp : Clean P
  · exact rescale hp hd
  have hh : ¬ Clean (d • P) := by
    intro h
    exact hp (by simpa only [inv_smul_smul₀ hd] using scale h d⁻¹)
  rw [value,value,dite_eq_right hh,dite_eq_right hp]

theorem project_near (hV : Base ι V) (hu : Clean u) (hn : Moves ι u)
    (hp : Clean P) (hP : P≠0) (hk : KDist V.valuation ι u P<1) :
    EDist V.valuation ι (xc u) (yc u) (value P)<1 := by
  rw [xc,yc,value_eq hp,fibre V.valuation ι hV u P hu (hn.finite hu) hp hP]
  exact (mul_le_of_le_one_right zero_le (distance_le _ _ hV _ _)).trans_lt
    ((mul_le_of_le_one_right zero_le (distance_le _ _ hV _ _)).trans_lt hk)

def valuationWord (ι : k →+* L) (V : ValuationSubring L) (u : Vec L)
    (ζ : k) (D : Divisor k) (w : Word) :=
  mulAt (fun P => KDist V.valuation ι u (mat ζ w *ᵥ P)) D

def adjusted (ι : k →+* L) (ζ : k) (a : Word) (u : Vec L) :=
  ((mat ζ a)⁻¹).map ι *ᵥ u

private theorem translate (hV : Base ι V) (hz : IsPrimitiveRoot ζ 7)
    (a b : Word) (P : Vec k) :
    KDist V.valuation ι u (mat ζ (a++b) *ᵥ P) =
      KDist V.valuation ι (adjusted ι ζ a u) (mat ζ b *ᵥ P) := by
  have h := word_transport ι hz a
  rw [mat_append,←mulVec_mulVec,adjusted,distance_pull _ _ hV _ _ h.ab h.ba]

private theorem three_dist (hV : Base ι V) (hz : IsPrimitiveRoot ζ 7)
    (hu : Clean u) (hn : Moves ι u) (a b : Word) (hd : valid D) :
    triples (valuationWord ι V u ζ D) a b =
      mulAt (nearE V.valuation ι (adjusted ι ζ a u)) (divImage (mat ζ b) D) := by
  have ha := word_transport ι hz a
  have hb := word_transport ι hz b
  have hw : Clean (adjusted ι ζ a u) := ha.source u hu
  have hm : Moves ι (adjusted ι ζ a u) := ha.maps hn
  rw [triples]
  simp only [valuationWord,List.append_assoc,List.cons_append,List.nil_append]
  rw [mulAt_three,mulAt_image]
  apply mulAt_equal
  intro p hp
  obtain ⟨hc,hp'⟩ := hd p hp
  rw [translate hV hz,translate hV hz,translate hV hz,nearE,xc,yc,value_eq (hb.target _ hc),
    fibre V.valuation ι hV _ _ hw (hm.finite hw) (hb.target _ hc) (hb.target_ne hp')]
  simp only [mat,gen,←mulVec_mulVec,cycle_vec]
  rfl

variable [IsAlgClosed k]

private theorem distance_ne (hV : Base ι V) (hu : Clean u) (hn : Moves ι u)
    (hp : Clean P) (hP : P≠0) : KDist V.valuation ι u P≠0 := by
  have he := edist_ne ι V.valuation (equation hu (hn.finite hu)) (hn.outside hu) (value P)
  rw [value_eq hp,fibre V.valuation ι hV u P hu (hn.finite hu) hp hP] at he
  intro h
  exact he (by rw [h,zero_mul,zero_mul])

theorem collected (hV : Base ι V) (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hu : Clean u) (hn : Moves ι u) (hd : valid D) :
    quotient (fun a b => mulAt (nearE V.valuation ι (adjusted ι ζ a u))
      (divImage (mat ζ b) D)) = mulAt (KDist V.valuation ι u) D ^ 3 := by
  have hne (a : Word) : valuationWord ι V u ζ D a≠0 := by
    apply mulAt_nonzero
    intro p hp
    have h := word_transport ι hz a
    exact distance_ne hV hu hn (h.target _ (hd _ hp).1) (h.target_ne (hd _ hp).2)
  have he (a b : Word) (h : serial a=serial b) :
      valuationWord ι V u ζ D a = valuationWord ι V u ζ D b := by
    obtain ⟨d,hd',hm⟩ := mat_eq hz hv a b h
    apply mulAt_equal
    intro p _
    rw [hm,smul_mulVec,rescale_dist hV d hd']
  have hf : (fun a b => mulAt (nearE V.valuation ι (adjusted ι ζ a u))
      (divImage (mat ζ b) D)) = triples (valuationWord ι V u ζ D) :=
    funext fun a => funext fun b => (three_dist hV hz hu hn a b hd).symm
  rw [hf,triple_value _ hne he]
  simp only [valuationWord,mat,one_mulVec]

end
end FctCubeSeven.Cyclic.Special

/-!
A principal relation on the Klein curve, built without invoking
a Jacobian. If all cyclic quotient sums of a signed divisor vanish,
its triple is the divisor of an explicit product of elliptic chords.
The function is simultaneously marked at all flexes and one further
chosen point. This choice is independent of the field embedding.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k]
    {ι : k →+* L} {u : Vec L} {P Z : Vec k} {V : ValuationSubring L}
    {ζ j : k} {v : Vec k} {D : Divisor k}

def Kernel (ζ : k) (D : Divisor k) : Prop :=
  ∀ b : Word, signedSum (divImage (mat ζ b) D)=0

def off (ζ : k) (Z : Vec k) (D : Divisor k) : Prop :=
  Away D ∧ ∀ a b : Word, ∀ p∈D,
    value (mat ζ b *ᵥ p.1) ≠ value ((mat ζ a)⁻¹ *ᵥ Z)

def Realizes (L : Type) [Field L] (Z : Vec k) (D : Divisor k) (n : ℕ) (f : Vec k → k) : Prop :=
  invariant f ∧ (∀ P, Corner P ∨ P=Z → f P≠0) ∧
    ∀ ι : k →+* L, ∃ g : Vec L → L,
      (∀ P, Corner P ∨ P=Z → RegularAt ι g P (f P)) ∧
      (∀ u, Clean u → Moves ι u → g u≠0) ∧ curveDiv ι g D n

theorem off.suitable (hd : off ζ Z D) (hz : IsPrimitiveRoot ζ 7) (a b : Word) :
    ∀ p∈divImage (mat ζ b) D, Suitable (value ((mat ζ a)⁻¹ *ᵥ Z)) p.1 := by
  intro p hp h
  rcases h with h|h
  · exact hd.1.image hz b p hp h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hd.2 a b q hq h

private theorem projects (hz : IsPrimitiveRoot ζ 7) (a : Word) (hp : Corner P ∨ P=Z) :
    SpecialPoint (value ((mat ζ a)⁻¹ *ᵥ Z)) (value ((mat ζ a)⁻¹ *ᵥ P)) := by
  rcases hp with h|rfl
  · have hs := h.inverse (compatible hz a)
    exact Or.inl (not_ne_iff.mp (fun h' => (sharp_iff hs.1).mp h' hs.2.2))
  exact Or.inr rfl

private theorem inverse_good (hz : IsPrimitiveRoot ζ 7) (a : Word)
    (hp : Clean P) (hn : P≠0) : Clean ((mat ζ a)⁻¹ *ᵥ P) ∧ (mat ζ a)⁻¹ *ᵥ P ≠ 0 := by
  have h := compatible hz a
  have he : mat ζ a *ᵥ ((mat ζ a)⁻¹ *ᵥ P)=P := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit),one_mulVec]
  have hh := h.quartic ((mat ζ a)⁻¹ *ᵥ P)
  rw [he] at hh
  refine ⟨hh.symm.trans hp,?_⟩
  intro h0
  exact hn (by rw [h0,mulVec_zero] at he;exact he.symm)

variable [CharZero L]

private theorem adjusted_near (hz : IsPrimitiveRoot ζ 7)
    (hu : Clean u) (hm : Moves ι u) (hp : Clean P) (hn : P≠0)
    (hv : Base ι V) (hd : KDist V.valuation ι u P<1) (a : Word) :
    nearE V.valuation ι (adjusted ι ζ a u) (value ((mat ζ a)⁻¹ *ᵥ P))<1 := by
  have h := word_transport ι hz a
  obtain ⟨hc,hN⟩ := inverse_good hz a hp hn
  apply project_near hv (h.source u hu) (h.maps hm) hc hN
  rwa [distance_move _ _ hv _ _ h.ab]

variable [IsAlgClosed k]

set_option maxHeartbeats 2000000 in
theorem three_principal (L : Type) [Field L] [CharZero L] (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hZ : Clean Z) (hnZ : Z≠0)
    (hd : off ζ Z D) (hw : weight D=0) (he : Kernel ζ D) :
    ∃ f, Realizes L Z D 3 f := by
  have hex (a b : Word) := section_exists L _ _ (hd.suitable hz a b)
    ((weight_image _ _).trans hw) (he b)
  choose G F hF hG using hex
  let r (P : Vec k) (a b : Word) := F a b (value ((mat ζ a)⁻¹ *ᵥ P))
  have hr (P : Vec k) (hp : Corner P ∨ P=Z) (a b : Word) : r P a b≠0 :=
    hF a b _ (projects hz a hp)
  refine ⟨fun P => quotient (r P),?_,fun P hp => quotient_ne _ (hr P hp),?_⟩
  · intro d h P
    have hh : r (d • P) = r P := by
      funext a b
      simp only [r,mulVec_smul,value_invariant d h]
    exact congrArg quotient hh
  intro ι
  let s (u : Vec L) (a b : Word) := G a b ι (xc (adjusted ι ζ a u)) (yc (adjusted ι ζ a u))
  have hs {w : Vec L} (hc : Clean w) (hm : Moves ι w) (a b : Word) :=
    hG a b ι _ _ (equation ((word_transport ι hz a).source w hc)
      (((word_transport ι hz a).maps hm).finite ((word_transport ι hz a).source w hc)))
      (((word_transport ι hz a).maps hm).outside ((word_transport ι hz a).source w hc))
  refine ⟨fun w => quotient (s w),?_,?_,?_⟩
  · intro P hp V hV w hc hm hk
    refine quotient_near hV _ _ ?_ (hr P hp)
    intro a b
    have hp' : Clean P ∧ P ≠ 0 := by
      rcases hp with h|rfl
      · exact ⟨h.1,h.2.1⟩
      exact ⟨hZ,hnZ⟩
    exact ((hs hc hm a b).2 V hV).2 _ (projects hz a hp)
      (adjusted_near hz hc hm hp'.1 hp'.2 hV hk a)
  · intro w hc hm
    exact quotient_ne _ (fun a b => (hs hc hm a b).1)
  intro V hV w hc hm
  have hh : (fun a b => V.valuation (s w a b)) =
      (fun a b => mulAt (nearE V.valuation ι (adjusted ι ζ a w))
        (divImage (mat ζ b) D)) :=
    funext fun a => funext fun b => ((hs hc hm a b).2 V hV).1
  rw [quotient_map,hh]
  exact collected hV hz hv hc hm hd.1.valid

end
end FctCubeSeven.Cyclic.Special

end
end

section

/-!
Higher-order addition in the infinity chart on the cyclic elliptic quotient.
The estimates are valid over an arbitrary ultrametric normed field. They
do not make any assertion about which rational points occupy a residue disk.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Infinitesimal

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ} {P Q : (E L).Point}

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem product_le {x y : L} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem product {x y : L} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r ^ 2 := by
  rw [sq]
  exact product_le hx hy

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem square {x : L} (hx : ‖x‖ ≤ r) : ‖x ^ 2‖ ≤ r ^ 2 := by
  rw [sq]
  exact product hx hx

omit [DecidableEq L] in
private theorem absolute_unit {z : L} (hr : r ≤ 1 / 4) (hz : ‖z‖ ≤ r) :
    ‖1 + z‖ = 1 := by
  have h : ‖z‖ < ‖(1 : L)‖ := by rw [norm_one]; linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_one]

omit [DecidableEq L] in
private theorem absolute_unit_sub {z : L} (hr : r ≤ 1 / 4) (hz : ‖z‖ ≤ r) :
    ‖1 - z‖ = 1 := by
  rw [sub_eq_add_neg]
  exact absolute_unit hr (by rwa [norm_neg])

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem ordinate_ne {x y : L} {p : (E L).Nonsingular x y}
    (h : Near r (.some x y p)) : y ≠ 0 := by
  intro he
  rcases h.1 with h' | h'
  · cases h'
  · exact h' (by simp [w, he])

/-- The additive chart at infinity has an error of order at least five. -/
theorem add_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (hq : Near r Q) :
    ‖t (P + Q) - (t P + t Q)‖ ≤ r ^ 5 := by
  have hr₁ : r ≤ 1 := by linarith
  have hr₂ : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr.le hr₁
  have hr₅ := pow_nonneg hr.le 5
  rcases P with _ | ⟨x, y, p⟩
  · change ‖t (0 + Q) - (0 + t Q)‖ ≤ r ^ 5
    rwa [zero_add, zero_add, sub_self, norm_zero]
  rcases Q with _ | ⟨u, v, q⟩
  · rw [show (Point.zero : (E L).Point) = 0 by rfl, add_zero]
    simpa only [show t (0 : (E L).Point) = 0 by rfl, add_zero, sub_self, norm_zero] using hr₅
  by_cases hxy : x = u ∧ y = (E L).negY u v
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have he : t (.some x y p) + t (.some u v q) = 0 := by
      have hy : y = -v := by simpa [E, W, negY] using hxy.2
      simp [t, hxy.1, hy, neg_div, div_neg]
    rw [he, show t (0 : (E L).Point) = 0 by rfl, sub_zero, norm_zero]
    exact hr₅
  let a := -x / y
  let b := -u / v
  let d := -1 / y
  let e := -1 / v
  have ha : ‖a‖ ≤ r := hp.2.1
  have hb : ‖b‖ ≤ r := hq.2.1
  have hd : ‖d‖ ≤ r := hp.2.2
  have he : ‖e‖ ≤ r := hq.2.2
  let D := 1 - (-35 : L) * a * (d + e) - (-98 : L) * (d ^ 2 + d * e + e ^ 2)
  let N := a ^ 2 + a * b + b ^ 2 + (-35 : L) * e ^ 2
  let α := N / D
  let γ := d - α * a
  let A := 1 + (-35 : L) * α ^ 2 + (-98 : L) * α ^ 3
  let β := (2 * (-35 : L) * α * γ + 3 * (-98 : L) * α ^ 2 * γ) / A
  have hD : ‖D‖ = 1 := by
    unfold D
    rw [← sub_add_eq_sub_sub]
    apply absolute_unit_sub hr'
    exact (sum (product (times scalarB ha) (sum hd he))
      (times scalarC (sum (sum (square hd) (product hd he)) (square he)))).trans hr₂
  have hD' : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hD]; norm_num)
  have hα : ‖α‖ ≤ r ^ 2 := by
    rw [show α = N / D by rfl, norm_div, hD, div_one]
    exact sum (sum (sum (square ha) (product ha hb)) (square hb)) (times scalarB (square he))
  have hαr := hα.trans hr₂
  have hα₁ := hαr.trans hr₁
  have hd₃ : ‖d‖ ≤ r ^ 3 := by
    change ‖w (.some x y p)‖ ≤ r ^ 3
    rw [hp.norm_w hr']
    exact pow_le_pow_left₀ (norm_nonneg _) ha 3
  have hγ : ‖γ‖ ≤ r ^ 3 := by
    refine diff hd₃ ?_
    rw [show r ^ 3 = r ^ 2 * r by ring]
    exact product_le hα ha
  have hA : ‖A‖ = 1 := by
    unfold A
    rw [add_assoc]
    apply absolute_unit hr'
    exact sum (times scalarB ((square hαr).trans hr₂))
      (times scalarC (by rw [pow_succ]; exact times ((square hαr).trans (hr₂.trans hr₁)) hαr))
  have hA' : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; norm_num)
  have hβ : ‖β‖ ≤ r ^ 5 := by
    unfold β
    rw [norm_div, hA, div_one, show r ^ 5 = r ^ 2 * r ^ 3 by ring]
    have h₂ : ‖(2 : L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 2
    have h₃ : ‖(3 : L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 3
    have hα₂ : ‖α ^ 2‖ ≤ r ^ 2 := by
      rw [sq]
      exact times hα₁ hα
    exact sum (product_le (times (times h₂ scalarB) hα) hγ)
      (product_le (times (times h₃ scalarC) hα₂) hγ)
  obtain ⟨_, hx, _⟩ := chord p q hxy (ordinate_ne hp) (ordinate_ne hq) α γ hD'
    (mul_div_cancel₀ N hD') rfl hA'
  rw [Point.add_some hxy]
  dsimp only [t]
  rw [hx, add_sub_cancel_left]
  exact hβ

/-- The error stays of order five for any integral multiple, uniformly in the multiple. -/
theorem nsmul_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (n : ℕ) :
    Near r (n • P) ∧ ‖t (n • P) - (n : L) * t P‖ ≤ r ^ 5 := by
  induction n with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    refine ⟨origin hr.le, ?_⟩
    change ‖(0 : L) - 0‖ ≤ r ^ 5
    rw [sub_zero, norm_zero]
    exact pow_nonneg hr.le 5
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    refine ⟨(Near.plus hr hr' ih.1 hp).1, ?_⟩
    have he := add_error hr hr' ih.1 hp
    calc
      _ = ‖(t (n • P + P) - (t (n • P) + t P)) + (t (n • P) - (n : L) * t P)‖ := by
        congr 1
        ring
      _ ≤ _ := sum he ih.2

theorem zsmul_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (n : ℤ) :
    Near r (n • P) ∧ ‖t (n • P) - (n : L) * t P‖ ≤ r ^ 5 := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast]
      using nsmul_error hr hr' hp n
  | negSucc n =>
    have hn := nsmul_error hr hr' hp (n + 1)
    rw [negSucc_zsmul, Int.negSucc_eq, Int.cast_neg, ← Int.natCast_succ,
      Int.cast_natCast, neg_mul, neg_t]
    refine ⟨hn.1.neg, ?_⟩
    rw [show -t ((n + 1) • P) - -(((n + 1 : ℕ) : L) * t P) =
      -(t ((n + 1) • P) - ((n + 1 : ℕ) : L) * t P) by ring, norm_neg]
    exact hn.2

/-- One contraction step preserving the normalized leading coordinate. -/
theorem scaled_step (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (m : ℕ)
    (hm : r ≤ ‖(m : L)‖) :
    Near (‖(m : L)‖ * r) (m • P) ∧ ‖t (m • P) / (m : L) - t P‖ < r := by
  have hmn : 0 < ‖(m : L)‖ := hr.trans_le hm
  have hm0 := norm_pos_iff.mp hmn
  have hr₁ : r < 1 := by linarith
  have h₄ : r ^ 4 < r := by
    rw [show r ^ 4 = r ^ 3 * r by ring]
    exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr₁ (by decide))
  have hl : r ^ 5 < ‖(m : L)‖ * r := by
    rw [show r ^ 5 = r ^ 4 * r by ring]
    exact mul_lt_mul_of_pos_right (h₄.trans_le hm) hr
  obtain ⟨hn, hn'⟩ := nsmul_error hr hr' hp m
  have ht : ‖t (m • P)‖ ≤ ‖(m : L)‖ * r := by
    have hs : ‖(m : L) * t P‖ ≤ ‖(m : L)‖ * r := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hp.2.1 (norm_nonneg _)
    rw [← sub_add_cancel (t (m • P)) ((m : L) * t P)]
    exact sum (hn'.trans hl.le) hs
  refine ⟨(hn.tighter hr').increase ht, ?_⟩
  rw [show t (m • P) / (m : L) - t P =
      (t (m • P) - (m : L) * t P) / (m : L) by field_simp,
    norm_div, div_lt_iff₀ hmn, mul_comm r]
  exact hn'.trans_lt hl

end FctCubeSeven.Smooth.Infinitesimal

end
end

section

/-!
A finite-depth way to use independent leading columns. By rescaling all
points sufficiently far into the identity chart, the addition error
becomes smaller than the largest scaled coefficient times its column
radius. The original individual leading columns survive the rescaling.
No completeness, logarithm, or classification of points is assumed.
-/
open scoped BigOperators
noncomputable section

namespace FctCubeSeven.Smooth.Leading

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal Infinitesimal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]

omit [DecidableEq L] in
private theorem sum_small {J : Type*} (s : Finset J) (f : J → L)
    {r : ℝ} (hr : 0 < r) (h : ∀ j ∈ s, ‖f j‖ < r) :
    ‖∑ j ∈ s, f j‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, norm_zero] using hr
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem sum_error {J : Type*} (s : Finset J) (P : J → (E L).Point)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hP : ∀ j ∈ s, Near r (P j)) :
    Near r (∑ j ∈ s, P j) ∧
      ‖t (∑ j ∈ s, P j) - ∑ j ∈ s, t (P j)‖ ≤ r ^ 5 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨origin hr.le, by
      change ‖(0 : L) - 0‖ ≤ r ^ 5
      simpa only [sub_zero, norm_zero] using pow_nonneg hr.le 5⟩
  | @insert j s hj ih =>
    have hj' := hP j (Finset.mem_insert_self _ _)
    obtain ⟨hs, he⟩ := ih fun k hk => hP k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj]
    refine ⟨(Near.plus hr hr' hj' hs).1, ?_⟩
    have ha := add_error hr hr' hj' hs
    calc
      _ = ‖(t (P j + ∑ a ∈ s, P a) - (t (P j) + t (∑ a ∈ s, P a))) +
          (t (∑ a ∈ s, P a) - ∑ a ∈ s, t (P a))‖ := by
        congr 1
        ring
      _ ≤ _ := sum ha he

/-- Multiplication by repeated powers of a small nonzero natural
scalar preserves the leading residue at its corresponding radius. -/
theorem scale_leading (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    {P : (E L).Point} {d a : L} (hd : d ≠ 0) (hdm : ‖d‖ ≤ ‖(m : L)‖)
    (hp : Near ‖d‖ P) (ha : ‖t P / d - a‖ < 1) (n : ℕ) :
    Near ‖(m : L) ^ n * d‖ ((m ^ n) • P) ∧
      ‖t ((m ^ n) • P) / ((m : L) ^ n * d) - a‖ < 1 := by
  have hm₀ := norm_pos_iff.mp hm
  have hm₁ : ‖(m : L)‖ ≤ 1 := by linarith
  induction n with
  | zero => simpa only [pow_zero, one_mul, one_nsmul] using And.intro hp ha
  | succ n ih =>
    let d' := (m : L) ^ n * d
    let Q := (m ^ n) • P
    have hd' : d' ≠ 0 := mul_ne_zero (pow_ne_zero n hm₀) hd
    have hpos : 0 < ‖d'‖ := norm_pos_iff.mpr hd'
    have hle : ‖d'‖ ≤ ‖(m : L)‖ := by
      rw [show d' = (m : L) ^ n * d by rfl, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hm.le hm₁)).trans hdm
    obtain ⟨hN, hE⟩ := scaled_step hpos (hle.trans hm') ih.1 m hle
    change Near (‖(m : L)‖ * ‖d'‖) (m • Q) at hN
    change ‖t (m • Q) / (m : L) - t Q‖ < ‖d'‖ at hE
    rw [pow_succ', pow_succ', mul_nsmul',
      show (m : L) * (m : L) ^ n * d = (m : L) * d' by dsimp only [d']; rw [mul_assoc]]
    change Near ‖(m : L) * d'‖ (m • Q) ∧
      ‖t (m • Q) / ((m : L) * d') - a‖ < 1
    refine ⟨by simpa only [norm_mul] using hN, ?_⟩
    have hE' : ‖t (m • Q) / ((m : L) * d') - t Q / d'‖ < 1 := by
      rw [show t (m • Q) / ((m : L) * d') - t Q / d' =
        (t (m • Q) / (m : L) - t Q) / d' by field_simp [hm₀, hd'],
        norm_div, div_lt_one₀ hpos]
      exact hE
    rw [← sub_add_sub_cancel (t (m • Q) / ((m : L) * d')) (t Q / d') a]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hE' ih.2)

variable {I J : Type*} [Fintype J]

/-- Every vector of integral scalars with some unit coordinate has an
image with a unit coordinate. This is precisely the residue independence
needed for the finite-depth argument. -/
def ResidueIndependent (A : I → J → L) : Prop :=
  ∀ c : J → L, (∀ j, ‖c j‖ ≤ 1) → (∃ j, ‖c j‖ = 1) →
    ∃ i, ‖∑ j, A i j * c j‖ = 1

/-- Independent leading columns rule out an integer relation with a
nonzero scalar. Each column can have its own arbitrarily small radius. -/
theorem excludes_relation (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    (P : I → J → (E L).Point) (d : J → L) (A : I → J → L)
    (hd : ∀ j, d j ≠ 0) (hdm : ∀ j, ‖d j‖ ≤ ‖(m : L)‖)
    (hp : ∀ i j, Near ‖d j‖ (P i j)) (ha : ∀ i j, ‖t (P i j) / d j - A i j‖ < 1)
    (hA : ResidueIndependent A) (c : J → ℤ) (hc : ∃ j, (c j : L) ≠ 0)
    (hrel : ∀ i, ∑ j, c j • P i j = 0) : False := by
  classical
  obtain ⟨j₀, hj₀⟩ := hc
  let z (j : J) : L := (c j : L) * d j
  obtain ⟨j₁, _, hj₁⟩ := (Finset.univ : Finset J).exists_max_image (fun j => ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀⟩
  let s := z j₁
  have hs : 0 < ‖s‖ :=
    (norm_pos_iff.mpr (mul_ne_zero hj₀ (hd j₀))).trans_le (hj₁ j₀ (Finset.mem_univ j₀))
  have hs₀ : s ≠ 0 := norm_pos_iff.mp hs
  let v (j : J) : L := z j / s
  have hv (j : J) : ‖v j‖ ≤ 1 := by
    rw [show v j = z j / s by rfl, norm_div, div_le_one₀ hs]
    exact hj₁ j (Finset.mem_univ j)
  have hv₁ : ‖v j₁‖ = 1 := by
    change ‖s / s‖ = 1
    rw [div_self hs₀, norm_one]
  obtain ⟨i, hi⟩ := hA v hv ⟨j₁, hv₁⟩
  let q := ‖(m : L)‖
  have hq₁ : q < 1 := by dsimp only [q]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs hq₁
  let R := q ^ n * q
  have hR : 0 < R := mul_pos (pow_pos hm n) hm
  have hR' : R ≤ 1 / 4 :=
    (mul_le_of_le_one_left hm.le (pow_le_one₀ hm.le hq₁.le)).trans hm'
  have hRn : R ≤ q ^ n := mul_le_of_le_one_right (pow_nonneg hm.le _) hq₁.le
  have hsmall : R ^ 5 < q ^ n * ‖s‖ := by
    calc
      _ ≤ R ^ 2 := pow_le_pow_of_le_one hR.le (by linarith) (by decide)
      _ ≤ (q ^ n) ^ 2 := pow_le_pow_left₀ hR.le hRn 2
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_left hn (pow_pos hm n)
  let Q (j : J) := (m ^ n) • P i j
  let C (j : J) := (m : L) ^ n * d j
  have hQ (j : J) : Near ‖C j‖ (Q j) ∧ ‖t (Q j) / C j - A i j‖ < 1 :=
    scale_leading m hm hm' (hd j) (hdm j) (hp i j) (ha i j) n
  have hQR (j : J) : Near R (Q j) := by
    apply (hQ j).1.increase
    rw [show C j = (m : L) ^ n * d j by rfl, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hdm j) (pow_nonneg hm.le n)
  let U (j : J) := c j • Q j
  have hU (j : J) : Near R (U j) ∧ ‖t (U j) - (c j : L) * t (Q j)‖ ≤ R ^ 5 :=
    zsmul_error hR hR' (hQR j) (c j)
  have hU₀ : ∑ j, U j = 0 := by
    let f : (E L).Point →+ (E L).Point := nsmulAddMonoidHom (m ^ n)
    calc
      _ = f (∑ j, c j • P i j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (map_zsmul f (c j) (P i j)).symm
      _ = 0 := by rw [hrel i, map_zero]
  have hsum := (sum_error Finset.univ U hR hR' (fun j _ => (hU j).1)).2
  rw [hU₀] at hsum
  change ‖(0 : L) - ∑ j, t (U j)‖ ≤ R ^ 5 at hsum
  rw [zero_sub, norm_neg] at hsum
  have hsum' : ‖∑ j, (c j : L) * t (Q j) - ∑ j, t (U j)‖ < q ^ n * ‖s‖ := by
    rw [← Finset.sum_sub_distrib]
    apply sum_small _ _ (mul_pos (pow_pos hm n) hs)
    intro j _
    rw [norm_sub_rev]
    exact (hU j).2.trans_lt hsmall
  have htotal : ‖∑ j, (c j : L) * t (Q j)‖ < q ^ n * ‖s‖ := by
    rw [← sub_add_cancel (∑ j, (c j : L) * t (Q j)) (∑ j, t (U j))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum' (hsum.trans_lt hsmall))
  let B (j : J) := t (Q j) / C j
  have hB : ‖∑ j, B j * v j‖ < 1 := by
    have he : (∑ j, B j * v j) = (∑ j, (c j : L) * t (Q j)) / ((m : L) ^ n * s) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [B, C, v, z]
      field_simp [pow_ne_zero n (norm_pos_iff.mp hm), hd j, hs₀]
    rw [he, norm_div, norm_mul, norm_pow, div_lt_one₀ (mul_pos (pow_pos hm n) hs)]
    exact htotal
  have herr : ‖∑ j, A i j * v j - ∑ j, B j * v j‖ < 1 := by
    rw [← Finset.sum_sub_distrib]
    apply sum_small _ _ (by norm_num)
    intro j _
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv j)).trans_lt
      (by simpa only [norm_sub_rev] using (hQ j).2)
  have hbad : ‖∑ j, A i j * v j‖ < 1 := by
    rw [← sub_add_cancel (∑ j, A i j * v j) (∑ j, B j * v j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt herr hB)
  exact (not_lt_of_ge hi.ge) hbad

end FctCubeSeven.Smooth.Leading

end
end

section

/-!
A conditional one-disk exclusion. One column is made from the differences
of the actual projected affine points; the remaining columns can be
known group differences. A unit determinant for the proposed leading
columns excludes an integer relation at every separation depth.
-/
open scoped BigOperators
noncomputable section

namespace FctCubeSeven.Smooth.Anchor

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A square matrix with integral entries and unit determinant is
independent on residues. -/
theorem independent_of_unit_det (A : Matrix J J L) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hdet : ‖A.det‖ = 1) : Leading.ResidueIndependent A := by
  intro c hc hunit
  obtain ⟨j, hj⟩ := hunit
  let b (i : J) : L := ∑ k, A i k * c k
  have hb (i : J) : ‖b i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
      (fun k _ => times (hA i k) (hc k))
  by_contra! hn
  have hsmall (i : J) : ‖b i‖ < 1 := (hb i).lt_of_ne (hn i)
  let D := A.updateCol j b
  have hD : D.det = c j * A.det := by
    simpa only [D, b, smul_eq_mul, mul_comm] using A.det_updateCol_sum j c
  have hB (i k : J) : ‖D i k‖ ≤ 1 := by
    by_cases hk : k = j
    · subst k
      simpa only [D, Matrix.updateCol_self] using hb i
    · simpa only [D, Matrix.updateCol_ne hk] using hA i k
  have hD' : ‖D.det‖ < 1 := by
    rw [Matrix.det_apply']
    let f (σ : Equiv.Perm J) := ((Equiv.Perm.sign σ : ℤ) : L) * ∏ k, D (σ k) k
    change ‖∑ σ, f σ‖ < 1
    classical
    obtain ⟨τ, _, hτ⟩ := (Finset.univ : Finset (Equiv.Perm J)).exists_max_image
      (fun σ => ‖f σ‖) ⟨1, Finset.mem_univ 1⟩
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (f τ)) hτ).trans_lt ?_
    have hfac : ‖∏ k ∈ Finset.univ.erase j, D (τ k) k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hB (τ k) k)
    have hp : ‖∏ k, D (τ k) k‖ < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hfac).trans_lt
        (by simpa only [D, Matrix.updateCol_self] using hsmall (τ j))
    change ‖((Equiv.Perm.sign τ : ℤ) : L) * ∏ k, D (τ k) k‖ < 1
    exact (times (IsUltrametricDist.norm_intCast_le_one L _) (le_refl _)).trans_lt hp
  rw [hD, norm_mul, hj, hdet, one_mul] at hD'
  exact (lt_irrefl 1) hD'

variable [DecidableEq L]

/-- The affine jet supplies the selected column from actual projected
nearby points. Other columns, the common coefficient relation, and the
unit determinant must be justified by the application. -/
theorem excludes_projected_neighbor
    (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    (j₀ : J) (P : J → J → (E L).Point) (d : J → L) (A : Matrix J J L)
    (x y u v : J → L)
    (p : ∀ i, (E L).Nonsingular (x i) (y i))
    (q : ∀ i, (E L).Nonsingular (u i) (v i))
    (hcol : ∀ i, P i j₀ = .some (u i) (v i) (q i) - .some (x i) (y i) (p i))
    (h₂ : ‖(2 : L)‖ = 1) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ = 1)
    (hu : ∀ i, ‖u i - x i‖ ≤ ‖d j₀‖) (hv : ∀ i, ‖v i - y i‖ ≤ ‖d j₀‖)
    (hjet : ∀ i, ‖((u i - x i) / (2 * y i)) / d j₀ - A i j₀‖ < 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hdet : ‖A.det‖ = 1)
    (hd : ∀ j, d j ≠ 0) (hdm : ∀ j, ‖d j‖ ≤ ‖(m : L)‖)
    (hp : ∀ i j, j ≠ j₀ → Near ‖d j‖ (P i j))
    (ha : ∀ i j, j ≠ j₀ → ‖t (P i j) / d j - A i j‖ < 1)
    (c : J → ℤ) (hc : ∃ j, (c j : L) ≠ 0) (hrel : ∀ i, ∑ j, c j • P i j = 0) :
    False := by
  have hr : 0 < ‖d j₀‖ := norm_pos_iff.mpr (hd j₀)
  have hr' := (hdm j₀).trans hm'
  have hdiag (i : J) : Near ‖d j₀‖ (P i j₀) ∧
      ‖t (P i j₀) - (u i - x i) / (2 * y i)‖ ≤ ‖d j₀‖ ^ 2 := by
    rw [hcol i]
    exact AffineJet.affine_difference (p i) (q i) hr hr' h₂ (hx i) (hy i) (hu i) (hv i)
  refine Leading.excludes_relation m hm hm' P d A hd hdm ?_ ?_
    (independent_of_unit_det A hA hdet) c hc hrel
  · intro i j
    by_cases hj : j = j₀
    · subst j
      exact (hdiag i).1
    · exact hp i j hj
  · intro i j
    by_cases hj : j = j₀
    · subst j
      have he : ‖t (P i j₀) / d j₀ - ((u i - x i) / (2 * y i)) / d j₀‖ < 1 := by
        rw [← sub_div, norm_div, div_lt_one₀ hr]
        apply (hdiag i).2.trans_lt
        rw [sq]
        exact mul_lt_of_lt_one_left hr (by linarith)
      rw [← sub_add_sub_cancel (t (P i j₀) / d j₀) (((u i - x i) / (2 * y i)) / d j₀)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt he (hjet i))
    · exact ha i j hj

end FctCubeSeven.Smooth.Anchor

end
end

section

/-! The three degree-zero dyadic test points for the ninth curve
come from simple Hensel roots, as in Poonen, Schaefer and Stoll, Table 5. -/
namespace FctCubeSeven.C9.Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def chartX : Fin 3 → ℤ := ![0,4,2]
def chartY : Fin 3 → ℤ := ![2,2,1]
def chartZ : Fin 3 → ℤ := ![5,1,6]
def stride : Fin 3 → ℤ := ![8,8,16]
def factor : Fin 3 → ℤ := ![32,32,32]

def curve {R : Type} [CommRing R] (x y z : R) : R :=
  2*x^4 + 4*x^3*y - 4*x^3*z - 3*x^2*y^2 - 6*x^2*y*z + 6*x^2*z^2 - x*y^3 - 6*x*y*z^2 - 2*y^4 + 2*y^3*z - 3*y^2*z^2 + 6*y*z^3

def cubic : Fin 3 → ℤ[X] := ![(C (39 : ℤ) + C (199 : ℤ)*X^1 + C (336 : ℤ)*X^2 + C (192 : ℤ)*X^3),(C (12 : ℤ) + C (-81 : ℤ)*X^1 + C (144 : ℤ)*X^2 + C (192 : ℤ)*X^3),(C (42 : ℤ) + C (351 : ℤ)*X^1 + C (936 : ℤ)*X^2 + C (768 : ℤ)*X^3)]
def centre : Fin 3 → ℤ := ![1207453039,371480908,121762698]
private def shifted : Fin 3 → ℤ[X] := ![(C (314783606006465360596 : ℤ) + C (839775077452241702503 : ℤ)*X^1 + C (746779869571134259200 : ℤ)*X^2 + C (221360928884514619392 : ℤ)*X^3),(C (9166654335576441516 : ℤ) + C (79486885551885072687 : ℤ)*X^1 + C (229751762691186229248 : ℤ)*X^2 + C (221360928884514619392 : ℤ)*X^3),(C (1291231588899076710 : ℤ) + C (34159460482186897023 : ℤ)*X^1 + C (301228881135871721472 : ℤ)*X^2 + C (885443715538058477568 : ℤ)*X^3)]
private def constant : Fin 3 → ℤ := ![314783606006465360596,9166654335576441516,1291231588899076710]
private def linear : Fin 3 → ℤ := ![839775077452241702503,79486885551885072687,34159460482186897023]

theorem chart_equation {R : Type} [CommRing R] (i : Fin 3) (w : R) :
    curve (chartX i : R) (chartY i : R) ((chartZ i : R)+(stride i : R)*w)
      = (factor i : R)*(cubic i).aeval w := by
  fin_cases i <;>
    simp [curve,chartX,chartY,chartZ,stride,factor,cubic,aeval_X,map_ofNat] <;> ring

private theorem scaled (j : Fin 3) :
    (cubic j).comp (C (centre j)+C ((2:ℤ)^30)*X)=C ((2:ℤ)^30)*shifted j := by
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
    ∃ w : ℤ_[2], (cubic j).aeval ((centre j:ℤ_[2])+2^30*w)=0 := by
  have hB : ‖(linear j:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd (linear j)).mp (linear_odd j)))
  have h : ‖(shifted j).aeval (0:ℤ_[2])‖ < ‖(shifted j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [atZero,derivZero,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (constant_even j)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have he := congrArg (fun p : ℤ[X] => p.aeval u) (scaled j)
  have harg : (C (centre j)+C ((2:ℤ)^30)*X : ℤ[X]).aeval u =
      (centre j:ℤ_[2])+2^30*u := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (centre j:ℤ_[2])+(((2:ℤ)^30:ℤ):ℤ_[2])*u=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hu,mul_zero] at he
  exact ⟨u,he⟩

def seed (i : Fin 3) : ℤ := chartZ i+stride i*centre i

theorem point_near (i : Fin 3) :
    ∃ w : ℤ_[2], curve (chartX i : ℤ_[2]) (chartY i : ℤ_[2])
      ((seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w) = 0 := by
  obtain ⟨w,hw⟩ := root_near i
  refine ⟨w,?_⟩
  have hz : (seed i : ℤ_[2])+((stride i : ℤ_[2])*2^30)*w =
      (chartZ i:ℤ_[2])+(stride i:ℤ_[2])*((centre i:ℤ_[2])+2^30*w) := by
    simp only [seed,Int.cast_add,Int.cast_mul]
    ring
  rw [hz,chart_equation,hw,mul_zero]

end
end FctCubeSeven.C9.Dyadic

end

section

/-!
Transport the final step of a short affine addition certificate into
the infinity-chart digit. The two points at the final addition have
opposite reduction and unit ordinates.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Secant

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ}

private theorem fifth_le_square (hr : 0 < r) (hr' : r ≤ 1 / 4) : r ^ 5 ≤ r ^ 2 :=
  pow_le_pow_of_le_one hr.le (by linarith) (by decide)

/-- The infinity digit of a multiple at an opposite-reduction secant
is fixed by the affine horizontal difference with the negative point. -/
theorem last_secant_digit {x y u v : L} (p : (E L).Nonsingular x y)
    (q : (E L).Nonsingular u v) (n k : ℕ)
    (hn : (.some u v q : (E L).Point) = n • (.some x y p : (E L).Point))
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (h₂ : ‖(2 : L)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ r) (hv : ‖v + y‖ ≤ r) :
    let T : (E L).Point := ((n + 1) * k) • (.some x y p : (E L).Point)
    Near r T ∧ ‖t T - (k : L) * ((u - x) / (2 * (-y)))‖ ≤ r ^ 2 := by
  have ep : (E L).negY x y = -y := by simp only [negY, zero_mul, sub_zero]
  have p' : (E L).Nonsingular x (-y) := by rw [← ep]; exact (nonsingular_neg ..).mpr p
  have hneg : (.some x (-y) p' : (E L).Point) = -(.some x y p : (E L).Point) := by
    rw [Point.neg_some, Point.some.injEq]
    exact ⟨rfl, ep.symm⟩
  have ht : (.some u v q : (E L).Point) - .some x (-y) p' =
      (n + 1) • (.some x y p : (E L).Point) := by
    rw [hneg, sub_neg_eq_add, hn, succ_nsmul]
  have hny : ‖(-y)‖ = 1 := by rwa [norm_neg]
  have hnv : ‖v - (-y)‖ ≤ r := by rwa [sub_neg_eq_add]
  obtain ⟨hN, hE⟩ := AffineJet.affine_difference p' q hr hr' h₂ hx hny hu hnv
  rw [ht] at hN hE
  let S : (E L).Point := (n + 1) • (.some x y p : (E L).Point)
  change Near r S at hN
  change ‖t S - (u - x) / (2 * (-y))‖ ≤ r ^ 2 at hE
  dsimp only
  rw [mul_nsmul]
  change Near r (k • S) ∧ ‖t (k • S) - (k : L) * ((u - x) / (2 * (-y)))‖ ≤ r ^ 2
  obtain ⟨hK, hK'⟩ := Infinitesimal.nsmul_error hr hr' hN k
  refine ⟨hK, ?_⟩
  rw [← sub_add_sub_cancel (t (k • S)) ((k : L) * t S),
    ← mul_sub]
  exact sum (hK'.trans (fifth_le_square hr hr'))
    (times (IsUltrametricDist.norm_natCast_le_one L k) hE)

/-- Independently certified digits can be subtracted and multiplied
by integers, without leaving the precision of the certificates. -/
theorem linear_digit {P Q : (E L).Point} {a b : L}
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (hq : Near r Q)
    (ha : ‖t P - a‖ ≤ r ^ 2) (hb : ‖t Q - b‖ ≤ r ^ 2) (m n : ℤ) :
    Near r (m • P + n • Q) ∧
      ‖t (m • P + n • Q) - ((m : L) * a + (n : L) * b)‖ ≤ r ^ 2 := by
  have hR := fifth_le_square hr hr'
  obtain ⟨hP, hP'⟩ := Infinitesimal.zsmul_error hr hr' hp m
  obtain ⟨hQ, hQ'⟩ := Infinitesimal.zsmul_error hr hr' hq n
  have hP'' : ‖t (m • P) - (m : L) * a‖ ≤ r ^ 2 := by
    rw [← sub_add_sub_cancel (t (m • P)) ((m : L) * t P), ← mul_sub]
    exact sum (hP'.trans hR) (times (IsUltrametricDist.norm_intCast_le_one L m) ha)
  have hQ'' : ‖t (n • Q) - (n : L) * b‖ ≤ r ^ 2 := by
    rw [← sub_add_sub_cancel (t (n • Q)) ((n : L) * t Q), ← mul_sub]
    exact sum (hQ'.trans hR) (times (IsUltrametricDist.norm_intCast_le_one L n) hb)
  refine ⟨(Near.plus hr hr' hP hQ).1, ?_⟩
  have hE := (Infinitesimal.add_error hr hr' hP hQ).trans hR
  calc
    _ = ‖(t (m • P + n • Q) - (t (m • P) + t (n • Q))) +
        ((t (m • P) - (m : L) * a) + (t (n • Q) - (n : L) * b))‖ := by congr 1; ring
    _ ≤ _ := sum hE (sum hP'' hQ'')

end FctCubeSeven.Smooth.Secant

end
end
