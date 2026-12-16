import Conjectures.Goldbach.FctCube7.KleinPush
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.Goldbach.FctCube7.KleinPaley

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
