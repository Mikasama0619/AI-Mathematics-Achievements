import Conjectures.Goldbach.FctCube7.Pack0027
import Conjectures.Goldbach.FctCube7.Pack0019
import Conjectures.Goldbach.FctCube7.C7DyadicPoints
import Conjectures.Goldbach.FctCube7.Pack0031
import Conjectures.Goldbach.FctCube7.Pack0029
import Conjectures.Goldbach.FctCube7.Pack0001

section

/-! Three outside dyadic classes strengthen the order-32 bound to
order four once the actual separation and vanishing kernel are given.
No rank or local test is assumed for any particular curve here. -/
namespace FctCubeSeven.GridFrames

open scoped Classical

noncomputable section

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]

private def chooseBit (b : Bool) (a : A) := if b then a else 0

private theorem subtractBit (h₂ : ∀ x : A, x+x=0) (b c : Bool) (a : A) :
    chooseBit (b ^^ c) a=chooseBit b a-chooseBit c a := by
  have he : a= -a := eq_neg_of_add_eq_zero_left (h₂ a)
  cases b <;> cases c <;> simp [chooseBit,he.symm]

theorem eight_cosets [Finite A] (f : G →+ A) (u v w : A)
    (hA : Nat.card A≤32) (h₂ : ∀ a : A, a+a=0)
    (h : ∀ y : G, ∀ b c d : Bool,
      f y+(if b then u else 0)+(if c then v else 0)+(if d then w else 0)=0 →
      b=false ∧ c=false ∧ d=false ∧ ∃ z:G,(2:ℕ) • z=y) :
    Finite (G ⧸ (nsmulAddMonoidHom (α:=G) 2).range) ∧ Nat.card (ModN G 2)≤4 := by
  let g : ModN G 2 →+ A := (ModN.liftEquiv (G:=G) (n:=2) (M:=A)).symm
    ⟨f,fun x => by rw [two_nsmul,h₂]⟩
  have ker (x : ModN G 2) (b c d : Bool)
      (he : g x+chooseBit b u+chooseBit c v+chooseBit d w=0) :
      b=false ∧ c=false ∧ d=false ∧ x=0 := by
    induction x using QuotientAddGroup.induction_on with
    | _ y =>
      obtain ⟨hb,hc,hd,z,hz⟩ := h y b c d he
      refine ⟨hb,hc,hd,?_⟩
      subst y
      change ModN.mkQ 2 ((2:ℕ) • z)=0
      rw [map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
  let t (q : ModN G 2 × Bool × Bool × Bool) :=
    g q.1+chooseBit q.2.1 u+chooseBit q.2.2.1 v+chooseBit q.2.2.2 w
  have hi : Function.Injective t := by
    rintro ⟨x,b,c,d⟩ ⟨y,e,f,g'⟩ he
    change g x+chooseBit b u+chooseBit c v+chooseBit d w =
      g y+chooseBit e u+chooseBit f v+chooseBit g' w at he
    have hx : g (x-y)+chooseBit (b ^^ e) u+chooseBit (c ^^ f) v+chooseBit (d ^^ g') w=0 := by
      simp only [map_sub,subtractBit h₂]
      rw [sub_add_sub_comm,sub_add_sub_comm,sub_add_sub_comm,he,sub_self]
    obtain ⟨hb,hc,hd,hxy⟩ := ker _ _ _ _ hx
    have bit : ∀ b c : Bool, (b ^^ c)=false → b=c := by decide
    rw [bit _ _ hb,bit _ _ hc,bit _ _ hd,sub_eq_zero.mp hxy]
  let hfin : Finite (ModN G 2) := Finite.of_injective (fun x => t (x,false,false,false))
    (fun _ _ he => (Prod.mk.inj (hi he)).1)
  have hc := (Nat.card_le_card_of_injective t hi).trans hA
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,
    show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card];decide] at hc
  have hd : (nsmulAddMonoidHom (α:=G) 2).range =
      (LinearMap.range (LinearMap.lsmul ℤ G ((2:ℕ):ℤ))).toAddSubgroup := by
    ext x
    change (∃ z:G, (2:ℕ) • z=x) ↔ ∃ z:G, ((2:ℕ):ℤ) • z=x
    simp only [natCast_zsmul]
  rw [hd]
  exact ⟨hfin,by omega⟩

end
end FctCubeSeven.GridFrames

namespace FctCubeSeven.C5.Realization

open FctCubeSeven.Octic FctCubeSeven.Octic.Flex
open Cyclic Cyclic.Special KleinDiv.Fibre
open scoped Classical

noncomputable section

variable {k L Γ Δ : Type} [Field k] [CharZero k] [Field L] [CharZero L]
    {ζ : k} {U V W₀ : Divisor L} {φ : k→ₐ[ℚ]L}
    {ρ : Γ→Gal(k/ℚ)} {o : Γ→Idx→Idx} {τ : Δ→Gal(L/ℚ)} {p : Δ→Idx→Idx}

theorem three_locations (r : Restriction φ ρ o τ p) (hz : IsPrimitiveRoot ζ 7)
    (hu : periods (φ ζ) U∈descent (φ ζ) τ p)
    (hv : periods (φ ζ) V∈descent (φ ζ) τ p)
    (hw : periods (φ ζ) W₀∈descent (φ ζ) τ p)
    (y : descent ζ ρ o) (b c d : Bool)
    (he : ((ModN.mkQ 2).comp (r.transport hz)) y+
      (if b then located (φ ζ) τ p U else 0)+(if c then located (φ ζ) τ p V else 0)+
      (if d then located (φ ζ) τ p W₀ else 0)=0) :
    ∃ R : Period L,effective (φ ζ) R ∧ Preserved τ p R ∧
      (2:ℕ) • R=embedPeriod φ y+(if b then periods (φ ζ) U else 0)+
        (if c then periods (φ ζ) V else 0)+(if d then periods (φ ζ) W₀ else 0) := by
  let u : descent (φ ζ) τ p := ⟨_,hu⟩
  let v : descent (φ ζ) τ p := ⟨_,hv⟩
  let w : descent (φ ζ) τ p := ⟨_,hw⟩
  have h : ModN.mkQ 2 (r.transport hz y+(if b then u else 0)+
      (if c then v else 0)+(if d then w else 0))=0 := by
    simp only [map_add,apply_ite (ModN.mkQ 2),map_zero]
    simpa only [located,dite_eq_left hu,dite_eq_left hv,dite_eq_left hw,
      AddMonoidHom.comp_apply] using he
  obtain ⟨R,hr⟩ := divided h
  refine ⟨R,R.property.1,R.property.2,?_⟩
  cases b <;> cases c <;> cases d <;> exact congrArg Subtype.val hr

end
end FctCubeSeven.C5.Realization

namespace FctCubeSeven.Cyclic.Special

open Octic Octic.Flex KleinDiv.Fibre Seven
open FctCubeSeven.Cyclic.Norm (Vec)
open scoped Classical

noncomputable section

variable {k L Γ Δ : Type} [Field k] [Field L] [CharZero k] [CharZero L] [IsAlgClosed L]
    {ζ : k} {w : Vec L} {a : L} {ρ : Γ→Gal(k/ℚ)} {o : Γ→Idx→Idx}
    {τ : Δ→Gal(L/ℚ)} {X W : Period k} {δ : Idx→Idx→k} {φ : k→ₐ[ℚ]L}
    {U V S : Divisor L} {R : Period L} {f : Δ→Vec L→Vec L}

theorem Restriction.four_roots (s : ∀ g, Motion (φ ζ) (τ g) (f g))
    (r : Restriction φ ρ o τ (fun g => (s g).label))
    (hz : IsPrimitiveRoot ζ 7) (hv : Above w a)
    (hw : effective ζ W) (hp : Preserved ρ o X) (hl : SquareLift ρ o X W δ)
    (hu : Away U) (wu : weight U=0) (iu : ∀ g,push (f g) U=U)
    (hy : Away V) (wy : weight V=0) (iy : ∀ g,push (f g) V=V)
    (hs : Away S) (ws : weight S=0) (iz : ∀ g,push (f g) S=S)
    (b c d : Bool) (hr : effective (φ ζ) R)
    (hh : Preserved τ (fun g => (s g).label) R)
    (he : (2:ℕ) • R=embedPeriod φ X+
      (if b then periods (φ ζ) U else 0)+(if c then periods (φ ζ) V else 0)+
      (if d then periods (φ ζ) S else 0)) :
    Roots τ (fun g => (s g).label) (fun i l =>
      φ (δ i l)*(if b then dpair (φ ζ) i l U else 1)*
        (if c then dpair (φ ζ) i l V else 1)*(if d then dpair (φ ζ) i l S else 1)) := by
  have hz' := hz.map_of_injective φ.injective
  obtain ⟨Y,hY,ly⟩ := local_lift hz' hv hu wu s iu
  obtain ⟨Z,hZ,lz⟩ := local_lift hz' hv hy wy s iy
  obtain ⟨T,hT,lt⟩ := local_lift hz' hv hs ws s iz
  have pu := (Preserved.location s hz' hv hu.valid iu).bit b
  have pv := (Preserved.location s hz' hv hy.valid iy).bit c
  have ps := (Preserved.location s hz' hv hs.valid iz).bit d
  have px := hp.extend r
  have q := (((hl.extend r).add (ly.bit b) px pu).add (lz.bit c) (px.add pu) pv).add
    (lt.bit d) ((px.add pu).add pv) ps
  exact q.fixed hz' hv ((((hw.extend φ hz).add (hY.bit b)).add (hZ.bit c)).add (hT.bit d)) hr he hh

end
end FctCubeSeven.Cyclic.Special

end

section

/-! Exact, integer arithmetic with the original C7 polynomial,
registered contact cubics, and the inherited global marker data. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row KleinTensor

def parameterRow : Row := ⟨1,1,1,0,0,0,0,0⟩

theorem value_parameter {A : Type} [CommRing A] (t : A) :
    value t parameterRow=t^2+t+1 := by simp [parameterRow,value]<;> ring

def rowPower (r : Row) : ℕ → Row
  | 0 => scalar 1
  | n+1 => Smooth.product octic (rowPower r n) r

theorem value_powerRow {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (r : Row) (n : ℕ) : value t (rowPower r n)=(value t r)^n := by
  induction n with
  | zero => simp [rowPower,value_scalar]
  | succ n ih => rw [rowPower,Smooth.product_value ht,ih,pow_succ]

def scaleRow (d : ℤ) (r : Row) : Row :=
  ⟨d*r.a,d*r.b,d*r.c,d*r.d,d*r.e,d*r.f,d*r.g,d*r.h⟩

theorem value_scaleRow {A : Type} [CommRing A] (t : A) (d : ℤ) (r : Row) :
    value t (scaleRow d r)=(d:A)*value t r := by
  simp only [scaleRow,value,Int.cast_mul]
  ring

def horner (a : Row) (d : ℤ) (r : Row) : Row :=
  sub (Smooth.product octic a r) (scalar (-d))

theorem value_horner {A : Type} [CommRing A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (r : Row) : value t (horner a d r)=value t a*value t r+d := by
  rw [horner,value_sub,Smooth.product_value ht,value_scalar,Int.cast_neg,sub_neg_eq_add]

def homogeneous (a : Row) (d : ℤ) (u : Row) : Row :=
  horner a (u.a*d^7) (horner a (u.b*d^6) (horner a (u.c*d^5)
    (horner a (u.d*d^4) (horner a (u.e*d^3) (horner a (u.f*d^2)
      (horner a (u.g*d) (scalar u.h)))))))

theorem value_homogeneous {A : Type} [Field A] {t : A} (ht : t^8=value t octic)
    (a : Row) (d : ℤ) (hd : (d:A)≠0) (u : Row) :
    value t (homogeneous a d u)=(d:A)^7*value (value t a/(d:A)) u := by
  simp only [homogeneous,value_horner ht,value_scalar,Int.cast_mul,Int.cast_pow]
  generalize value t a = x
  let y := x/(d:A)
  change _=(d:A)^7*value y u
  have hxy : x=(d:A)*y := by
    calc
      x = (x/(d:A))*(d:A) := (div_mul_cancel₀ _ hd).symm
      _ = (d:A)*y := mul_comm _ _
  rw [hxy]
  unfold value
  ring

structure MarkerDatum where
  num : Row
  den : ℤ

/-- The four C7 marker numerators and denominators. Their identification
with the inherited global unit values is proved separately, after
the number-field unit module is available. -/
def markDatum (i : Fin 4) : MarkerDatum :=
  ![⟨⟨526,-595,-231,234,57,-18,-1,1⟩,108⟩,
    ⟨⟨1781,-1195,-86,377,-26,-19,5,0⟩,108⟩,
    ⟨⟨4735,-5235,1366,953,-458,-7,27,-4⟩,324⟩,
    ⟨⟨-92251,103179,-26794,-17843,8906,37,-507,82⟩,324⟩] i

def globalNum (i : Fin 4) : Row :=
  homogeneous (Smooth.genData 0).num (Smooth.genData 0).den (markDatum i).num

def globalDen (i : Fin 4) : ℤ :=
  (markDatum i).den*(Smooth.genData 0).den^7

def globalOdd (i : Fin 4) : ℤ := globalDen i/4

theorem globalDen_twos (i : Fin 4) : globalDen i=2^2*globalOdd i := by
  fin_cases i <;> decide +kernel

theorem globalOdd_unit (i : Fin 4) : ¬ (2:ℤ)∣globalOdd i := by
  fin_cases i <;> decide +kernel

def globalOrd (i : Fin 4) : ℕ := if i=0 then 1 else 0

def globalRow (i : Fin 4) : Row :=
  ![⟨2,3,3,1,1,3,2,0⟩,globalTail 0,globalTail 1,globalTail 2] i

def globalRem (i : Fin 4) : ℕ := ![3,0,0,0] i
def globalK (i : Fin 4) : ℕ := ![1,0,0,0] i

theorem local_exponents_global (i : Fin 4) : globalOrd i+globalRem i=4*globalK i := by
  fin_cases i <;> decide

theorem global_rows (i : Fin 4) :
    rem (Smooth.product octic (globalNum i) (rowPower parameterRow (globalRem i)))
      (2^(2+globalK i+2)) =
    rem (scaleRow (globalDen i*2^globalK i)
      (Smooth.product octic (rowPower etaRow (globalK i)) (globalRow i))) (2^(2+globalK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

def contactRow (e : Form3 Row) (x y z : ℤ) : Row :=
  ⟨e.val (fun r => r.a) x y z,e.val (fun r => r.b) x y z,e.val (fun r => r.c) x y z,
    e.val (fun r => r.d) x y z,e.val (fun r => r.e) x y z,e.val (fun r => r.f) x y z,
    e.val (fun r => r.g) x y z,e.val (fun r => r.h) x y z⟩

theorem value_contactRow {A : Type} [CommRing A] (t : A) (e : Form3 Row) (x y z : ℤ) :
    value t (contactRow e x y z)=e.val (value t) (x:A) (y:A) (z:A) := by
  simp only [contactRow,value,Form3.val,Int.cast_add,Int.cast_mul,Int.cast_pow]
  ring

def testNum (i : Fin 3) : Row :=
  Smooth.product octic (contactRow record7.N (chartX i) (chartY i) (seed i)) record7.N.m003

def testOrd (i : Fin 3) : ℕ := ![84,78,92] i

def testRem (i : Fin 3) : ℕ := ![0,2,0] i

def testK (i : Fin 3) : ℕ := ![21,20,23] i

theorem local_exponents_test (i : Fin 3) : testOrd i+testRem i=4*testK i := by
  fin_cases i <;> decide

theorem test_rows (i : Fin 3) :
    rem (Smooth.product octic (testNum i) (rowPower parameterRow (testRem i))) (2^(testK i+2)) =
    rem (scaleRow (2^testK i)
      (Smooth.product octic (rowPower etaRow (testK i)) (testRows i))) (2^(testK i+2)) := by
  apply matched
  fin_cases i <;> decide +kernel

end FctCubeSeven.C7.Dyadic

end

section

/-! Construct the two actual invariant degree-zero divisors of C10 and
identify their ordered products with the indicated contact cubics. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Family Cyclic.Special KleinDiv.Fibre KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

def localX (b:Bool) : L := if b then 0 else -1

def sourcePoint (b:Bool) (z:ℤ_[2]) : Pull.V L :=
  ![localX b,1,algebraMap ℚ_[2] L (z:ℚ_[2])]

def base : Pull.V L := incl record10.anchor

private theorem form_base : record10.form (base (L:=L))=0 := by
  rw [base,record10.form_eq,record10_registered.agrees,record10_registered.on_curve,Rat.cast_zero]

private theorem scale_base_nonzero : record10.scale (base (L:=L))≠0 := by
  have h : record10.scale (base (L:=L))=((record10.scale record10.anchor:ℚ):L) := by
    simp only [base,KleinTensor.Entry.scale,Form3.val,incl]
    push_cast
    rfl
  rw [h]
  exact_mod_cast record10_scale_anchor

private theorem cub_base (t:L) : record10.cub t (base (L:=L))=(record10.W:L) := by
  norm_num [base,incl,Entry.anchor,KleinTensor.embed,Entry.cub,Form3.val,C5.Octic.Row.value,record10]

private theorem source_form {b:Bool} {z:ℤ_[2]}
    (h:(f (if b then 2 else 1)).aeval z=0) : F10 (localX (L:=L) b) 1 (algebraMap ℚ_[2] L (z:ℚ_[2]))=0 := by
  let g := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  have hm : g z=algebraMap ℚ_[2] L (z:ℚ_[2]) := rfl
  have hh := congrArg g h
  cases b <;>
    simp [f,F10,localX,Polynomial.aeval_X,map_ofNat,hm] at hh ⊢ <;>
    linear_combination hh

private theorem fixed_point (g:Gal(L/ℚ_[2])) (b:Bool) (z:ℤ_[2]) :
    restrictionQ g ∘ sourcePoint (L:=L) b z=sourcePoint (L:=L) b z := by
  funext i
  fin_cases i
  · cases b <;> simp [Function.comp_apply,sourcePoint,localX]
  · simp [Function.comp_apply,sourcePoint]
  · exact g.commutes (z:ℚ_[2])

private theorem fixed_base (g:Gal(L/ℚ_[2])) :
    restrictionQ g ∘ (base (L:=L))=base (L:=L) := by
  funext i
  exact map_ratCast (restrictionQ g) _

set_option maxHeartbeats 1400000 in
theorem local_source (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (b:Bool) (z:ℤ_[2]) (h:(f (if b then 2 else 1)).aeval z=0) :
    let D := relativeSource (m.N.map φ) (sourcePoint b z) base
    Away D ∧ weight D=0 ∧
      (∀ g:Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s:K→ₐ[ℚ]L, record10.cub (s (θ:K)) (sourcePoint b z)≠0) ∧
      ∀ (s t:K→ₐ[ℚ]L), s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          record10.cub (t (θ:K)) (sourcePoint b z) / record10.cub (s (θ:K)) (sourcePoint b z) := by
  let N := m.N.map φ
  let X := sourcePoint (L:=L) b z
  let Y := base (L:=L)
  let D := relativeSource N X Y
  have hN : record10.Represents (φ m.t) N := m.localRep
  have hreg : record10.Registered 9 := record10_registered
  have hη : IsPrimitiveRoot (φ ζ) 7 := hz.map_of_injective φ.injective
  have hh : F10 (localX (L:=L) b) 1 (algebraMap ℚ_[2] L (z:ℚ_[2]))=0 := source_form h
  have hxs : localX (L:=L) b= -1 ∨ localX (L:=L) b=0 := by cases b <;> simp [localX]
  have hX : record10.form X=0 := (form_eq10 X).trans hh
  have hY : record10.form Y=0 := form_base
  have hXH : Pull.H (N *ᵥ X)≠0 := away_charts hN hxs hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record10.scale X≠0 := scale_charts hxs hh
  have hYS : record10.scale Y≠0 := scale_base_nonzero
  have cubX (s:K→ₐ[ℚ]L) : record10.cub (s (θ:K)) X≠0 :=
    cub_nonzero (m.localLabels s) hX hXH hXS
  have hXclean : Clean (N *ᵥ X) := (hN.quartic X).trans hX
  have hYclean : Clean (N *ᵥ Y) := (hN.quartic Y).trans hY
  refine ⟨?_,source_weight N X Y,?_,cubX,?_⟩
  · intro v hv
    change v∈relativeSource N X Y at hv
    simp only [relativeSource,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨hXclean,hXH⟩
    · exact ⟨hYclean,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_point g b z
    have h2 : restrictionQ g ∘ Y=Y := fixed_base g
    change push (Cyclic.Passport.move N (restrictionQ g)) D=D
    simp [D,relativeSource,push,Cyclic.Passport.move_vec _ hN.unit,h1,h2]
  intro s t hst
  have he := sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record10_scale_anchor X Y hX hY hXH hYH hXS hYS
  have hW : (record10.W:L)≠0 := by exact_mod_cast record10_ok.nz.1
  refine he.trans ?_
  dsimp only [Y]
  rw [cub_base,cub_base]
  exact div_div_div_cancel_right₀ hW _ _

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Paired global and dyadic models for C7. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C7Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record7.Represents t N
  localRep : record7.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record7.Linked 6 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record7.Linked 6 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c7_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 0))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C7Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record7.T := by
    rw [show record7.T=Smooth.original 0 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record7_registered.paired record7_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record7_registered)
    hN.unit record7.anchor (hN.above record7_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record7_registered)
      hL.unit record7.anchor (hL.above record7_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C7Pair.global_action (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record7_registered record7_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C7Pair.local_action (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record7_registered record7_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C7Pair.restrict [IsAlgClosure ℚ k] (m:C7Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record7.anchor
    (m.globalRep.above record7_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end

section

/-! Paired global and dyadic models for C9. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C9Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record9.Represents t N
  localRep : record9.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record9.Linked 8 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record9.Linked 8 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c9_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 2))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C9Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record9.T := by
    rw [show record9.T=Smooth.original 2 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record9_registered.paired record9_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record9_registered)
    hN.unit record9.anchor (hN.above record9_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record9_registered)
      hL.unit record9.anchor (hL.above record9_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C9Pair.global_action (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record9_registered record9_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C9Pair.local_action (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record9_registered record9_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C9Pair.restrict [IsAlgClosure ℚ k] (m:C9Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record9.anchor
    (m.globalRep.above record9_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end
