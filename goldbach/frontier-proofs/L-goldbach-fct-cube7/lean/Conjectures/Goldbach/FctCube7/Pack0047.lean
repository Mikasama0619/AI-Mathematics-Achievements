import Conjectures.Goldbach.FctCube7.Pack0035
import Conjectures.Goldbach.FctCube7.Pack0021
import Conjectures.Goldbach.FctCube7.C9DyadicEmbedding
import Conjectures.Goldbach.FctCube7.Pack0031
import Conjectures.Goldbach.FctCube7.C9DyadicMask
import Conjectures.Goldbach.FctCube7.Pack0029
import Conjectures.Goldbach.FctCube7.Smooth9D

section

/-! Three invariant local degree-zero sources for the actual C9 frame.
The contact-ratio formula is kept separate from integral normalization. -/
namespace FctCubeSeven.C9.Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
open GridFrames C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

def sourceX (i : Fin 3) (w : ℤ_[2]) : Pull.V L :=
  ![(chartX i:L),(chartY i:L),(seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2])]

def sourceBase : Pull.V L := Pull.incl record9.anchor

private theorem sourceBase_vector : (sourceBase : Pull.V L)=![1,1,0] := by
  funext i
  fin_cases i <;> norm_num [sourceBase,Pull.incl,Entry.anchor,KleinTensor.embed,record9]

def chartOK (i : Fin 3) (w : ℤ_[2]) : Prop :=
  curve (chartX i:ℤ_[2]) (chartY i:ℤ_[2]) ((seed i:ℤ_[2])+((stride i:ℤ_[2])*2^30)*w)=0

theorem exists_chart (i : Fin 3) : ∃ w : ℤ_[2], chartOK i w := point_near i

private theorem form_source (i : Fin 3) (w : ℤ_[2]) (hw : chartOK i w) :
    curve ((sourceX (L:=L) i w) 0) ((sourceX (L:=L) i w) 1) ((sourceX (L:=L) i w) 2)=0 := by
  let f := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  unfold chartOK at hw
  have h := congrArg f hw
  have hwf : f w=algebraMap ℚ_[2] L (w:ℚ_[2]) := rfl
  change curve (chartX i:L) (chartY i:L)
    ((seed i:L)+((stride i:L)*2^30)*algebraMap ℚ_[2] L (w:ℚ_[2]))=0
  simpa only [curve,map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,
    map_neg,map_zero,hwf] using h

private theorem fixed_sourceX (g : Gal(L/ℚ_[2])) (i : Fin 3) (w : ℤ_[2]) :
    restrictionQ g ∘ sourceX (L:=L) i w=sourceX i w := by
  have hw : restrictionQ g (algebraMap ℚ_[2] L (w:ℚ_[2])) =
      algebraMap ℚ_[2] L (w:ℚ_[2]) := g.commutes _
  have htwo : restrictionQ g (2:L)=2 := map_ofNat _ _
  funext j
  fin_cases j <;> simp [sourceX,hw,htwo]

def divisorAt (m : C9Pair θ ζ φ) (i : Fin 3) (w : ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourceX i w) sourceBase

theorem local_source (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (i : Fin 3) (w : ℤ_[2]) (hi : chartOK i w) :
    let D := divisorAt m i w
    Away D ∧ weight D=0 ∧
      (∀ g : Gal(L/ℚ_[2]), push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) D=D) ∧
      (∀ s : K→ₐ[ℚ]L, record9.cub (s (θ:K)) (sourceX i w)≠0 ∧
        record9.cub (s (θ:K)) sourceBase≠0) ∧
      ∀ s t : K→ₐ[ℚ]L, s≠t →
        dpair (φ ζ) (m.loc s) (m.loc t) D=
          (record9.cub (t (θ:K)) (sourceX i w)/record9.cub (t (θ:K)) sourceBase)/
            (record9.cub (s (θ:K)) (sourceX i w)/record9.cub (s (θ:K)) sourceBase) := by
  let N := m.N.map φ
  let X := sourceX (L:=L) i w
  let Y := sourceBase (L:=L)
  have hN : record9.Represents (φ m.t) N := m.localRep
  have hreg : record9.Registered 8 := record9_registered
  have hη := hz.map_of_injective φ.injective
  have hh : curve (X 0) (X 1) (X 2)=0 := form_source i w hi
  have hX : record9.form X=0 := (curve_agrees X).trans hh
  have hY : record9.form Y=0 := by
    change record9.form (Pull.incl record9.anchor : Pull.V L)=0
    rw [record9.form_eq,hreg.agrees,hreg.on_curve,Rat.cast_zero]
  have hXH : Pull.H (N *ᵥ X)≠0 := away_at hN i (z:=X 2) hh
  have hYH : Pull.H (N *ᵥ Y)≠0 := (hN.above hreg).six
  have hXS : record9.scale X≠0 := scale_at i (z:=X 2) hh
  have hYS : record9.scale Y≠0 := by
    have e : record9.scale Y=((record9.scale record9.anchor:ℚ):L) := by
      simp only [Y,sourceBase,KleinTensor.Entry.scale,Form3.val,Pull.incl]
      push_cast
      rfl
    rw [e]
    exact_mod_cast record9_scale_anchor
  have hc (s : K→ₐ[ℚ]L) : record9.cub (s (θ:K)) X≠0 ∧ record9.cub (s (θ:K)) Y≠0 :=
    ⟨cub_nonzero (m.localLabels s) hX hXH hXS,cub_nonzero (m.localLabels s) hY hYH hYS⟩
  refine ⟨?_,source_weight N X Y,?_,hc,?_⟩
  · intro v hv
    change v∈relativeSource N X Y at hv
    simp only [relativeSource,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨(hN.quartic X).trans hX,hXH⟩
    · exact ⟨(hN.quartic Y).trans hY,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_sourceX g i w
    have h2 : restrictionQ g ∘ Y=Y := by
      funext j
      exact map_ratCast (restrictionQ g) _
    change push (Cyclic.Passport.move N (restrictionQ g)) (relativeSource N X Y)=relativeSource N X Y
    simp [relativeSource,push,Cyclic.Passport.move_vec _ hN.unit,h1,h2]
  intro s t hst
  exact sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record9_scale_anchor X Y hX hY hXH hYH hXS hYS

def cubStart : LocalField := record9.cub uniformRoot ![1,1,0]

def cubEnd (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  record9.cub uniformRoot ![(chartX i:LocalField),(chartY i:LocalField),
    (seed i:LocalField)+((stride i:LocalField)*2^30)*algebraMap ℚ_[2] LocalField (w:ℚ_[2])]

def quotientContact (i : Fin 3) (w : ℤ_[2]) : LocalField :=
  cubEnd i w/cubStart

theorem chartCub_registered {A : Type} [CommRing A] (t : A) (v : Fin 3 → A) :
    chartCub t v = record9.cub t v := by rfl

private theorem map_contact_cub {A B : Type} [CommRing A] [CommRing B] (f : A→+*B)
    (t x y z : A) :
    f (record9.cub t ![x,y,z])=record9.cub (f t) ![f x,f y,f z] := by
  change f (Form3.val (C5.Octic.Row.value t) record9.N x y z) =
    Form3.val (C5.Octic.Row.value (f t)) record9.N (f x) (f y) (f z)
  simp only [Form3.val,map_add,map_mul,map_pow,C5.Octic.Row.value_map]

theorem contact_product (i : Fin 3) (w : ℤ_[2]) :
    algebraMap LocalOrder LocalField (contact i w)=cubEnd i w*cubStart := by
  have ht : algebraMap LocalOrder LocalField (algebraMap ℤ_[2] LocalOrder w)=
      algebraMap ℚ_[2] LocalField (w:ℚ_[2]) := by
    rw [←IsScalarTower.algebraMap_apply ℤ_[2] LocalOrder LocalField,
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] LocalField] <;> rfl
  simp only [contact,chartCub_registered,cubEnd,cubStart,zLocal,map_contact_cub,map_mul,map_pow,
    map_add,map_ofNat,map_zero,map_one,map_intCast,uniformRoot,ht]

theorem cubStart_ne_zero : cubStart≠0 := by
  intro hz
  have hh := test_contact_witness 0 0
  rw [contact_product,hz,mul_zero] at hh
  exact hh.ne_zero rfl

theorem quotient_ne_zero (i : Fin 3) (w : ℤ_[2]) : quotientContact i w≠0 := by
  have hh := (test_contact_witness i w).ne_zero
  rw [contact_product] at hh
  exact div_ne_zero (fun h => hh (by rw [h,zero_mul])) cubStart_ne_zero

theorem ratio_of_exact_cubic (i : Fin 3) (w : ℤ_[2]) :
    quotientContact i w*cubStart^2=algebraMap LocalOrder LocalField (contact i w) := by
  rw [quotientContact,contact_product,sq,←mul_assoc,div_mul_cancel₀ _ cubStart_ne_zero]

theorem image_quotient (σ : LocalField →ₐ[ℚ_[2]] L) (i : Fin 3) (w : ℤ_[2]) :
    σ (quotientContact i w)=record9.cub (σ uniformRoot) (sourceX i w)/
      record9.cub (σ uniformRoot) sourceBase := by
  have e := sourceBase_vector (L:=L)
  have hv (x y z : LocalField) : σ (record9.cub uniformRoot ![x,y,z])=
      record9.cub (σ uniformRoot) ![σ x,σ y,σ z] :=
    map_contact_cub σ.toRingHom uniformRoot x y z
  rw [e,quotientContact,cubStart,cubEnd,map_div₀,hv,hv]
  simp only [sourceX,map_mul,map_pow,map_add,map_ofNat,map_zero,map_one,map_intCast,AlgHom.commutes]

end
end FctCubeSeven.C9.Dyadic

end

section

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row NumberField GridFrames
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem remove_global_square {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (q : ℚ) (hq : q≠0) (x z : K) (hx : x≠0)
    (hxval : x=(q:K)*unitProd θ hθ e*z^2)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : ScalarSquare (globalEmbedding θ hθ P hp x*pointProd (fun i => quotientContact i (w i)) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := globalEmbedding θ hθ P hp
  let p := pointProd (fun i=>quotientContact i (w i)) b c d
  let p' := pointProd (fun i=>algebraMap LocalOrder LocalField (contact i (w i))) b c d
  let v := pointProd (fun _=>cubStart) b c d
  have hV : p'=p*v^2 := by
    unfold p' p v pointProd pick
    cases b <;> cases c <;> cases d <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one,one_pow,←ratio_of_exact_cubic] <;>
      ring
  have hz : z≠0 := by
    rintro rfl
    apply hx
    rw [hxval]
    simp
  have hjz : j z≠0 := (map_ne_zero j).mpr hz
  obtain ⟨r,hr,hs⟩ := h
  have hq2 : (q:ℚ_[2])≠0 := by exact_mod_cast hq
  refine unit_and_contact_bits θ hθ P hp e w b c d ⟨r*(q:ℚ_[2]),mul_ne_zero hr hq2,?_⟩
  have hj : j x=(q:LocalField)*j (unitProd θ hθ e)*(j z)^2 := by
    rw [hxval,map_mul,map_mul,map_ratCast,map_pow]
  change IsSquare (j (unitProd θ hθ e)*p'*algebraMap ℚ_[2] LocalField (r*(q:ℚ_[2])))
  rw [hV,map_mul,map_ratCast]
  have hs' : IsSquare (j (unitProd θ hθ e)*p*algebraMap ℚ_[2] LocalField (r*(q:ℚ_[2]))) := by
    change IsSquare (j x*p*algebraMap ℚ_[2] LocalField r) at hs
    rw [hj,show (q:LocalField)*j (unitProd θ hθ e)*(j z)^2*p*algebraMap ℚ_[2] LocalField r=
      (j (unitProd θ hθ e)*p*algebraMap ℚ_[2] LocalField (r*(q:ℚ_[2])))*(j z)^2 by
        rw [map_mul,map_ratCast];ring] at hs
    exact IsSquare.of_mul_right (pow_ne_zero _ hjz) hs (IsSquare.sq _)
  rw [map_mul,map_ratCast] at hs'
  convert hs'.mul (IsSquare.sq v) using 1 <;> ring

end
end FctCubeSeven.C9.Dyadic

end

section

/-! Refine the C9 fixed-period mod-two index by the three actual local
sources. The global kernel vanishes by reflection along the single
dyadic embedding orbit, not by an extra rank assumption. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic.Row NumberField GridFrames KleinTensor
open Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre C5.Realization
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] [IsAlgClosed k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ : 𝓞 K} {ζ : k} {φ : k→ₐ[ℚ]L}

private theorem choose_ratio (b : Bool) (x y : L) :
    pick b x/pick b y=pick b (x/y) := by cases b <;> simp [pick]

set_option maxHeartbeats 2500000 in
theorem roots_to_scalar (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (w : Fin 3→ℤ_[2]) (hw : ∀ i, chartOK i (w i)) (x : K) (hx : x≠0)
    (b c d : Bool)
    (h : Roots restrictionQ (fun g=>(m.u g).label) (fun i l =>
      φ (m.lab.symm l x/m.lab.symm i x)*
      (if b then dpair (φ ζ) i l (divisorAt m 0 (w 0)) else 1)*
      (if c then dpair (φ ζ) i l (divisorAt m 1 (w 1)) else 1)*
      (if d then dpair (φ ζ) i l (divisorAt m 2 (w 2)) else 1))) :
    C5.Octic.ScalarSquare (globalEmbedding θ hθ P hp x*
      pointProd (fun i=>quotientContact i (w i)) b c d) := by
  let j := globalEmbedding θ hθ P hp
  let s (σ : LocalField →ₐ[ℚ_[2]] L) : K→ₐ[ℚ]L := (σ.toRingHom.comp j.toRingHom).toRatAlgHom
  let l (σ : LocalField →ₐ[ℚ_[2]] L) := m.loc (s σ)
  let Q (i : Fin 3) := quotientContact i (w i)
  let z := j x*pointProd Q b c d
  have hp0 (i : Fin 3) : Q i≠0 := quotient_ne_zero i _
  have hbit (e : Bool) (i : Fin 3) : pick e (Q i)≠0 := by
    cases e <;> simp [pick,hp0]
  have hz0 : z≠0 := mul_ne_zero ((map_ne_zero j).mpr hx)
    (mul_ne_zero (mul_ne_zero (hbit b 0) (hbit c 1)) (hbit d 2))
  have hs : Function.Injective s := (all_labels θ hθ P hp hd L).1
  have hθs (σ : LocalField →ₐ[ℚ_[2]] L) : s σ (θ:K)=σ uniformRoot := by
    change σ (j (θ:K))=_
    rw [show j (θ:K)=uniformRoot from globalEmbedding_gen θ hθ P hp]
  have hmove (g : Gal(L/ℚ_[2])) (σ : LocalField →ₐ[ℚ_[2]] L) :
      (m.u g).label (l σ)=l (g.toAlgHom.comp σ) := by
    unfold l
    rw [m.local_action hz] <;> rfl
  have hpair (σ τ : LocalField →ₐ[ℚ_[2]] L) (hστ : σ≠τ) (i : Fin 3) :
      dpair (φ ζ) (l σ) (l τ) (divisorAt m i (w i))=τ (Q i)/σ (Q i) := by
    obtain ⟨_,_,_,_,he⟩ := local_source m hz i (w i) (hw i)
    have e := he (s σ) (s τ) (hs.ne hστ)
    simpa only [l,Q,hθs,image_quotient] using e
  have hsval (σ : LocalField →ₐ[ℚ_[2]] L) : φ (m.lab.symm (l σ) x)=σ (j x) :=
    matching_entry m.labelAgreement (s σ) x
  have hdiv (σ τ : LocalField →ₐ[ℚ_[2]] L) (a : Bool) (i : Fin 3) :
      τ (pick a (Q i))/σ (pick a (Q i))=(if a then τ (Q i)/σ (Q i) else 1) := by
    cases a <;> simp [pick]
  obtain ⟨u,hu₀,hu₁,hu₂,hu₃⟩ := h
  let U (σ τ : LocalField →ₐ[ℚ_[2]] L) := u (l σ) (l τ)
  have hU₀ (σ : LocalField→ₐ[ℚ_[2]]L) : U σ σ=1 := hu₀ _
  have hU₁ (σ τ ρ : LocalField→ₐ[ℚ_[2]]L) : U σ τ*U τ ρ=U σ ρ := hu₁ _ _ _
  have hU₂ (σ τ : LocalField→ₐ[ℚ_[2]]L) : (U σ τ)^2=τ z/σ z := by
    by_cases hστ : σ=τ
    · subst τ
      rw [hU₀,one_pow,div_self ((map_ne_zero σ).mpr hz0)]
    have h := hu₂ (l σ) (l τ) ((m.loc.injective.comp hs).ne hστ)
    dsimp only at h
    rw [hpair σ τ hστ,hpair σ τ hστ,hpair σ τ hστ,
      map_div₀,hsval τ,hsval σ] at h
    rw [show U σ τ=u (l σ) (l τ) from rfl,h]
    simp only [z,pointProd,map_mul,mul_div_mul_comm,hdiv,mul_assoc]
  have hU₃ (g : Gal(L/ℚ_[2])) (σ τ : LocalField→ₐ[ℚ_[2]]L) :
      g (U σ τ)=U (g.toAlgHom.comp σ) (g.toAlgHom.comp τ) := by
    change restrictionQ g (u (l σ) (l τ))=_
    exact (hu₃ g (l σ) (l τ)).trans (congrArg₂ u (hmove g σ) (hmove g τ))
  have hUn (σ τ : LocalField→ₐ[ℚ_[2]]L) : U σ τ≠0 := by
    intro he
    have hh := hU₁ σ τ σ
    rw [he,zero_mul,hU₀] at hh
    exact zero_ne_one hh
  let σ₀ : LocalField→ₐ[ℚ_[2]]L := IsAlgClosed.lift
  let a (σ : LocalField→ₐ[ℚ_[2]]L) := U σ₀ σ
  have ha (σ τ : LocalField→ₐ[ℚ_[2]]L) : U σ τ=a τ/a σ := by
    apply (eq_div_iff (hUn σ₀ σ)).mpr
    rw [mul_comm]
    exact hU₁ σ₀ σ τ
  apply (C5.Octic.base_ratio_descent ℚ_[2] L z hz0).mpr
  refine ⟨a,?_,?_⟩
  · intro σ τ
    rw [←ha τ σ,hU₂]
  · intro g σ τ
    rw [←ha τ σ,hU₃,ha]

variable [IsUltrametricDist L]

set_option maxHeartbeats 2500000 in
theorem rank_four (m : C9Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 2)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record9_registered
  have hH := m.localRep.above record9_registered
  have hζ := hz.map_of_injective φ.injective
  have hOrb (i l : Idx) : ∃ g : Gal(L/ℚ_[2]), (m.u g).label i=l := by
    obtain ⟨s,rfl⟩ := m.loc.surjective i
    obtain ⟨t,rfl⟩ := m.loc.surjective l
    obtain ⟨g,hg⟩ := label_transitive θ hθ P hp hd L s t
    exact ⟨g,(m.local_action hz g s).trans (congrArg m.loc hg)⟩
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.local_index hζ m.localRep.unit
    record9.anchor hH m.u hOrb H (fun _=>Iff.rfl)
  letI : Finite (ModN H 2) := finH
  choose w hw using exists_chart
  let D (i : Fin 3) := divisorAt m i (w i)
  obtain ⟨hu,wu,iu,_,_⟩ := local_source m hz 0 (w 0) (hw 0)
  obtain ⟨hv,wv,iv,_,_⟩ := local_source m hz 1 (w 1) (hw 1)
  obtain ⟨ht,wt,it,_,_⟩ := local_source m hz 2 (w 2) (hw 2)
  let f : G→+ModN H 2 := (ModN.mkQ 2).comp (F.transport hz)
  let loc (i : Fin 3) := located (φ ζ) restrictionQ (fun g=>(m.u g).label) (D i)
  have huL : periods (φ ζ) (D 0)∈H :=
    ⟨effective.periods hu.valid wu _,Preserved.location m.u hζ hH hu.valid iu⟩
  have hvL : periods (φ ζ) (D 1)∈H :=
    ⟨effective.periods hv.valid wv _,Preserved.location m.u hζ hH hv.valid iv⟩
  have htL : periods (φ ζ) (D 2)∈H :=
    ⟨effective.periods ht.valid wt _,Preserved.location m.u hζ hH ht.valid it⟩
  apply eight_cosets f (loc 0) (loc 1) (loc 2) capH two_zero
  intro X b c d h
  obtain ⟨R,hR,hRf,he⟩ := three_locations F hz huL hvL htL X b c d h
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record9.anchor hG
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 2 θ hθ P hp hd)
  obtain ⟨q,hq,e,_,v,hxval⟩ := Smooth.global_of_class 2 θ hθ P hp hd
    (Smooth.smooth_class 2 θ hθ P hp hd Smooth.field9_covered) x hx hn hvs
  have hsq := roots_to_scalar m hz hθ P hp hd w hw x hx b c d
    (Restriction.four_roots m.u F hz hH hW X.property.2 hLift hu wu iu hv wv iv ht wt it
      b c d hR hRf he)
  obtain ⟨hb,hc,hdel,hebit⟩ := remove_global_square θ hθ P hp e q hq x v hx
    (by simpa only [unitProd,pick] using hxval) w b c d hsq
  refine ⟨hb,hc,hdel,?_⟩
  have hxq : IsSquare (x*(q:K)) := by
    refine ⟨(q:K)*v,?_⟩
    simp only [hebit,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one] at hxval
    rw [hxval]
    ring
  rw [hb,hc,hdel] at he
  simp only [Bool.false_eq_true,ite_false,add_zero] at he
  obtain ⟨Z,hZ,hZsum,hZfixed⟩ := recover_half m.s F hz hG hH
    (fun g => ⟨(m.u g).label_inj,(m.u g).label_surj⟩) hOrb (m.global_action hz)
    hW X.property.2 hLift hR hRf he hx q hq hxq
  exact ⟨⟨Z,hZ,hZfixed⟩,Subtype.ext hZsum⟩

end
end FctCubeSeven.C9.Dyadic

end
