import Conjectures.Goldbach.FctCube7.C7DyadicSources
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.Pack0035
import Conjectures.Goldbach.FctCube7.Pack0029
import Conjectures.Goldbach.FctCube7.Smooth7D

section

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C7.Dyadic

open C5.Octic C5.Octic.Row NumberField GridFrames
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

def pointProd {A : Type} [Monoid A] (f : Fin 3→A) (b c d : Bool) : A :=
  pick b (f 0)*pick c (f 1)*pick d (f 2)

def unitProd {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : θ^8=value θ (Smooth.original 0)) (e : Fin 4→Bool) : K :=
  ∏ i, pick (e i) (Smooth.unitVal 0 θ hθ i)

private theorem datum_agrees (i : Fin 4) :
    (markDatum i).num=(Smooth.markers 0 (Smooth.markIndex 0 i)).num ∧
      (markDatum i).den=(Smooth.markers 0 (Smooth.markIndex 0 i)).den := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem value_global_mark {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (i : Fin 4) :
    globalEmbedding θ hθ P hp (Smooth.unitVal 0 θ hθ i)=
      value uniformRoot (globalNum i)/(globalDen i:LocalField) := by
  let j := globalEmbedding θ hθ P hp
  have jval (t : K) (u : Row) : j (value t u)=value (j t) u :=
    value_map j.toRingHom t u
  have hj : j (θ:K)=uniformRoot := globalEmbedding_gen θ hθ P hp
  have hα : j (Smooth.generator 0 θ hθ:K)=
      value uniformRoot (Smooth.genData 0).num/((Smooth.genData 0).den:LocalField) := by
    change j (value (θ:K) (Smooth.genData 0).num/((Smooth.genData 0).den:K))=_
    rw [map_div₀,jval,hj,map_intCast]
  have hfalse : ¬ ((0:Fin 4)=3 ∧ i=0) := by simp
  unfold Smooth.unitVal
  rw [if_neg hfalse]
  change j (value (Smooth.generator 0 θ hθ:K) (Smooth.markers 0 (Smooth.markIndex 0 i)).num/
    ((Smooth.markers 0 (Smooth.markIndex 0 i)).den:K))=_
  rw [←(datum_agrees i).1,←(datum_agrees i).2]
  have hd : ((Smooth.genData 0).den:LocalField)≠0 := by
    exact_mod_cast (by decide +kernel : (Smooth.genData 0).den≠0)
  rw [map_div₀,jval,map_intCast,hα,globalNum,value_homogeneous uniformRoot_eq _ _ hd,
    globalDen,Int.cast_mul,Int.cast_pow]
  rw [mul_comm ((markDatum i).den:LocalField) _,mul_div_mul_left _ _ (pow_ne_zero 7 hd)]

private def numBit (b : Bool) : ℕ := if b then 1 else 0

private def tailMask (a b c d e f : Bool) : Fin 64 :=
  ⟨numBit a+2*(numBit b+2*(numBit c+2*(numBit d+2*(numBit e+2*numBit f)))),
    by have h : ∀ b, numBit b≤1 := by decide
       have ha:=h a; have hb:=h b; have hc:=h c; have hd:=h d; have he:=h e; have hf:=h f
       omega⟩

private theorem tailBits (a b c d e f : Bool) :
    (tailMask a b c d e f).val.testBit 0=a ∧
    (tailMask a b c d e f).val.testBit 1=b ∧
    (tailMask a b c d e f).val.testBit 2=c ∧
    (tailMask a b c d e f).val.testBit 3=d ∧
    (tailMask a b c d e f).val.testBit 4=e ∧
    (tailMask a b c d e f).val.testBit 5=f := by
  revert a b c d e f
  decide +kernel

private theorem global_tail_row :
    globalRow 1=globalTail 0 ∧ globalRow 2=globalTail 1 ∧ globalRow 3=globalTail 2 := by
  exact ⟨rfl,rfl,rfl⟩

private def tailOrd (b c d : Bool) : ℕ :=
  (if b then testOrd 0 else 0)+((if c then testOrd 1 else 0)+(if d then testOrd 2 else 0))

private theorem even_tail (b c d : Bool) : Even (tailOrd b c d) := by
  cases b <;> cases c <;> cases d <;>
    norm_num [tailOrd,testOrd,even_iff_two_dvd] <;> decide

set_option maxHeartbeats 1800000 in
theorem unit_and_contact_bits {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : LocalScalarSquare (globalEmbedding θ hθ P hp (unitProd θ hθ e)*
      pointProd (fun i => algebraMap LocalOrder LocalField (contact i (w i))) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := globalEmbedding θ hθ P hp
  let A (i : Fin 4) := j (Smooth.unitVal 0 θ hθ i)
  let T (i : Fin 3) := algebraMap LocalOrder LocalField (contact i (w i))
  let tX := ((pick (e 1) (A 1)*pick (e 2) (A 2))*(pick (e 3) (A 3)*pick b (T 0)))*
    (pick c (T 1)*pick d (T 2))
  let n := tailMask (e 1) (e 2) (e 3) b c d
  have hv (i : Fin 4) : Witness (globalOrd i) (globalRow i) (A i) := by
    change Witness _ _ (j _)
    rw [show j (Smooth.unitVal 0 θ hθ i)=_ from value_global_mark θ hθ P hp i]
    exact global_num_witness i
  have ht (i : Fin 3) : Witness (testOrd i) (testRows i) (T i) := test_contact_witness i (w i)
  have hr := (((hv 1).choose (e 1)).mul ((hv 2).choose (e 2))).mul
    (((hv 3).choose (e 3)).mul ((ht 0).choose b))
  have hrt := hr.mul (((ht 1).choose c).mul ((ht 2).choose d))
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := tailBits (e 1) (e 2) (e 3) b c d
  have hre : Witness (tailOrd b c d) (selected n) tX := by
    have hO (y : Bool) : (if y then (0:ℕ) else 0)=0 := by cases y <;> rfl
    rw [selected,a0,a1,a2,a3,a4,a5]
    rw [global_tail_row.1,global_tail_row.2.1,global_tail_row.2.2] at hrt
    have h1 : globalOrd 1=0 := rfl
    have h2 : globalOrd 2=0 := rfl
    have h3 : globalOrd 3=0 := rfl
    simpa only [h1,h2,h3,hO,zero_add,tailOrd,tX,pick] using hrt
  have heq : j (unitProd θ hθ e)*pointProd T b c d=pick (e 0) (A 0)*tX := by
    rw [unitProd,Fin.prod_univ_four]
    simp only [pointProd,tX,A,map_mul,apply_ite j,map_one,pick]
    ring
  rw [heq] at h
  have hwhole := ((hv 0).choose (e 0)).mul hre
  obtain ⟨v,hv,_,hval⟩ := hwhole.factored
  change pick (e 0) (A 0)*tX=algebraMap LocalOrder LocalField
    (v*pi^((if e 0 then globalOrd 0 else 0)+tailOrd b c d)) at hval
  have hp0 : Even ((if e 0 then globalOrd 0 else 0)+tailOrd b c d) :=
    (strip_to_four _ hv _ (hval ▸ h)).1
  have he0 : e 0=false := by
    have hzero : globalOrd 0=1 := rfl
    by_cases he : e 0=true
    · rw [if_pos he,hzero] at hp0
      obtain ⟨r,hr⟩ := hp0
      obtain ⟨s,hs⟩ := even_tail b c d
      omega
    · cases h0:e 0 with
      | false => rfl
      | true => exact (he h0).elim
  rw [he0] at h
  simp only [pick,Bool.false_eq_true,ite_false,one_mul] at h
  have hn := (witness_tail_even n _ _ hre h).2
  have h0 : n.val.testBit 0=false := by rw [hn];decide
  have h1 : n.val.testBit 1=false := by rw [hn];decide
  have h2 : n.val.testBit 2=false := by rw [hn];decide
  have h3 : n.val.testBit 3=false := by rw [hn];decide
  have h4 : n.val.testBit 4=false := by rw [hn];decide
  have h5 : n.val.testBit 5=false := by rw [hn];decide
  exact ⟨a3.symm.trans h3,a4.symm.trans h4,a5.symm.trans h5,fun i=>by
    fin_cases i
    · exact he0
    · exact a0.symm.trans h0
    · exact a1.symm.trans h1
    · exact a2.symm.trans h2⟩

set_option maxHeartbeats 1800000 in
theorem remove_global_square {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 0))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (q : ℚ) (hq : q≠0) (x z : K) (hx : x≠0)
    (hxval : x=(q:K)*unitProd θ hθ e*z^2)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : LocalScalarSquare (globalEmbedding θ hθ P hp x*pointProd (fun i => quotientContact i (w i)) b c d)) :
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
end FctCubeSeven.C7.Dyadic

end

section

/-! Refine the C7 fixed-period mod-two index by the three actual local
sources. The global kernel vanishes by reflection along the single
dyadic embedding orbit, not by an extra rank assumption. -/
namespace FctCubeSeven.C7.Dyadic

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
theorem roots_to_scalar (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 0)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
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
theorem rank_four (m : C7Pair θ ζ φ) (hz : IsPrimitiveRoot ζ 7)
    (hθ : θ^8=value θ (Smooth.original 0)) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record7_registered
  have hH := m.localRep.above record7_registered
  have hζ := hz.map_of_injective φ.injective
  have hOrb (i l : Idx) : ∃ g : Gal(L/ℚ_[2]), (m.u g).label i=l := by
    obtain ⟨s,rfl⟩ := m.loc.surjective i
    obtain ⟨t,rfl⟩ := m.loc.surjective l
    obtain ⟨g,hg⟩ := label_transitive θ hθ P hp hd L s t
    exact ⟨g,(m.local_action hz g s).trans (congrArg m.loc hg)⟩
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.local_index hζ m.localRep.unit
    record7.anchor hH m.u hOrb H (fun _=>Iff.rfl)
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
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record7.anchor hG
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 0 θ hθ P hp hd)
  obtain ⟨q,hq,e,_,v,hxval⟩ := Smooth.global_of_class 0 θ hθ P hp hd
    (Smooth.smooth_class 0 θ hθ P hp hd Smooth.field7_covered) x hx hn hvs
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
end FctCubeSeven.C7.Dyadic

end
