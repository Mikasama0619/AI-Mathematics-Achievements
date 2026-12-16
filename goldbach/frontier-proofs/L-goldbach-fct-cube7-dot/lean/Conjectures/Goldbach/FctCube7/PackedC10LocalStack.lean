import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube7.ReductionRank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.FctCube7.PackedC10Coefficients
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Conjectures.Goldbach.FctCube7.PackedC10Square
import Conjectures.Goldbach.FctCube7.SmoothUnits

section JoinC10DyadicAwayDraft

/-! The two C10 dyadic test charts are away from the Hessian zeros
    and from the denominator of the contact-cubic presentation. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Octic Octic.Pull Matrix Cyclic.Family KleinTensor
open scoped Classical

noncomputable section

variable {L:Type} [Field L] [CharZero L]

def F10 (x y z:L) : L :=
  x^3*y-x^3*z+3*x^2*z^2+3*x*y^2*z+3*x*y*z^2+3*x*z^3-y^4+y^3*z+3*y^2*z^2-12*y*z^3+3*z^4

def H10 (x y z:L) : Pull.M L :=
  sym (6*x*y-6*x*z+6*z^2) (6*x*z-12*y^2+6*y*z+6*z^2) (6*x^2+6*x*y+18*x*z+6*y^2-72*y*z+36*z^2) (3*x^2+6*y*z+3*z^2) (-3*x^2+12*x*z+3*y^2+6*y*z+9*z^2) (6*x*y+6*x*z+3*y^2+12*y*z-36*z^2)

theorem form_eq10 (v:Pull.V L) : record10.form v=F10 (v 0) (v 1) (v 2) := by
  norm_num [KleinTensor.Entry.form,Form4.val,record10,F10]
  ring

theorem hess_eq10 {t:L} {N:Pull.M L} (hN:record10.Represents t N) (v:Pull.V L) :
    H10 (v 0) (v 1) (v 2)=Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  unfold H10
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (sym _ _ _ _ _ _) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,form_eq10,Pi.add_apply,Pi.sub_apply,form_sym,F10]
  ring

theorem away_charts {t:L} {N:Pull.M L} (hN:record10.Represents t N)
    {x z:L} (hx:x= -1 ∨ x=0) (hf:F10 x 1 z=0) :
    Pull.H (N *ᵥ ![x,1,z])≠0 := by
  intro hh
  have hr := congrArg (fun A:Pull.M L => six A) (hess_eq10 hN ![x,1,z])
  simp only [six_mat,six_D,one_pow,one_mul,hh,mul_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hr
  have he : (H10 x 1 z).det=0 := by
    unfold six at hr
    have h := (div_eq_iff (by norm_num : (54:L)≠0)).mp hr
    simpa using h
  rcases hx with rfl|rfl
  · unfold F10 at hf
    norm_num [H10,det_fin_three,sym] at he
    have h0 : (37042052722416:L)=0 := by linear_combination (-9485800810218*z^5-3597269000562*z^4+13220592603840*z^3+7071304267728*z^2+8294981554080*z-18624388444416)*hf+(-3081806631*z^3+17322136407*z^2-11887240353*z-478528163)*he
    norm_num at h0
  · unfold F10 at hf
    norm_num [H10,det_fin_three,sym] at he
    have h0 : (18496900044:L)=0 := by linear_combination (90661859010*z^5+35581362480*z^4+59928657084*z^3-75709107864*z^2-16509053070*z-18472933224)*hf+(29454795*z^3-114010545*z^2+17185458*z+221915)*he
    norm_num at h0

theorem scale_charts {x z:L} (hx:x= -1 ∨ x=0) (hf:F10 x 1 z=0) :
    record10.scale ![x,1,z]≠0 := by
  intro he
  rcases hx with rfl|rfl
  · unfold F10 at hf
    norm_num [KleinTensor.Entry.scale,Form3.val,record10] at he
    have h0 : (26985035936875133959674883076522822860800:L)=0 := by linear_combination (-5503197609012725704143834674887384584192*z^2-16820217048641014129129606596588835037184*z-3448404899693955103753978197620206325760)*hf+(-31981683*z^3+74909721*z^2+412928895*z-157855729)*he
    norm_num at h0
  · unfold F10 at hf
    norm_num [KleinTensor.Entry.scale,Form3.val,record10] at he
    have h0 : (252913541013305145916070291380477919232:L)=0 := by linear_combination (8022886266890094502521330750235039395840*z^2-125053894080805670010654029956738621440*z-2791386470530323156634204216968748228608)*hf+(46624785*z^3-181978725*z^2+22424598*z+38880973)*he
    norm_num at h0

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicAwayDraft

section JoinC10DyadicHenselDraft

/-! Simple Hensel witnesses for the C10 rational octic root and the two
local quartic samples. They come with integer centres at precision 72. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def f : Fin 3 → ℤ[X] :=
  ![(C ((-12):ℤ)+C ((-24):ℤ)*X^1+C ((112):ℤ)*X^2+C ((-84):ℤ)*X^3+C ((14):ℤ)*X^5+C ((-3):ℤ)*X^7+C ((1):ℤ)*X^8),(C ((-2):ℤ)+C ((-1):ℤ)*X^1+C ((3):ℤ)*X^2+C ((-15):ℤ)*X^3+C ((3):ℤ)*X^4),(C ((-1):ℤ)+C ((1):ℤ)*X^1+C ((3):ℤ)*X^2+C ((-12):ℤ)*X^3+C ((3):ℤ)*X^4)]

def centre : Fin 3 → ℤ := ![5510263557590064685309,6300279108486276125122,2864030884970668728015]

private def g : Fin 3 → ℤ[X] :=
  ![(C ((179977944079654510890925139640396423936603802844764030324966630347002723059584245250924703138369988534388408612638813067913158858219802621711539544705798):ℤ)+C ((1233947235945664109841649783875352915084189447607660693401107370054320629229413078386881221483335016981813960680487358599511549568356269325052835285343341):ℤ)*X^1+C ((3701280079827598451621194700345024493109704068346882504799765574167101648368800326723968229921363475106411466938900541417926835300986092900674594238627840):ℤ)*X^2+C ((6344088920616115769652579181584001635347078142797574472854083284367911728304817134370026996105900056323393014208395354626233712609016101885045045219819520):ℤ)*X^3+C ((6796206880566377490720003206352576791468729136502801749458841652979158234798775503573047810842174183704578128501754776663724602332868420333257650109153280):ℤ)*X^4+C ((4659549112016883920927105665601788443654201642458902608111097116798409225068262580994879873529884516178871970988597884941006309211916778924053372453519360):ℤ)*X^5+C ((1996646650554871932276747802624337296141679014522299506083647391777730951250890920027323753390429690476369315167827140877117570954940726030383071314837504):ℤ)*X^6+C ((488900504727946167884965383012608450849590516491041216692974961654624022377705804773580561592860195593216751518805797021659028697742569844264831836749824):ℤ)*X^7+C ((52374249726338269920211035149241586435466272736689036631732661889538140742474792878132321477214466514414186946040961136147476104734166288853256441430016):ℤ)*X^8),(C ((1000923129468720827093145274203406387487052900122572474663225875006):ℤ)+C ((3000962819037862579266409197024609395838201213145344042446102371127):ℤ)*X^1+C ((3374052003634326781586663343869054284483880763290094013946580172800):ℤ)*X^2+C ((1686011028935737406871425459601170498419384904209182464042581622784):ℤ)*X^3+C ((315936875005671560093754083051011296956685286201647333762932932608):ℤ)*X^4),(C ((42743723796278986624527209866692637444919126663230499363568283934):ℤ)+C ((281912502644890675673568042349549557885942806067847613686418960491):ℤ)*X^1+C ((697248497167882002869648459747519445764150377105299702970526466048):ℤ)*X^2+C ((766440276077436624872945258263311698056609253199347950232574885888):ℤ)*X^3+C ((315936875005671560093754083051011296956685286201647333762932932608):ℤ)*X^4)]

private def constant : Fin 3 → ℤ := ![179977944079654510890925139640396423936603802844764030324966630347002723059584245250924703138369988534388408612638813067913158858219802621711539544705798,1000923129468720827093145274203406387487052900122572474663225875006,42743723796278986624527209866692637444919126663230499363568283934]

private def linear : Fin 3 → ℤ := ![1233947235945664109841649783875352915084189447607660693401107370054320629229413078386881221483335016981813960680487358599511549568356269325052835285343341,3000962819037862579266409197024609395838201213145344042446102371127,281912502644890675673568042349549557885942806067847613686418960491]

private theorem scaled (j:Fin 3) :
    (f j).comp (C (centre j)+C ((2:ℤ)^72)*X)=C ((2:ℤ)^72)*g j := by
  fin_cases j <;> simp [f,g,centre,add_comp,mul_comp,pow_comp] <;> ring

private theorem g0 (j:Fin 3) : (g j).aeval (0:ℤ_[2])=(constant j:ℤ_[2]) := by
  fin_cases j <;> simp [g,constant,map_ofNat]

private theorem g1 (j:Fin 3) : (g j).derivative.aeval (0:ℤ_[2])=(linear j:ℤ_[2]) := by
  fin_cases j <;> simp [g,linear,derivative_mul,derivative_pow,map_ofNat]

private theorem lift_near (F G:ℤ[X]) (d a b:ℤ)
    (hG:F.comp (C d+C ((2:ℤ)^72)*X)=C ((2:ℤ)^72)*G)
    (h0:G.aeval (0:ℤ_[2])=(a:ℤ_[2]))
    (h1:G.derivative.aeval (0:ℤ_[2])=(b:ℤ_[2]))
    (ha:(2:ℤ)∣a) (hb:¬ (2:ℤ)∣b) :
    ∃ w:ℤ_[2],F.aeval ((d:ℤ_[2])+2^72*w)=0 := by
  have hB : ‖(b:ℤ_[2])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd b).mp hb))
  have h : ‖G.aeval (0:ℤ_[2])‖ < ‖G.derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [h0,h1,hB,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd a).mpr ha
  obtain ⟨w,hw,_⟩ := hensels_lemma h
  have he := congrArg (fun p:ℤ[X] => p.aeval w) hG
  have harg : (C d+C ((2:ℤ)^72)*X : ℤ[X]).aeval w =
      (d:ℤ_[2])+2^72*w := by
    rw [map_add,map_mul,aeval_C,aeval_C,aeval_X]
    change (d:ℤ_[2])+(((2:ℤ)^72:ℤ):ℤ_[2])*w=_
    simp only [Int.cast_pow,Int.cast_ofNat]
  rw [aeval_comp,harg,map_mul,hw,mul_zero] at he
  exact ⟨w,he⟩

private theorem constant_even (j:Fin 3) : (2:ℤ)∣constant j := by
  fin_cases j <;> decide +kernel

private theorem linear_odd (j:Fin 3) : ¬ (2:ℤ)∣linear j := by
  fin_cases j <;> decide +kernel

theorem root_near (j:Fin 3) :
    ∃ w:ℤ_[2], (f j).aeval ((centre j:ℤ_[2])+2^72*w)=0 :=
  lift_near (f j) (g j) (centre j) (constant j) (linear j) (scaled j) (g0 j) (g1 j)
    (constant_even j) (linear_odd j)

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicHenselDraft

section JoinSmoothPairDraft

/-! Paired global and dyadic models for C10. This stage uses the
actual registered curve and is independent of the arithmetic
classification and the separate odd-prime reduction grids. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]

structure C10Pair (θ:𝓞 K) (ζ:k) (φ:k→ₐ[ℚ]L) where
  N : Pull.M k
  t : k
  lab : (K→ₐ[ℚ]k)≃Idx
  loc : (K→ₐ[ℚ]L)≃Idx
  globalRep : record10.Represents t N
  localRep : record10.Represents (φ t) (N.map φ)
  globalLabels : ∀ t, record10.Linked 9 ζ N (t (θ:K)) (lab t)
  localLabels : ∀ t, record10.Linked 9 (φ ζ) (N.map φ) (t (θ:K)) (loc t)
  labelAgreement : ∀ t, loc (φ.comp t)=lab t
  s : ∀ g:Gal(k/ℚ), Motion ζ g (Cyclic.Passport.move N g)
  u : ∀ g:Gal(L/ℚ_[2]), Motion (φ ζ) (restrictionQ g) (Cyclic.Passport.move (N.map φ) (restrictionQ g))

theorem c10_pair (θ:𝓞 K) (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) {ζ:k} (hz:IsPrimitiveRoot ζ 7)
    (φ:k→ₐ[ℚ]L) : Nonempty (C10Pair θ ζ φ) := by
  have hθ' : (θ:K)^8=C5.Octic.Row.value (θ:K) record10.T := by
    rw [show record10.T=Smooth.original 3 from rfl]
    simpa only [map_pow,C5.Octic.Row.value_map] using
      congrArg (algebraMap (𝓞 K) K) hθ
  obtain ⟨N,t,lab,loc,hN,hL,hG,hD,hC⟩ := record10_registered.paired record10_ok hθ' P hp hd hz φ
  let s := fun g:Gal(k/ℚ) => Classical.choice (motions hz (hN.compatible record10_registered)
    hN.unit record10.anchor (hN.above record10_registered) g)
  let u := fun g:Gal(L/ℚ_[2]) => Classical.choice
    (motions (hz.map_of_injective φ.injective) (hL.compatible record10_registered)
      hL.unit record10.anchor (hL.above record10_registered) (restrictionQ g))
  exact ⟨⟨N,t,lab,loc,hN,hL,hG,hD,hC,s,u⟩⟩

variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem C10Pair.global_action (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(k/ℚ)) (t:K→ₐ[ℚ]k) : (m.s g).label (m.lab t)=m.lab (g.toAlgHom.comp t) :=
  Entry.Linked.motion record10_registered record10_ok hz m.globalRep m.globalLabels g (m.s g) t

theorem C10Pair.local_action (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (g:Gal(L/ℚ_[2])) (t:K→ₐ[ℚ]L) :
    (m.u g).label (m.loc t)=m.loc (translate g t) :=
  Entry.Linked.motion record10_registered record10_ok
    (hz.map_of_injective φ.injective)
    m.localRep m.localLabels (restrictionQ g) (m.u g) t

theorem C10Pair.restrict [IsAlgClosure ℚ k] (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7) :
    Nonempty (Restriction φ (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label)
      restrictionQ (fun g=>(m.u g).label)) := by
  obtain ⟨r,hr,hr'⟩ := restrict_motion hz m.globalRep.unit record10.anchor
    (m.globalRep.above record10_registered) φ restrictionQ m.s m.u
  exact ⟨⟨r,hr,hr'⟩⟩


end
end FctCubeSeven.GridFrames

end JoinSmoothPairDraft

section JoinC10DyadicSourcesDraft

/-! Construct the two actual invariant degree-zero divisors of C10 and
identify their ordered products with the indicated contact cubics. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Matrix Octic Octic.Pull NumberField Cyclic.Special KleinDiv.Fibre KleinTensor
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

omit [Algebra ℚ_[2] L] [IsAlgClosed L] in
private theorem form_base : record10.form (base (L:=L))=0 := by
  rw [base,record10.form_eq,record10_registered.agrees,record10_registered.on_curve,Rat.cast_zero]

omit [Algebra ℚ_[2] L] [IsAlgClosed L] in
private theorem scale_base_nonzero : record10.scale (base (L:=L))≠0 := by
  have h : record10.scale (base (L:=L))=(record10.scale record10.anchor:ℚ) := by
    simp only [base,KleinTensor.Entry.scale,Form3.val,incl]
    push_cast
    rfl
  rw [h]
  exact_mod_cast record10_scale_anchor

omit [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L] in
private theorem cub_base (t:L) : record10.cub t (base (L:=L))=(record10.W:L) := by
  rw [base,Entry.anchor_eq]
  norm_num [KleinTensor.embed,Entry.cub,Form3.val,C5.Octic.Row.value,record10]

omit [IsAlgClosed L] in
private theorem source_form {b:Bool} {z:ℤ_[2]}
    (h:(f (if b then 2 else 1)).aeval z=0) : F10 (localX (L:=L) b) 1 (algebraMap ℚ_[2] L (z:ℚ_[2]))=0 := by
  let g := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  have hh := congrArg g h
  change F10 (localX (L:=L) b) 1 (g z)=0
  cases b <;>
    norm_num [f,F10,localX,map_ofNat] at hh ⊢ <;>
    linear_combination hh

omit [IsAlgClosed L] in
private theorem fixed_point (g:Gal(L/ℚ_[2])) (b:Bool) (z:ℤ_[2]) :
    restrictionQ g ∘ sourcePoint (L:=L) b z=sourcePoint (L:=L) b z := by
  funext i
  fin_cases i
  · cases b <;> simp [Function.comp_apply,sourcePoint,localX]
  · simp [Function.comp_apply,sourcePoint]
  · exact g.commutes (z:ℚ_[2])

omit [IsAlgClosed L] in
private theorem fixed_base (g:Gal(L/ℚ_[2])) :
    restrictionQ g ∘ (base (L:=L))=base (L:=L) := by
  funext i
  exact map_ratCast (restrictionQ g) _

omit [IsAlgClosed k] in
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
  have hXclean : Cyclic.Family.Clean (N *ᵥ X) := (hN.quartic X).trans hX
  have hYclean : Cyclic.Family.Clean (N *ᵥ Y) := (hN.quartic Y).trans hY
  refine ⟨?_,source_weight N X Y,?_,cubX,?_⟩
  · intro v hv
    simp only [relativeSource,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨hXclean,hXH⟩
    · exact ⟨hYclean,hYH⟩
  · intro g
    have h1 : restrictionQ g ∘ X=X := fixed_point g b z
    have h2 : restrictionQ g ∘ Y=Y := fixed_base g
    change push (Cyclic.Passport.move N (restrictionQ g)) (relativeSource N X Y)=relativeSource N X Y
    have hx := Cyclic.Passport.move_vec (restrictionQ g) hN.unit X
    have hy := Cyclic.Passport.move_vec (restrictionQ g) hN.unit Y
    rw [h1] at hx
    rw [h2] at hy
    simp [relativeSource,push,hx,hy]
  intro s t hst
  have he := sourceContact hη (m.loc.injective.ne hst) hN (m.localLabels s)
    (m.localLabels t) hreg record10_scale_anchor X Y hX hY hXH hYH hXS hYS
  have hW : (record10.W:L)≠0 := by exact_mod_cast record10_ok.nz.1
  change dpair (φ ζ) (m.loc s) (m.loc t) D = _
  change dpair (φ ζ) (m.loc s) (m.loc t) (relativeSource N X Y) = _
  refine he.trans ?_
  rw [show Y=base from rfl,cub_base,cub_base,div_div_div_cancel_right₀ hW]

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicSourcesDraft

section JoinC10DyadicNormDraft

/-! The C10 septic Newton edge and distinct norms in its weighted power basis. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem short_sum {L:Type*} [NormedField L] [IsUltrametricDist L]
    {ι:Type*} {z:ι→L} {s:Finset ι} {r:ℝ} (hr:0<r) (h:∀ i∈s, ‖z i‖<r) :
    ‖∑ i∈s,z i‖<r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj))))

private theorem tail_bound {r c:ℝ} (hr:0≤r) (_hc:0≤c)
    {n:ℕ} (hn:0<n) (hn':n<7)
    (hlo:n≤3 → c≤1/4) (hhi:3<n → c≤1/2) :
    c*r^n<max (r^7) (1/4) := by
  have hc1 : c≤1 := by by_cases h:n≤3 <;> first | linarith [hlo h] | linarith [hhi (by omega)]
  by_cases hr1:1<r
  · exact ((mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr _)).trans_lt
      (by simpa using pow_lt_pow_right₀ hr1 hn')).trans_le (le_max_left _ _)
  have hr1' : r≤1 := le_of_not_gt hr1
  by_cases hs:r^7≤(1/4:ℝ)
  · have hlt : r<1 := by
      rcases hr1'.lt_or_eq with h|h
      · exact h
      rw [h,one_pow] at hs
      linarith
    have h1 : r^n<1 := pow_lt_one₀ hr hlt (Nat.ne_of_gt hn)
    by_cases has:n≤3
    · exact ((mul_le_mul_of_nonneg_right (hlo has) (pow_nonneg hr _)).trans_lt
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (by norm_num : (0:ℝ)<1/4))).trans_le
          (le_max_right _ _)
    have h8 : r^8<1/4 := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hs hr).trans_lt (by nlinarith)
    have h4 : r^4<1/2 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw [←pow_mul,show 4*2=8 by decide]
      nlinarith
    have hN := (pow_le_pow_of_le_one hr hr1' (by omega : 4≤n)).trans_lt h4
    exact ((mul_le_mul_of_nonneg_right (hhi (by omega)) (pow_nonneg hr _)).trans_lt
      (by nlinarith)).trans_le (le_max_right _ _)
  have hs' : (1/4:ℝ)<r^7 := lt_of_not_ge hs
  by_cases has:n≤3
  · have hm : c*r^n≤1/4 := by
      calc
        _ ≤ (1/4)*r^n := mul_le_mul_of_nonneg_right (hlo has) (pow_nonneg hr _)
        _ ≤ 1/4 := by simpa using
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1') (by norm_num : (0:ℝ)≤1/4)
    exact (hm.trans_lt hs').trans_le (le_max_left _ _)
  have h6 := hs'.trans_le (pow_le_pow_of_le_one hr hr1' (by decide : (6:ℕ)≤7))
  have h3 : (1/2:ℝ)<r^3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hr _)
    rw [←pow_mul,show 3*2=6 by decide]
    nlinarith
  have hp : 1/2<r^(7-n) := h3.trans_le (pow_le_pow_of_le_one hr hr1' (by omega))
  have hr' : 0<r := by
    rcases hr.lt_or_eq with h|h
    · exact h
    rw [←h,zero_pow (by decide : (7:ℕ)≠0)] at hs'
    linarith
  have hh := mul_lt_mul_of_pos_right ((hhi (by omega)).trans_lt hp) (pow_pos hr' n)
  rw [←pow_add,Nat.sub_add_cancel (by omega : n≤7)] at hh
  exact hh.trans_le (le_max_left _ _)

theorem septic_norm {L:Type*} [NormedField L] [IsUltrametricDist L] {t c₀:L}
    (c:Fin 6→L) (h0:‖c₀‖=1/4)
    (hlo:∀ i : Fin 6, i.val < 3 → ‖c i‖≤1/4)
    (hhi:∀ i : Fin 6, 3 ≤ i.val → ‖c i‖≤1/2)
    (h:t^7+c₀+(∑ i:Fin 6,c i*t^(i.val+1))=0) :
    ‖t‖^7=1/4 := by
  have hs : ‖∑ i:Fin 6,c i*t^(i.val+1)‖<max (‖t‖^7) (1/4) := by
    apply short_sum (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_right _ _))
    intro i _
    rw [norm_mul,norm_pow]
    exact tail_bound (n:=i.val+1) (norm_nonneg _) (norm_nonneg _) (by omega) (by omega)
      (fun hi=>hlo i (by omega)) (fun hi=>hhi i (by omega))
  have he : t^7+c₀= -(∑ i:Fin 6,c i*t^(i.val+1)) := eq_neg_of_add_eq_zero_left h
  have hh : ‖t^7+c₀‖<max ‖t^7‖ ‖c₀‖ := by
    simpa only [he,norm_neg,norm_pow,h0] using hs
  simpa only [norm_pow,h0] using IsUltrametricDist.norm_eq_of_add_norm_lt_max hh

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def weight (i:Fin 7) : ℕ := 2*i.val/7
def basisTerm (t:L) (i:Fin 7) : L := t^i.val/(2:L)^weight i

private theorem norm_two : ‖(2:L)‖=1/2 := by
  have h := norm_algebraMap' L (2:ℚ_[2])
  rw [map_ofNat] at h
  rw [h]
  simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))

theorem basis_norm {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) :
    ‖basisTerm t i‖^7 = (2:ℝ)^(7*(weight i:ℤ)-2*(i.val:ℤ)) := by
  unfold basisTerm
  rw [norm_div,norm_pow,norm_pow,norm_two,div_pow,←pow_mul,←pow_mul,Nat.mul_comm i.val 7,
    Nat.mul_comm (weight i) 7,pow_mul _ 7,pow_mul _ 7,ht]
  have h1 : (1/4:ℝ)^i.val=(2:ℝ)^(-2*(i.val:ℤ)) := by
    rw [zpow_mul,zpow_natCast]
    norm_num
  have h2 : (((1:ℝ)/2)^7)^weight i = (2:ℝ)^(-7*(weight i:ℤ)) := by
    rw [zpow_mul,zpow_natCast]
    norm_num
  rw [h1,h2,←zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  ring

theorem summand_norm {t:L} (ht:‖t‖^7=1/4) {a:ℚ_[2]} (ha:a≠0) (i:Fin 7) :
    ‖algebraMap ℚ_[2] L a*basisTerm t i‖^7=
      (2:ℝ)^(7*(-a.valuation+(weight i:ℤ))-2*(i.val:ℤ)) := by
  rw [norm_mul,mul_pow,norm_algebraMap',Padic.norm_eq_zpow_neg_valuation ha,basis_norm ht]
  simp only [Nat.cast_ofNat]
  rw [←zpow_natCast ((2:ℝ)^(-a.valuation)) 7,←zpow_mul,←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  ring

theorem basis_norm_distinct {t:L} (ht:‖t‖^7=1/4) {a b:ℚ_[2]} (ha:a≠0) (hb:b≠0)
    {i j:Fin 7} (hij:i≠j) :
    ‖algebraMap ℚ_[2] L a*basisTerm t i‖≠‖algebraMap ℚ_[2] L b*basisTerm t j‖ := by
  intro h
  have he := congrArg (fun x:ℝ=>x^7) h
  simp only [summand_norm ht ha,summand_norm ht hb] at he
  have hh := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp he
  apply hij
  apply Fin.ext
  have h₁ := i.isLt
  have h₂ := j.isLt
  omega

theorem coefficient_integral {t:L} (ht:‖t‖^7=1/4) {a:Fin 7→ℚ_[2]}
    (h:‖∑ i:Fin 7, algebraMap ℚ_[2] L (a i)*basisTerm t i‖≤1) :
    ∀ i:Fin 7, ‖a i‖≤1 := by
  let z := fun i:Fin 7=>algebraMap ℚ_[2] L (a i)*basisTerm t i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ:Finset (Fin 7))
    (fun i=>‖z i‖) Finset.univ_nonempty
  have hbound : ‖z j‖≤1 := by
    by_contra! hno
    have haj : a j≠0 := by
      intro he
      simp [z,he] at hno
      linarith
    have ht' : ∀ i∈Finset.univ.erase j, ‖z i‖<‖z j‖ := by
      intro i hi
      have hij := (Finset.mem_erase.mp hi).1
      by_cases hi':a i=0
      · simpa [z,hi'] using (show 0<‖z j‖ by linarith)
      exact (hj i (Finset.mem_univ _)).lt_of_ne (basis_norm_distinct ht hi' haj hij)
    have hs := short_sum (show 0<‖z j‖ by linarith) ht'
    have hf := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (Ne.symm hs.ne) (x:=z j)
    have hsum : ‖∑ i:Fin 7,z i‖=‖z j‖ := by
      rw [← Finset.add_sum_erase _ z (Finset.mem_univ j),hf,max_eq_left hs.le]
    exact hno.not_ge (hsum ▸ h)
  intro i
  by_contra! hi
  have ha : a i≠0 := fun he=>by
    simp [he] at hi
    linarith
  have hn : (a i).valuation < 0 := lt_of_not_ge (mt (Padic.norm_le_one_iff_val_nonneg _).mpr hi.not_ge)
  have h7 : ‖z i‖^7≤1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((hj i (Finset.mem_univ _)).trans hbound) 7
  have hr := summand_norm ht ha i
  change ‖z i‖^7=_ at hr
  rw [hr,←zpow_zero (2:ℝ),zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)] at h7
  unfold weight at h7
  have hq := Nat.mod_lt (2*i.val) (by decide : 0<7)
  have hd := Nat.mod_add_div (2*i.val) 7
  omega

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicNormDraft

section JoinC10DyadicBasisDraft

/-! A square root fixed by the stabilizer of the septic root has coordinates
    in the weighted power basis, and bounded norm makes them padic integers. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

theorem in_septic {t u:L} [IsAlgClosure ℚ_[2] L]
    (hf:∀ g:Gal(L/ℚ_[2]), g t=t → g u=u) :
    u ∈ ℚ_[2]⟮t⟯ := by
  rw [←InfiniteGalois.fixedField_fixingSubgroup (ℚ_[2]⟮t⟯),IntermediateField.mem_fixedField_iff]
  intro g hg
  apply hf g
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg t
    (IntermediateField.subset_adjoin ℚ_[2] {t} (Set.mem_singleton t))

theorem weighted_repr {t u:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (ht:g.aeval t=0) (hu:u ∈ ℚ_[2]⟮t⟯) :
    ∃ a:Fin 7→ℚ_[2], u=∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i := by
  have hInt : IsIntegral ℚ_[2] t := ⟨g,hg,ht⟩
  have hu' : u∈(aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L).range := by
    rw [←Algebra.adjoin_singleton_eq_range_aeval,
      ←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic]
    exact hu
  obtain ⟨p,hp⟩ := hu'
  let r:=p %ₘ g
  have hg1 : g≠1 := by
    intro h
    rw [h,natDegree_one] at hd
    omega
  have hrd : r.natDegree<7 := by
    rw [←hd]
    exact natDegree_modByMonic_lt p hg hg1
  have hval : r.aeval t=u := (aeval_modByMonic_eq_self_of_root ht).trans hp
  refine ⟨fun i=>r.coeff i.val*(2:ℚ_[2])^weight i,?_⟩
  have hr := congrArg (aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L) (r.as_sum_range_C_mul_X_pow' hrd)
  rw [hval,map_sum,←Fin.sum_univ_eq_sum_range] at hr
  rw [hr]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul,aeval_C,map_pow,aeval_X,basisTerm,map_ofNat]
  have h2 : (2:L)≠0 := by
    have h := (map_ne_zero (algebraMap ℚ_[2] L)).mpr (show (2:ℚ_[2])≠0 by norm_num)
    simpa only [map_ofNat] using h
  field_simp [h2] <;> ring

theorem weighted_integral_repr {t u:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (ht:g.aeval t=0) (hn:‖t‖^7=1/4) (hu:u∈ℚ_[2]⟮t⟯) (h:‖u‖≤1) :
    ∃ a:Fin 7→ℤ_[2], u=∑ i:Fin 7,algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i := by
  obtain ⟨a,ha⟩ := weighted_repr hg hd ht hu
  have hh : ‖∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i‖≤1 := ha ▸ h
  have hai := coefficient_integral hn hh
  exact ⟨fun i=>⟨a i,hai i⟩,ha⟩

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicBasisDraft

section JoinC10DyadicApproxDraft

/-! Norm errors at most one quarter give exact equality of all seven
    weighted coefficients modulo four. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def expansion (t:L) (a:Fin 7→ℤ_[2]) : L :=
  ∑ i:Fin 7,algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i

abbrev modFour : ℤ_[2]→+* ZMod 4 := PadicInt.toZModPow (p:=2) 2

omit [IsUltrametricDist L] in
private theorem norm_four : ‖(4:L)‖=1/4 := by
  have h := norm_algebraMap' L (2:ℚ_[2])
  rw [map_ofNat] at h
  have hQ : ‖(2:ℚ_[2])‖=1/2 := by
    simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))
  have h2 : ‖(2:L)‖=1/2 := h.trans hQ
  rw [show (4:L)=2^2 by norm_num,norm_pow,h2]
  norm_num

theorem approx_modFour {t:L} {a b:Fin 7→ℤ_[2]} (ht:‖t‖^7=1/4)
    (hn:‖expansion t a-expansion t b‖≤1/4) :
    (modFour ∘ a)=(modFour ∘ b) := by
  let d : Fin 7→ℚ_[2] := fun i => ((a i:ℚ_[2])-(b i:ℚ_[2]))/4
  have he : (∑ i:Fin 7,algebraMap ℚ_[2] L (d i)*basisTerm t i) =
      (expansion t a-expansion t b)/4 := by
    rw [expansion,expansion,←Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [d,map_div₀,map_ofNat,map_sub]
    ring
  have hh : ‖∑ i:Fin 7,algebraMap ℚ_[2] L (d i)*basisTerm t i‖≤1 := by
    rw [he,norm_div,norm_four,div_le_iff₀ (by norm_num)]
    simpa only [one_mul] using hn
  have hC := coefficient_integral ht hh
  funext i
  have hi := hC i
  have hfourQ : ‖(4:ℚ_[2])‖=1/4 := norm_four
  simp only [d,norm_div,hfourQ,div_le_iff₀ (by norm_num : (0:ℝ)<1/4),one_mul] at hi
  have hi' : ‖a i-b i‖≤ (2:ℝ)^(-(2:ℕ):ℤ) := by
    rw [PadicInt.norm_def,PadicInt.coe_sub]
    norm_num at hi ⊢
    exact hi
  change modFour (a i)=modFour (b i)
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hi'

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicApproxDraft

section JoinC10DyadicDiffDraft

/-! Weighted coefficient divisibility gives a certified ambient norm
error for a quotient of two local polynomial evaluations. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem norm_mod_bound {m n:ℕ} (hm:m≤n) {x:ℤ_[2]}
    (h:2^m∣(PadicInt.toZModPow (p:=2) n x).val) : ‖x‖≤(2:ℝ)^(-(m:ℤ)) := by
  have h0 : PadicInt.toZModPow (p:=2) m x=0 := by
    rw [←PadicInt.cast_toZModPow m n hm x,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact h
  have hmem : x ∈ RingHom.ker (PadicInt.toZModPow (p:=2) m) := h0
  rw [PadicInt.ker_toZModPow] at hmem
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hmem

theorem norm_mod_exact {m n:ℕ} (hm:m+1≤n) {x:ℤ_[2]}
    (h:2^m∣(PadicInt.toZModPow (p:=2) n x).val)
    (h':¬2^(m+1)∣(PadicInt.toZModPow (p:=2) n x).val) : ‖x‖=(2:ℝ)^(-(m:ℤ)) := by
  apply le_antisymm (norm_mod_bound (by omega) h)
  by_contra! hlt
  have hle := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one x (-(m:ℤ))).mp hlt
  have he : ‖x‖≤(2:ℝ)^(-((m+1:ℕ):ℤ)) := by
    rw [show -((m+1:ℕ):ℤ) = -(m:ℤ)-1 by omega]
    exact hle
  have hm' := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp he
  rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,
    ←PadicInt.cast_toZModPow (m+1) n hm x,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff] at hm'
  exact h' hm'

variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem norm_t_pow_bound {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) :
    ‖t^i.val‖≤(2:ℝ)^(-(weight i:ℤ)) := by
  have h : ‖(2:L)‖=1/2 := by
    have hh := norm_algebraMap' L (2:ℚ_[2])
    have hp : ‖(2:ℚ_[2])‖=1/2 := by
      simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=2))
    rw [map_ofNat] at hh
    exact hh.trans hp
  have hm := basis_norm ht i
  have hn : (7*(weight i:ℤ)-2*(i.val:ℤ))≤0 := by
    unfold weight
    omega
  have hz : ‖basisTerm t i‖≤1 := by
    by_contra! he
    have hf := one_lt_pow₀ he (by decide : (7:ℕ)≠0)
    rw [hm] at hf
    exact ((zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr hn).not_gt (by simpa using hf)
  rw [basisTerm,norm_div,norm_pow,norm_pow,h,div_le_iff₀ (pow_pos (by norm_num) _),one_mul] at hz
  rw [norm_pow]
  simpa only [zpow_neg,zpow_natCast,inv_pow,one_div] using hz

theorem weighted_error {t:L} (ht:‖t‖^7=1/4) {N:ℕ} (x:Fin 7→ℤ_[2])
    (hw:∀ i, weight i≤N)
    (hx:∀ i, ‖x i‖≤(2:ℝ)^(-((N-weight i:ℕ):ℤ))) :
    ‖∑ i:Fin 7,algebraMap ℚ_[2] L (x i:ℚ_[2])*t^i.val‖≤(2:ℝ)^(-(N:ℤ)) := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (zpow_pos (by norm_num : (0:ℝ)<2) (-(N:ℤ))).le
  intro i _
  rw [norm_mul,norm_algebraMap',PadicInt.norm_coe]
  refine (mul_le_mul (hx i) (norm_t_pow_bound ht i) (norm_nonneg _) ((norm_nonneg _).trans (hx i))).trans ?_
  rw [←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  have h : -((N-weight i:ℕ):ℤ) - (weight i:ℤ)= -(N:ℤ) := by
    rw [Nat.cast_sub (hw i)]
    ring
  rw [←sub_eq_add_neg,h]

theorem compare_ratio {t A B:L} (ht:‖t‖^7=1/4) (hB:B≠0)
    (a:Fin 7→ℤ_[2]) (x:Fin 7→ℤ_[2]) {N:ℕ}
    (hw:∀ i, weight i≤N+2)
    (hx:∀ i, ‖x i‖≤(2:ℝ)^(-((N+2-weight i:ℕ):ℤ)))
    (hNormB:‖B‖=(2:ℝ)^(-(N:ℤ)))
    (hEq:A-B*expansion t a=∑ i:Fin 7,algebraMap ℚ_[2] L (x i:ℚ_[2])*t^i.val) :
    ‖A/B-expansion t a‖≤1/4 := by
  have hb : (A-B*expansion t a)/B=A/B-expansion t a := by field_simp [hB] <;> ring
  rw [←hb,norm_div,hNormB,div_le_iff₀ (zpow_pos (by norm_num : (0:ℝ)<2) (-(N:ℤ))),hEq]
  have hh := weighted_error ht x hw hx
  convert hh using 1
  rw [show (1/4:ℝ)=(2:ℝ)^(-2:ℤ) by norm_num,←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  push_cast
  ring

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicDiffDraft

section JoinSepticCompanionDraft

/-! Ring-generic companion operation, so the integral recurrence is the
same operation in the ambient dyadic field and in its finite quotient. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

abbrev Row7 (R:Type*) := Fin 7→R

def eval7 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (a:Row7 R) :=
  ∑ i:Fin 7,ι (a i)*t^i.val

def step7 {R:Type*} [CommRing R] (c v:Row7 R) : Row7 R :=
  ![-v 6*c 0,v 0-v 6*c 1,v 1-v 6*c 2,v 2-v 6*c 3,
    v 3-v 6*c 4,v 4-v 6*c 5,v 5-v 6*c 6]

theorem step7_map {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (c v:Row7 R) :
    ι ∘ step7 c v=step7 (ι ∘ c) (ι ∘ v) := by
  funext i
  fin_cases i <;> simp [step7]

theorem eval_step7 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (c v:Row7 R)
    (h:t^7+eval7 ι t c=0) : eval7 ι t (step7 c v)=t*eval7 ι t v := by
  simp [eval7,step7,Fin.sum_univ_seven] at h ⊢
  linear_combination -(ι (v 6))*h

def power7 {R:Type*} [CommRing R] (c:Row7 R) : ℕ→Row7 R
  | 0 => ![1,0,0,0,0,0,0]
  | n+1 => step7 c (power7 c n)

theorem power7_map {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (c:Row7 R) (n:ℕ) :
    ι ∘ power7 c n=power7 (ι ∘ c) n := by
  induction n with
  | zero =>
    funext i
    fin_cases i <;> simp [power7]
  | succ n ih => rw [power7,power7,step7_map,ih]

theorem eval_power7 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (c:Row7 R)
    (h:t^7+eval7 ι t c=0) (n:ℕ) : eval7 ι t (power7 c n)=t^n := by
  induction n with
  | zero =>
    simp [eval7,power7,Fin.sum_univ_succ]
  | succ n ih => rw [power7,eval_step7 ι t c _ h,ih,pow_succ']

def mul7 {R:Type*} [CommRing R] (c v w:Row7 R) : Row7 R :=
  fun j=>∑ a:Fin 7, ∑ b:Fin 7, v a*w b*power7 c (a.val+b.val) j

theorem mul7_map {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (c v w:Row7 R) :
    ι ∘ mul7 c v w=mul7 (ι ∘ c) (ι ∘ v) (ι ∘ w) := by
  funext j
  simp only [mul7,Function.comp_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  exact congrFun (power7_map ι c (a.val+b.val)) j

theorem eval_mul7 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (c v w:Row7 R)
    (h:t^7+eval7 ι t c=0) : eval7 ι t (mul7 c v w)=eval7 ι t v*eval7 ι t w := by
  calc
    _ = ∑ a:Fin 7, ∑ b:Fin 7,ι (v a)*ι (w b)*eval7 ι t (power7 c (a.val+b.val)) := by
      simp only [eval7,mul7,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [eval_power7 ι t c h]
      rw [eval7,eval7,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_add]
      ring

end FctCubeSeven.GridFrames.C10Dyadic

end JoinSepticCompanionDraft

section JoinC10DyadicGeneratorBridgeDraft

/-! Apply the exact finite division certificate to any actual septic
root and dyadic inputs with the prescribed 72 low bits. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev modData : ℤ_[2]→+*Base := PadicInt.toZModPow (p:=2) 72

private theorem step_match (v:Vec) : step7 septic v=mulT v := by
  funext j
  fin_cases j <;> simp [step7,mulT]

theorem power_mod (n:ℕ) (hn:n<13) : power7 septic n=smallPowers ⟨n,hn⟩ := by
  induction n with
  | zero => exact small_zero.symm
  | succ n ih =>
    rw [power7,ih (by omega),step_match]
    exact small_succ ⟨n,by omega⟩

private theorem product_mod (v w:Vec) : mul7 septic v w=product v w := by
  funext k
  unfold mul7 product
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [power_mod (a.val+b.val) (by omega)]

def binaryP {R:Type*} [CommRing R] (c:Row7 R) : ℕ→Row7 R
  | 0 => power7 c 1
  | j+1 => mul7 c (binaryP c j) (binaryP c j)

private theorem binary_map {R S:Type*} [CommRing R] [CommRing S] (g:R→+*S) (c:Row7 R) (j:ℕ) :
    g ∘ binaryP c j=binaryP (g ∘ c) j := by
  induction j with
  | zero => exact power7_map g c 1
  | succ j ih => rw [binaryP,binaryP,mul7_map,ih]

private theorem binary_mod (j:ℕ) (hj:j≤6) :
    binaryP septic j=largePowers ⟨j,by omega⟩ := by
  induction j with
  | zero =>
    rw [binaryP,power_mod 1 (by decide)]
    exact large_one.symm
  | succ j ih =>
    rw [binaryP,ih (by omega),product_mod]
    exact large_twice ⟨j,by omega⟩

def mon120 {R:Type*} [CommRing R] (c:Row7 R) : Row7 R :=
  mul7 c (mul7 c (mul7 c (binaryP c 6) (binaryP c 5)) (binaryP c 4)) (binaryP c 3)

private theorem mon_mod : mon120 septic=largePowers 9 := by
  rw [mon120,binary_mod 6 (by decide),binary_mod 5 (by decide),binary_mod 4 (by decide),
    binary_mod 3 (by decide),product_mod _ _,product_mod _ _,product_mod _ _]
  change product (product (product (largePowers 6) (largePowers 5)) (largePowers 4)) (largePowers 3)=largePowers 9
  rw [large_sum₁,large_sum₂,large_sum₃]

def low {R:Type*} [CommRing R] (c:Row7 R) (P:Fin 8→R) : Row7 R :=
  fun j=>∑ i:Fin 8,P i*power7 c i.val j

def high {R:Type*} [CommRing R] (c:Row7 R) (P:Fin 8→R) (i:Fin 5) : Row7 R :=
  if i=3 then mul7 c (mon120 c) (low c P)
  else if i=4 then mul7 c (binaryP c 3) (low c P) else low c P

private theorem low_map {R S:Type*} [CommRing R] [CommRing S]
    (g:R→+*S) (c:Row7 R) (P:Fin 8→R) :
    g ∘ low c P=low (g ∘ c) (g ∘ P) := by
  funext j
  simp only [low,Function.comp_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact congrFun (power7_map g c i.val) j

private theorem high_map {R S:Type*} [CommRing R] [CommRing S]
    (g:R→+*S) (c:Row7 R) (P:Fin 8→R) (i:Fin 5) :
    g ∘ high c P i=high (g ∘ c) (g ∘ P) i := by
  unfold high
  by_cases h:i=3
  · simp only [ite_eq_left h,mon120,mul7_map,binary_map,low_map]
  by_cases h':i=4
  · simp only [ite_eq_right h,ite_eq_left h',mul7_map,binary_map,low_map]
  simp only [ite_eq_right h,ite_eq_right h',low_map]

theorem high_spec (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    modData ∘ high c P i=highEval i := by
  rw [high_map,hc,hP]
  have hl : low septic (poly i)=lowEval i := by
    funext j
    unfold low lowEval
    apply Finset.sum_congr rfl
    intro a _
    rw [power_mod a.val (by omega)]
  by_cases h:i=3
  · simp only [high,highEval,ite_eq_left h,mon_mod,product_mod,hl]
  by_cases h':i=4
  · have hb : binaryP septic 3=largePowers 3 := binary_mod 3 (by decide)
    simp only [high,highEval,ite_eq_right h,ite_eq_left h',hb,product_mod,hl]
  simp only [high,highEval,ite_eq_right h,ite_eq_right h',hl]

variable {L:Type*} [NormedField L]

def rawHop (i:Fin 5) : ℕ := if i=3 then 120 else if i=4 then 8 else 0

private theorem eval_binary {R:Type*} [CommRing R] (ι:R→+*L) (t:L) (c:Row7 R)
    (ht:t^7+eval7 ι t c=0) (j:ℕ) :
    eval7 ι t (binaryP c j)=t^(2^j) := by
  induction j with
  | zero => simp only [binaryP,pow_zero,eval_power7 ι t c ht]
  | succ j ih =>
    rw [binaryP,eval_mul7 ι t c _ _ ht,ih,←pow_add,pow_succ,Nat.mul_two]

theorem high_eval {R:Type*} [CommRing R] (ι:R→+*L) (t:L) (c:Row7 R)
    (ht:t^7+eval7 ι t c=0) (P:Fin 8→R) (i:Fin 5) :
    eval7 ι t (high c P i) = t^(rawHop i)*(∑ k:Fin 8,ι (P k)*t^k.val) := by
  have hl : eval7 ι t (low c P)=∑ k:Fin 8,ι (P k)*t^k.val := by
    simp only [eval7,low,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc]
    rw [←Finset.mul_sum]
    exact congrArg (ι (P k)*·) (eval_power7 ι t c ht k.val)
  by_cases h:i=3
  · rw [high,rawHop,ite_eq_left h,ite_eq_left h,eval_mul7 ι t c _ _ ht,hl]
    simp only [mon120,eval_mul7 ι t c _ _ ht,eval_binary ι t c ht,←pow_add]
    rfl
  by_cases h':i=4
  · rw [high,rawHop,ite_eq_right h,ite_eq_right h,ite_eq_left h',ite_eq_left h',eval_mul7 ι t c _ _ ht,hl,
      eval_binary ι t c ht]
    rfl
  rw [high,rawHop,ite_eq_right h,ite_eq_right h,ite_eq_right h',ite_eq_right h',hl,pow_zero,one_mul]

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicGeneratorBridgeDraft

section JoinC10DyadicOrbitDraft

/-! Orbit of the roots on a simple-plus-septic factorization, proved by
distinct powers of the dyadic norm, not by counting approximate roots. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial Octic Octic.Flex Cyclic.Special C5.Realization
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

section
variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem sum_short {ι:Type} (s:Finset ι) (x:ι→L) (r:ℝ) (hr:0<r)
    (h:∀ i∈s,‖x i‖<r) : ‖∑ i∈s,x i‖<r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj))))

theorem weighted_sum_faithful {t:L} (ht:‖t‖^7=1/4)
    (a:Fin 7→ℚ_[2])
    (h:∑ i:Fin 7,algebraMap ℚ_[2] L (a i)*basisTerm t i=0) : ∀ i, a i=0 := by
  let Z:=fun i:Fin 7=>algebraMap ℚ_[2] L (a i)*basisTerm t i
  have ht0 : t≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : (7:ℕ)≠0)] at ht
    norm_num at ht
  have hnon (i:Fin 7) (hi:a i≠0) : Z i≠0 := by
    apply mul_ne_zero ((map_ne_zero (algebraMap ℚ_[2] L)).mpr hi)
    exact div_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (by norm_num))
  intro i
  by_contra hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ:Finset (Fin 7))
    (fun i=>‖Z i‖) Finset.univ_nonempty
  have hjp := (norm_pos_iff.mpr (hnon i hi)).trans_le (hj i (Finset.mem_univ _))
  have hja : a j≠0 := by intro h; simp [Z,h] at hjp
  have ht' : ∀ i∈Finset.univ.erase j, ‖Z i‖<‖Z j‖ := by
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    by_cases hka:a k=0
    · simpa [Z,hka] using hjp
    exact (hj k (Finset.mem_univ _)).lt_of_ne (basis_norm_distinct ht hka hja hkj)
  have hs := sum_short (Finset.univ.erase j) Z ‖Z j‖ hjp ht'
  have hr := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne.symm
  have hsum : ‖∑ i:Fin 7,Z i‖=‖Z j‖ := by
    rw [←Finset.add_sum_erase _ Z (Finset.mem_univ j),hr,max_eq_left hs.le]
  change (∑ i:Fin 7,Z i)=0 at h
  rw [h,norm_zero] at hsum
  exact hjp.ne' hsum.symm

theorem septic_minpoly {t:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (hroot:g.aeval t=0) (ht:‖t‖^7=1/4) : minpoly ℚ_[2] t=g := by
  let p := minpoly ℚ_[2] t
  have hInt : IsIntegral ℚ_[2] t := ⟨g,hg,hroot⟩
  have hm : p.Monic := minpoly.monic hInt
  have hp : p ∣ g := minpoly.dvd ℚ_[2] t hroot
  have h7 : p.natDegree≤7 := (natDegree_le_of_dvd hp hg.ne_zero).trans hd.le
  have h7' : p.natDegree=7 := by
    by_contra hn
    have hlt : p.natDegree<7 := lt_of_le_of_ne h7 hn
    have hr := congrArg (aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L) (p.as_sum_range_C_mul_X_pow' hlt)
    have hroot' : p.aeval t=0 := minpoly.aeval ℚ_[2] t
    rw [hroot',map_sum,←Fin.sum_univ_eq_sum_range] at hr
    let a : Fin 7→ℚ_[2] := fun i=>p.coeff i.val*(2:ℚ_[2])^weight i
    have ha : ∑ i:Fin 7, algebraMap ℚ_[2] L (a i)*basisTerm t i=0 := by
      rw [hr]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a,map_mul,map_pow,map_ofNat,aeval_C,aeval_X,basisTerm]
      field_simp <;> ring
    let i : Fin 7 := ⟨p.natDegree,hlt⟩
    have h0 := weighted_sum_faithful ht a ha i
    have h1 : a i≠0 := mul_ne_zero (by simpa only [i,hm.coeff_natDegree] using
      (show (1:ℚ_[2])≠0 from one_ne_zero)) (pow_ne_zero _ (by norm_num))
    exact h1 h0
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hg hp (hd.trans_le h7'.ge)).symm

end

variable {L:Type} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]
variable {K:Type} [Field K] [NumberField K] [IsAlgClosure ℚ_[2] L]

theorem one_plus_seven {θ:K} (P:PowerBasis ℚ K) (hP:P.gen=θ)
    (τ:(K→ₐ[ℚ] L)≃Idx) {p:Gal(L/ℚ_[2])→Idx→Idx}
    (hPerm:∀ g ρ,p g (τ ρ)=τ (translate g ρ))
    (α:ℚ_[2]) (G:ℚ_[2][X]) (hG:G.Monic) (hd:G.natDegree=7)
    (hNewton:∀ t:L,G.aeval t=0→‖t‖^7=1/4)
    (hsplit:∀ ρ:K→ₐ[ℚ]L, ρ θ=algebraMap ℚ_[2] L α ∨ G.aeval (ρ θ)=0)
    (hA:∃ ρ:K→ₐ[ℚ]L, ρ θ=algebraMap ℚ_[2] L α) :
    ∃ a:Idx, (∀ g,p g a=a) ∧ ∀ i l:Idx,i≠a→l≠a→∃ g,p g i=l := by
  obtain ⟨ρ,hρ⟩ := hA
  refine ⟨τ ρ,?_,?_⟩
  · intro g
    rw [hPerm]
    congr 1
    apply P.algHom_ext
    rw [hP,show translate g ρ θ = g (ρ θ) from rfl,hρ,g.commutes]
  intro i l hi hl
  obtain ⟨s,rfl⟩ := τ.surjective i
  obtain ⟨t,rfl⟩ := τ.surjective l
  have hn (z:K→ₐ[ℚ]L) (hn:τ z≠τ ρ) : G.aeval (z θ)=0 := by
    apply (hsplit z).resolve_left
    intro hh
    apply hn
    congr 1
    apply P.algHom_ext
    rw [hP]
    exact hh.trans hρ.symm
  have h1 := hn s hi
  have h2 := hn t hl
  have hc : IsConjRoot ℚ_[2] (t θ) (s θ) :=
    (septic_minpoly hG hd h2 (hNewton _ h2)).trans
      (septic_minpoly hG hd h1 (hNewton _ h1)).symm
  obtain ⟨g,hg⟩ := hc.exists_algEquiv
  refine ⟨g,?_⟩
  rw [hPerm]
  congr 1
  apply P.algHom_ext
  rw [hP]
  exact hg

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicOrbitDraft

section JoinC10DyadicWeightedProductDraft

/-! The actual power-basis multiplication in the degree-seven field
    reduces to the mod-four law, retaining factors of four first. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def ambient : ℤ_[2]→+*L := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])

def doubled (a:Fin 7→ℤ_[2]) (i:Fin 7) : ℤ_[2] :=
  (2:ℤ_[2])^(1-weight i)*a i

private theorem weight_small (i:Fin 7) : weight i=0 ∨ weight i=1 := by
  unfold weight
  have h:=i.isLt
  omega

private theorem double_exp (t:L) (a:Fin 7→ℤ_[2]) :
    2*expansion t a=eval7 ambient t (doubled a) := by
  rw [expansion,eval7,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (2:L)*((ambient (a j):L)*basisTerm t j)=ambient ((2:ℤ_[2])^(1-weight j)*a j)*t^j.val
  rw [map_mul,map_pow,map_ofNat]
  rcases weight_small j with h|h <;>
    simp [basisTerm,h] <;> field_simp <;> ring

private theorem reweight (t:L) (v:Row7 ℤ_[2]) :
    eval7 ambient t v=expansion t (fun j=>(2:ℤ_[2])^weight j*v j) := by
  rw [expansion,eval7]
  apply Finset.sum_congr rfl
  intro j _
  change (ambient (v j):L)*t^j.val=ambient ((2:ℤ_[2])^weight j*v j)*basisTerm t j
  rw [map_mul,map_pow,map_ofNat]
  rcases weight_small j with h|h <;>
    simp [basisTerm,h] <;> field_simp <;> ring

abbrev mod16 : ℤ_[2]→+*ZMod 16 := PadicInt.toZModPow (p:=2) 4
abbrev reduce4 : ZMod 16→+*ZMod 4 :=
  ZMod.castHom (show (4:ℕ)∣16 by decide) (ZMod 4)

private theorem low_base (x:ℤ_[2]) : low16 (modData x)=mod16 x :=
  PadicInt.cast_toZModPow 4 72 (by decide) x

private theorem low_4 (x:ℤ_[2]) : reduce4 (mod16 x)=modFour x :=
  PadicInt.cast_toZModPow 2 4 (by decide) x

private theorem basis_eq_weights (j:Fin 7) : div2 j=weight j := rfl

theorem product_coordinates {t:L} (ht:‖t‖^7=1/4)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic)
    (hroot:t^7+eval7 ambient t c=0) {a b d:Fin 7→ℤ_[2]}
    (hprod:expansion t d=expansion t a*expansion t b) :
    (modFour ∘ d)=mulFour (modFour ∘ a) (modFour ∘ b) := by
  let raw := mul7 c (doubled a) (doubled b)
  have he : (4:L)*expansion t d=eval7 ambient t raw := by
    rw [hprod,show (4:L)=2*2 by norm_num,mul_mul_mul_comm,double_exp,double_exp]
    exact (eval_mul7 ambient t c _ _ hroot).symm
  have hf : expansion t (fun j => (4:ℤ_[2])*d j)=
      expansion t (fun j => (2:ℤ_[2])^weight j*raw j) := by
    rw [←reweight]
    simpa only [expansion,PadicInt.coe_mul,show ((4:ℤ_[2]):ℚ_[2])=(4:ℚ_[2]) from rfl,
      map_mul,map_ofNat,Finset.mul_sum,mul_assoc] using he
  have hz : ∑ i:Fin 7,
      algebraMap ℚ_[2] L (((4:ℤ_[2])*d i-2^weight i*raw i:ℤ_[2]):ℚ_[2])*basisTerm t i=0 := by
    simp only [PadicInt.coe_sub,map_sub,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hf
  have hd (j:Fin 7) : (4:ℤ_[2])*d j=(2:ℤ_[2])^weight j*raw j := by
    have h := weighted_sum_faithful ht _ hz j
    exact sub_eq_zero.mp (PadicInt.coe_eq_zero.mp h)
  have hp (n:ℕ) (hn:n<13) : mod16 ∘ power7 c n=low16 ∘ smallPowers ⟨n,hn⟩ := by
    funext i
    change mod16 (power7 c n i)=low16 (smallPowers ⟨n,hn⟩ i)
    rw [←low_base]
    apply congrArg low16
    have h := power7_map modData c n
    rw [hc,power_mod n hn] at h
    exact congrFun h i
  funext k
  change modFour (d k)=mulFour (modFour ∘ a) (modFour ∘ b) k
  rw [←low_4]
  let rhs : ZMod 16 :=
    ∑ i:Fin 7, ∑ j:Fin 7,mod16 (a i)*mod16 (b j)*((weightTable i j k).val:ZMod 16)
  have hrhs : reduce4 rhs=mulFour (modFour ∘ a) (modFour ∘ b) k := by
    simp only [rhs,mulFour,map_sum,map_mul,low_4,Function.comp_apply,map_natCast,
      ZMod.natCast_zmod_val]
  rw [←hrhs]
  apply four_cancel_low
  have h16 := congrArg mod16 (hd k)
  simp only [map_mul,map_ofNat,map_pow] at h16
  rw [h16]
  simp only [raw,mul7,map_sum,map_mul,Finset.mul_sum,rhs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpow := congrFun (hp (i.val+j.val) (by omega)) k
  change mod16 (power7 c (i.val+j.val) k)=low16 (smallPowers ⟨i.val+j.val,by omega⟩ k) at hpow
  rw [hpow]
  simp only [doubled,map_mul,map_pow,map_ofNat,basis_eq_weights] 
  have hh := checked_weight i j k
  rcases weight_small i with h₁|h₁ <;> rcases weight_small j with h₂|h₂ <;>
    rcases weight_small k with h₃|h₃ <;>
    simp only [basis_eq_weights,h₁,h₂,h₃,Nat.sub_zero,Nat.reduceSub,Nat.zero_add,
      Nat.reduceAdd,pow_zero,pow_succ,one_mul] at hh ⊢ <;>
    linear_combination mod16 (a i)*mod16 (b j)*hh

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicWeightedProductDraft

section JoinC10DyadicResidueLiftDraft

/-! Lift the finite exclusion to actual squares, provided the five
normalizations are within the checked radius in the true weighted basis. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

structure ResidueRep (t x:L) (c:Coeff) : Prop where
  approx : ∃ a:Fin 7→ℤ_[2], ‖x-expansion t a‖≤1/4 ∧ modFour ∘ a=c

private theorem basis_in (t:L) (i:Fin 7) : basisTerm t i ∈ ℚ_[2]⟮t⟯ := by
  have ht : t∈ℚ_[2]⟮t⟯ := IntermediateField.subset_adjoin ℚ_[2] {t} (Set.mem_singleton t)
  have h2 : (2:L)∈ℚ_[2]⟮t⟯ := by
    simpa only [map_ofNat] using (ℚ_[2]⟮t⟯).algebraMap_mem (2:ℚ_[2])
  rw [basisTerm,←zpow_natCast,←zpow_natCast]
  exact (ℚ_[2]⟮t⟯).div_mem ((ℚ_[2]⟮t⟯).pow_mem ht _) ((ℚ_[2]⟮t⟯).pow_mem h2 _)

private theorem exp_in (t:L) (a:Fin 7→ℤ_[2]) : expansion t a∈ℚ_[2]⟮t⟯ := by
  apply (ℚ_[2]⟮t⟯).sum_mem
  intro i _
  exact (ℚ_[2]⟮t⟯).mul_mem ((ℚ_[2]⟮t⟯).algebraMap_mem _) (basis_in t i)

omit [CharZero L] in
private theorem basis_bound {t:L} (ht:‖t‖^7=1/4) (i:Fin 7) : ‖basisTerm t i‖≤1 := by
  have h : (7*(weight i:ℤ)-2*(i.val:ℤ))≤0 := by unfold weight; omega
  by_contra! h'
  have hf := one_lt_pow₀ h' (by decide : (7:ℕ)≠0)
  rw [basis_norm ht i] at hf
  have he := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr h
  exact (by simpa using he : (2:ℝ)^(7*(weight i:ℤ)-2*(i.val:ℤ))≤1).not_gt hf

private theorem exp_bound {t:L} (ht:‖t‖^7=1/4) (a:Fin 7→ℤ_[2]) :
    ‖expansion t a‖≤1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_algebraMap',PadicInt.norm_coe]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (basis_bound ht i)

theorem ResidueRep.norm_le_one {t x:L} {c:Coeff} (h:ResidueRep t x c) (ht:‖t‖^7=1/4) :
    ‖x‖≤1 := by
  obtain ⟨a,ha,_⟩ := h.approx
  have h := IsUltrametricDist.norm_add_le_max (x-expansion t a) (expansion t a)
  rw [sub_add_cancel] at h
  exact h.trans (max_le (ha.trans (by norm_num)) (exp_bound ht a))

omit [IsUltrametricDist L] in
theorem one_rep (t:L) : ResidueRep t (1:L) oneFour := by
  refine ⟨⟨![1,0,0,0,0,0,0],?_,?_⟩⟩
  · norm_num [expansion,Fin.sum_univ_seven,basisTerm,weight]
  · funext j
    fin_cases j <;> simp [Function.comp_apply,oneFour]

theorem ResidueRep.mul {t x y:L} {a b:Coeff} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (hx:ResidueRep t x a) (hy:ResidueRep t y b) :
    ResidueRep t (x*y) (mulFour a b) := by
  obtain ⟨a',ha,ha'⟩ := hx.approx
  obtain ⟨b',hb,hb'⟩ := hy.approx
  have he : ‖expansion t a'*expansion t b'‖≤1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_bound ht a')).trans (exp_bound ht b')
  obtain ⟨D,hD⟩ := weighted_integral_repr hg hg' hgt ht
    ((ℚ_[2]⟮t⟯).mul_mem (exp_in t a') (exp_in t b')) he
  have hd : expansion t D=expansion t a'*expansion t b' := hD.symm
  refine ⟨⟨D,?_,?_⟩⟩
  · rw [hd,show x*y-expansion t a'*expansion t b' =
        (x-expansion t a')*y+expansion t a'*(y-expansion t b') by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hy.norm_le_one ht) (norm_nonneg _)).trans (by simpa using ha)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (exp_bound ht a') (norm_nonneg _)).trans (by simpa using hb)
  rw [product_coordinates ht c hc hroot hd,ha',hb']

theorem residue_square {t y:L} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (hy:y∈ℚ_[2]⟮t⟯) {v:Coeff} (hs:ResidueRep t (y^2) v) :
    ∃ a:Coeff, square a=v := by
  have hY : ‖y‖≤1 := by
    have h := hs.norm_le_one ht
    rw [norm_pow] at h
    by_contra! h'
    exact h.not_gt (one_lt_pow₀ h' (by decide : (2:ℕ)≠0))
  obtain ⟨a,ha⟩ := weighted_integral_repr hg hg' hgt ht hy hY
  have ha' : ResidueRep t y (modFour ∘ a) := ⟨⟨a,by rw [ha,show expansion t a=∑ i:Fin 7,
    algebraMap ℚ_[2] L (a i:ℚ_[2])*basisTerm t i from rfl,sub_self,norm_zero];norm_num,rfl⟩⟩
  have hp := ha'.mul ht hg hg' hgt c hc hroot ha'
  rw [←pow_two] at hp
  obtain ⟨b,hb,hb'⟩ := hp.approx
  obtain ⟨d,hd,hd'⟩ := hs.approx
  have he : ‖expansion t b-expansion t d‖≤1/4 := by
    rw [show expansion t b-expansion t d = -(y^2-expansion t b)+(y^2-expansion t d) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by simpa only [norm_neg] using hb) hd)
  refine ⟨modFour ∘ a,?_⟩
  have hn := approx_modFour ht he
  rw [hb',hd'] at hn
  rw [←hn]
  funext k
  exact (square_table (modFour ∘ a) k).symm

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicResidueLiftDraft

section JoinC10DyadicGeneratorRepDraft

/-! From the checked integer divisions to actual normalized generator
classes in the C10 septic field. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def eval8 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (P:Fin 8→R) : S :=
  ∑ j:Fin 8, ι (P j)*t^j.val

def normalFactor (t:L) (i:Fin 5) : L :=
  t^rawHop i/(2:L)^highShift i

def normalSquare (t:L) (i:Fin 5) : L :=
  if i=3 then (t^4/2)^15 else if i=4 then t^4/2 else 1

theorem normalFactor_square (t:L) (i:Fin 5) : normalFactor t i=(normalSquare t i)^2 := by
  fin_cases i <;>
    norm_num [normalFactor,normalSquare,rawHop,highShift,←pow_mul,div_pow]

private theorem ambient_norm (a:ℤ_[2]) : ‖(ambient a:L)‖=‖a‖ := by
  simp only [ambient,RingHom.comp_apply,norm_algebraMap',PadicInt.algebraMap_apply,PadicInt.norm_coe]

private theorem eval_at_ambient (a:ℤ_[2]) (P:Fin 8→ℤ_[2]) :
    ambient (eval8 (RingHom.id _) a P)=eval8 ambient (ambient a:L) P := by
  simp only [eval8,RingHom.id_apply,map_sum,map_mul,map_pow]

theorem eval_at_mod (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    modData (eval8 (RingHom.id _) α P)=atRoot i := by
  simp only [eval8,RingHom.id_apply,map_sum,map_mul,map_pow,hα,atRoot]
  apply Finset.sum_congr rfl
  intro j _
  rw [show modData (P j)=poly i j from congrFun hP j]

theorem eval_at_norm (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    ‖eval8 (RingHom.id _) α P‖=(2:ℝ)^(-(rootVal i:ℤ)) := by
  have hm := eval_at_mod α hα P i hP
  have hn : rootVal i+1≤72 := by fin_cases i <;> decide +kernel
  apply norm_mod_exact hn
  · rw [hm]
    exact (atRoot_order i).1
  · rw [hm]
    exact (atRoot_order i).2

theorem eval_at_nonzero (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    eval8 ambient (ambient α:L) P≠0 := by
  rw [←eval_at_ambient]
  intro h
  have hz := congrArg norm h
  simp only [ambient_norm,norm_zero,eval_at_norm α hα P i hP] at hz
  exact (zpow_pos (by norm_num : (0:ℝ)<2) _).ne' hz

private theorem double_basis (t:L) (j:Fin 7) :
    2*basisTerm t j=(2:L)^(1-weight j)*t^j.val := by
  have h : weight j=0 ∨ weight j=1 := by unfold weight; omega
  rcases h with h|h <;> simp [basisTerm,h] <;> field_simp

theorem generator_rep {t:L} (ht:‖t‖^7=1/4)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    ResidueRep t (normalFactor t i*(eval8 ambient t P/eval8 ambient (ambient α) P)) (generators i) := by
  let d := eval8 (RingHom.id _) α P
  let a : Fin 7→ℤ_[2] := fun j=>(generators i j).val
  let N := highShift i+rootVal i+1
  let A : L := 2*(t^rawHop i*eval8 ambient t P)
  let B : L := ambient ((2:ℤ_[2])^(highShift i+1)*d)
  let x (j:Fin 7) : ℤ_[2] :=
    2*high c P i j-2^highShift i*d*a j*2^(1-weight j)
  have hdM : modData d=atRoot i := eval_at_mod α hα P i hP
  have hdN : ‖d‖=(2:ℝ)^(-(rootVal i:ℤ)) := eval_at_norm α hα P i hP
  have hBn : ‖B‖=(2:ℝ)^(-(N:ℤ)) := by
    change ‖(ambient ((2:ℤ_[2])^(highShift i+1)*d):L)‖=_
    have h2 : ‖(2:ℤ_[2])‖=1/2 := by
      simpa only [Nat.cast_ofNat,one_div] using (PadicInt.norm_p (p:=2))
    rw [ambient_norm,norm_mul,norm_pow,h2,hdN,
      show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,inv_pow,←zpow_natCast,←zpow_neg,
      ←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    congr 1
    simp only [N,Nat.cast_add,Nat.cast_one]
    ring
  have hB : B≠0 := by
    intro h
    rw [h,norm_zero] at hBn
    exact (zpow_pos (by norm_num : (0:ℝ)<2) _).ne' hBn.symm
  have hw (j:Fin 7) : weight j≤N+2 := by
    unfold weight N
    omega
  have hmx (j:Fin 7) : modData (x j)=difference i j := by
    change modData (2*high c P i j-2^highShift i*d*a j*2^(1-weight j))=_
    have hh := congrFun (high_spec c hc P i hP) j
    change modData (high c P i j)=highEval i j at hh
    simp only [map_sub,map_mul,map_pow,map_ofNat,hh,hdM,a,map_natCast,difference]
    rfl
  have hprec (j:Fin 7) : N+2-weight j≤72 := by
    unfold N
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hx (j:Fin 7) : ‖x j‖≤(2:ℝ)^(-((N+2-weight j:ℕ):ℤ)) := by
    apply norm_mod_bound (hprec j)
    rw [show PadicInt.toZModPow (p:=2) 72 (x j)=difference i j from hmx j]
    simpa only [N,weight,div2,←Nat.add_assoc,Nat.reduceAdd] using coeffs_checked i j
  have hEq : A-B*expansion t a=eval7 ambient t x := by
    have hA := high_eval ambient t c hroot P i
    change eval7 ambient t (high c P i)=t^rawHop i*eval8 ambient t P at hA
    rw [show A=2*eval7 ambient t (high c P i) by rw [hA]]
    simp only [eval7,expansion,Finset.mul_sum,←Finset.sum_sub_distrib,
      x,map_sub,map_mul,map_pow,map_ofNat]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sub_mul,B,map_mul,map_pow,map_ofNat,pow_succ _ (highShift i)]
    have hh : (ambient (a j):L)=algebraMap ℚ_[2] L (a j:ℚ_[2]) := rfl
    rw [←hh]
    linear_combination -((2:L)^highShift i*ambient d*ambient (a j))*double_basis t j
  have hratio : A/B=normalFactor t i*(eval8 ambient t P/eval8 ambient (ambient α) P) := by
    have hd0 := eval_at_nonzero (L:=L) α hα P i hP
    rw [←eval_at_ambient] at hd0 ⊢
    simp only [A,B,d,normalFactor,map_mul,map_pow,map_ofNat,pow_succ _ (highShift i)]
    field_simp [hd0] <;> ring
  refine ⟨⟨a,?_,?_⟩⟩
  · rw [←hratio]
    exact compare_ratio ht hB a x hw hx hBn hEq
  · funext j
    simp only [Function.comp_apply,a,map_natCast,ZMod.natCast_zmod_val]

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicGeneratorRepDraft

section JoinC10DyadicActualPolysDraft

/-! Bind the three stored global generators and the two actual local
contact cubics to the five polynomials checked in the residue table. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Octic Octic.Pull KleinTensor
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def rowCoeff (r:C5.Octic.Row) : Fin 8→ℤ :=
  ![r.a,r.b,r.c,r.d,r.e,r.f,r.g,r.h]

def unitData (i:Fin 3) := Smooth.markers 3 (Smooth.markIndex 3 i.succ)

def unitPoly (i:Fin 3) (j:Fin 8) : ℤ_[2] := (rowCoeff (unitData i).num j:ℤ_[2])

def unitIndex (i:Fin 3) : Fin 5 := ⟨i.val,by omega⟩

def pointIndex (b:Bool) : Fin 5 := if b then 4 else 3

def pointPoly {R:Type} [CommRing R] (b:Bool) (z:R) (j:Fin 8) : R :=
  Form3.val (fun r:C5.Octic.Row=>(rowCoeff r j:R)) record10.N (if b then 0 else -1) 1 z

def pointSeed (b:Bool) : Base := betaSeed (if b then 1 else 0)

theorem unit_poly_mod (i:Fin 3) : modData ∘ unitPoly i=poly (unitIndex i) := by
  funext j
  simp only [Function.comp_apply,unitPoly,map_intCast]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem point_poly_mod (b:Bool) {z:ℤ_[2]} (hz:modData z=pointSeed b) :
    modData ∘ pointPoly b z=poly (pointIndex b) := by
  funext j
  change modData (pointPoly b z j)=_
  have hm : modData (pointPoly b z j)=pointPoly b (pointSeed b) j := by
    cases b <;>
      simp only [pointPoly,Form3.val,Bool.false_eq_true,ite_false,ite_true,
        map_add,map_mul,map_pow,map_zero,map_one,map_neg,map_intCast,hz]
  rw [hm]
  cases b <;> fin_cases j <;> decide +kernel

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

omit [CharZero L] [IsUltrametricDist L] in
private theorem row_eval (t:L) (r:C5.Octic.Row) :
    eval8 ambient t (fun j=>(rowCoeff r j:ℤ_[2]))=C5.Octic.Row.value t r := by
  simp [eval8,Fin.sum_univ_eight,rowCoeff,C5.Octic.Row.value]

private theorem evaluate_form (t:L) (v:Form3 C5.Octic.Row) (x y z:ℤ_[2]) :
    eval8 ambient t (fun j=>Form3.val (fun r=>(rowCoeff r j:ℤ_[2])) v x y z) =
      Form3.val (C5.Octic.Row.value t) v (ambient x) (ambient y) (ambient z) := by
  have hadd (p q:Fin 8→ℤ_[2]) :
      eval8 ambient t (fun j=>p j+q j)=eval8 ambient t p+eval8 ambient t q := by
    simp only [eval8,map_add,add_mul,Finset.sum_add_distrib]
  have hmul (p:Fin 8→ℤ_[2]) (c:ℤ_[2]) :
      eval8 ambient t (fun j=>p j*c)=eval8 ambient t p*ambient c := by
    simp only [eval8,map_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Form3.val,hadd,hmul,row_eval,map_pow]

theorem point_eval (b:Bool) (z:ℤ_[2]) (t:L) :
    eval8 ambient t (pointPoly b z)=record10.cub t (sourcePoint b z) := by
  have hx : (ambient (if b then 0 else -1):L)=localX b := by cases b <;> simp [localX]
  have he := evaluate_form t record10.N (if b then 0 else -1) 1 z
  rw [hx,map_one] at he
  exact he

private theorem c10_generator {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3)) :
    (Smooth.generator 3 θ hθ:K)=(θ:K) := by
  change C5.Octic.Row.value (θ:K) C5.Octic.Row.point/((1:ℤ):K)=(θ:K)
  rw [Int.cast_one,div_one,C5.Octic.Row.value_point]

theorem unit_eval {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (s:K→ₐ[ℚ]L) (i:Fin 3) :
    s (Smooth.unitVal 3 θ hθ i.succ)=
      eval8 ambient (s (θ:K)) (unitPoly i)/((unitData i).den:L) := by
  have hi : ¬ ((3:Fin 4)=3 ∧ i.succ=0) := fun h=>Fin.succ_ne_zero i h.2
  rw [Smooth.unitVal,ite_eq_right hi]
  change s (C5.Octic.Row.value (Smooth.generator 3 θ hθ:K) (unitData i).num/
      ((unitData i).den:K))=_
  have hmap (t:K) (r:C5.Octic.Row) : s (C5.Octic.Row.value t r)=C5.Octic.Row.value (s t) r :=
    C5.Octic.Row.value_map s.toRingHom t r
  rw [c10_generator hθ,map_div₀,hmap,map_intCast,
    show eval8 ambient (s (θ:K)) (unitPoly i)=_ from row_eval (s (θ:K)) (unitData i).num]

theorem unit_ratio {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (s t:K→ₐ[ℚ]L) (i:Fin 3) :
    t (Smooth.unitVal 3 θ hθ i.succ)/s (Smooth.unitVal 3 θ hθ i.succ)=
      eval8 ambient (t (θ:K)) (unitPoly i)/eval8 ambient (s (θ:K)) (unitPoly i) := by
  have hd : ((unitData i).den:L)≠0 := by
    have h : (unitData i).den ≠ 0 := by fin_cases i <;> decide +kernel
    exact_mod_cast h
  rw [unit_eval hθ t,unit_eval hθ s,div_div_div_cancel_right₀ hd]

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicActualPolysDraft

section JoinC10DyadicClassExclusionDraft

/-! Actual products of the five normalized generators are excluded
whenever their square root lies in the septic field. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def pick (b:Bool) (x:L) : L := if b then x else 1

theorem pick_mul (b:Bool) (x y:L) : pick b (x*y)=pick b x*pick b y := by
  cases b <;> simp [pick]

theorem pick_div (b:Bool) (x y:L) : pick b (x/y)=pick b x/pick b y := by
  cases b <;> simp [pick]

theorem pick_square (b:Bool) (x:L) : pick b (x^2)=(pick b x)^2 := by
  cases b <;> simp [pick]

def product5 (b₀ b₁ b₂ b₃ b₄:Bool) (X:Fin 5→L) : L :=
  pick b₀ (X 0)*pick b₁ (X 1)*pick b₂ (X 2)*pick b₃ (X 3)*pick b₄ (X 4)

theorem product5_mul (b₀ b₁ b₂ b₃ b₄:Bool) (X Y:Fin 5→L) :
    product5 b₀ b₁ b₂ b₃ b₄ (fun j=>X j*Y j)=
      product5 b₀ b₁ b₂ b₃ b₄ X*product5 b₀ b₁ b₂ b₃ b₄ Y := by
  simp only [product5,pick_mul]
  ring

theorem product5_square (b₀ b₁ b₂ b₃ b₄:Bool) (X:Fin 5→L) :
    product5 b₀ b₁ b₂ b₃ b₄ (fun j=>(X j)^2) =
      (product5 b₀ b₁ b₂ b₃ b₄ X)^2 := by
  simp only [product5,pick_square,mul_pow]

private theorem selected_rep {t x:L} {a:Coeff} (b:Bool) (hx:ResidueRep t x a) :
    ResidueRep t (pick b x) (chooseFactor b a) := by
  cases b
  · exact one_rep t
  · exact hx

theorem actual_square_excluded {t:L} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (X:Fin 5→L) (hX:∀ i,ResidueRep t (X i) (generators i))
    (b₀ b₁ b₂ b₃ b₄:Bool) {y:L} (hy:y∈ℚ_[2]⟮t⟯) (hs:product5 b₀ b₁ b₂ b₃ b₄ X=y^2) :
    b₀=false ∧ b₁=false ∧ b₂=false ∧ b₃=false ∧ b₄=false := by
  let u := mask3 b₀ b₁ b₂
  let b := mask2 b₃ b₄
  have hU : e0 u=b₀ ∧ e1 u=b₁ ∧ e2 u=b₂ := mask3_read _ _ _
  have hB : b0 b=b₃ ∧ b1 b=b₄ := mask2_read _ _
  have h0 := selected_rep b₀ (hX 0)
  have h1 := selected_rep b₁ (hX 1)
  have h2 := selected_rep b₂ (hX 2)
  have h3 := selected_rep b₃ (hX 3)
  have h4 := selected_rep b₄ (hX 4)
  let combine := fun {v w:L} {a d:Coeff} (hx:ResidueRep t v a) (hy:ResidueRep t w d) =>
    hx.mul ht hg hg' hgt c hc hroot hy
  have he := combine (combine (combine (combine h0 h1) h2) h3) h4
  change ResidueRep t (product5 b₀ b₁ b₂ b₃ b₄ X) _ at he
  have hp : ResidueRep t (y^2) (classCell u b) := by
    rw [←verified_product,classProd,hU.1,hU.2.1,hU.2.2,hB.1,hB.2,←hs]
    exact he
  obtain ⟨d,hd⟩ := residue_square ht hg hg' hgt c hc hroot hy hp
  obtain ⟨hu,hb⟩ := square_only_zero u b hd
  rw [hu] at hU
  rw [hb] at hB
  exact ⟨hU.1.symm,hU.2.1.symm,hU.2.2.symm,hB.1.symm,hB.2.symm⟩

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicClassExclusionDraft

section JoinC10DyadicFactorDraft

/-! The actual rational-factor/septic coefficients at 2 for C10.
    The output supplies the exact norm edge, not just a parity factorization. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def rowAtRoot {R:Type*} [CommRing R] (a:R) : Fin 7→R :=
  let c₆ := a-3
  let c₅ := a*c₆
  let c₄ := 14+a*c₅
  let c₃ := a*c₄
  let c₂ := -84+a*c₃
  let c₁ := 112+a*c₂
  let c₀ := -24+a*c₁
  ![c₀,c₁,c₂,c₃,c₄,c₅,c₆]

theorem row_map {R S:Type*} [CommRing R] [CommRing S] (g:R→+*S) (a:R) :
    g ∘ rowAtRoot a=rowAtRoot (g a) := by
  funext i
  fin_cases i <;> simp [rowAtRoot,map_ofNat]

def septicPoly (a:ℚ_[2]) : ℚ_[2][X] :=
  X^7+∑ i:Fin 7,C (rowAtRoot a i)*X^i.val

theorem septic_monic (a:ℚ_[2]) : (septicPoly a).Monic := by
  apply monic_X_pow_add
  have h : (∑ i:Fin 7,C (rowAtRoot a i)*X^i.val : ℚ_[2][X]).degree ≤ 6 := by
    refine (degree_sum_le _ _).trans (Finset.sup_le ?_)
    intro i _
    refine (degree_C_mul_X_pow_le i.val (rowAtRoot a i)).trans ?_
    exact_mod_cast (show i.val ≤ 6 by omega)
  exact h.trans_lt (by decide)

theorem septic_degree (a:ℚ_[2]) : (septicPoly a).natDegree=7 := by
  have h : (∑ i:Fin 7,C (rowAtRoot a i)*X^i.val : ℚ_[2][X]).degree ≤ 6 := by
    refine (degree_sum_le _ _).trans (Finset.sup_le ?_)
    intro i _
    refine (degree_C_mul_X_pow_le i.val (rowAtRoot a i)).trans ?_
    exact_mod_cast (show i.val ≤ 6 by omega)
  have h' : (∑ i:Fin 7,C (rowAtRoot a i)*X^i.val : ℚ_[2][X]).degree <
      (X^7:ℚ_[2][X]).degree := by
    rw [degree_X_pow]
    exact h.trans_lt (by decide)
  unfold septicPoly
  rw [natDegree_add_eq_left_of_degree_lt h',natDegree_X_pow]

def octicValue {R:Type} [CommRing R] (x:R) : R :=
  x^8-(12+24*x-112*x^2+84*x^3-14*x^5+3*x^7)

theorem lifted_seed {L:Type} [Field L] [Algebra ℚ_[2] L]
    (α:ℤ_[2]) (hα:(f 0).aeval α=0) :
    octicValue (algebraMap ℚ_[2] L (α:ℚ_[2]))=0 := by
  have hi : octicValue α=0 := by
    norm_num [f,octicValue,map_ofNat] at hα ⊢
    linear_combination hα
  let g := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  simpa only [octicValue,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,
    g,RingHom.comp_apply,PadicInt.algebraMap_apply] using congrArg g hi

theorem factor_with {L:Type} [Field L] [Algebra ℚ_[2] L]
    (α:ℤ_[2]) (hα:(f 0).aeval α=0) (t:L) (ht:octicValue t=0) :
    t=algebraMap ℚ_[2] L (α:ℚ_[2]) ∨ (septicPoly (α:ℚ_[2])).aeval t=0 := by
  let a := algebraMap ℚ_[2] L (α:ℚ_[2])
  have ha : octicValue a=0 := lifted_seed α hα
  have he : (t-a)*(septicPoly (α:ℚ_[2])).aeval t=octicValue t-octicValue a := by
    have hrow (j:Fin 7) : algebraMap ℚ_[2] L (rowAtRoot (α:ℚ_[2]) j)=rowAtRoot a j :=
      congrFun (row_map (algebraMap ℚ_[2] L) (α:ℚ_[2])) j
    simp only [septicPoly,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,hrow]
    norm_num [Fin.sum_univ_succ,rowAtRoot,octicValue] <;> ring
  rw [ht,ha,sub_self] at he
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp id

theorem exact_root (j:Fin 3) :
    ∃ x:ℤ_[2], (f j).aeval x=0 ∧ PadicInt.toZModPow (p:=2) 72 x=(centre j:Base) := by
  obtain ⟨w,hw⟩ := root_near j
  refine ⟨(centre j:ℤ_[2])+2^72*w,hw,?_⟩
  simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,
    show (2:Base)^72=0 by decide +kernel,zero_mul,add_zero]

theorem staged_coeffs {α:ℤ_[2]} (ha:PadicInt.toZModPow (p:=2) 72 α=alphaSeed) :
    PadicInt.toZModPow (p:=2) 72 ∘ rowAtRoot α=septic := by
  rw [row_map,ha]
  decide +kernel

private theorem norm_close_int {x y:ℤ_[2]} {n:ℕ}
    (h:PadicInt.toZModPow n x=PadicInt.toZModPow n y) :
    ‖x-y‖≤(2:ℝ)^(-(n:ℤ)) := by
  have hh : x-y∈RingHom.ker (PadicInt.toZModPow (p:=2) n) := by
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [PadicInt.ker_toZModPow] at hh
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hh

theorem septic_limits {α:ℤ_[2]} (ha:PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8)) :
    ‖rowAtRoot α 0‖=1/4 ∧
    (∀ i:Fin 6, i.val<3 → ‖rowAtRoot α i.succ‖≤1/4) ∧
    (∀ i:Fin 6, 3 ≤ i.val → ‖rowAtRoot α i.succ‖≤1/2) := by
  let a : Fin 7→ℤ_[2] := ![4,4,4,0,0,2,2]
  have hmap : PadicInt.toZModPow (p:=2) 3 ∘ rowAtRoot α=
      PadicInt.toZModPow (p:=2) 3 ∘ a := by
    rw [row_map,ha]
    funext i
    fin_cases i <;> simp [a,map_ofNat] <;> decide +kernel
  have h (i:Fin 7) : ‖rowAtRoot α i-a i‖≤1/8 := by
    have h := norm_close_int (congrFun hmap i)
    norm_num at h ⊢
    exact h
  have h2 : ‖(2:ℤ_[2])‖=1/2 := by
    simpa only [Nat.cast_ofNat,one_div] using (PadicInt.norm_p (p:=2))
  have h4 : ‖(4:ℤ_[2])‖=1/4 := by rw [show (4:ℤ_[2])=2^2 by norm_num,norm_pow,h2];norm_num
  have hbnd (i:Fin 7) := (IsUltrametricDist.norm_add_le_max
    (rowAtRoot α i-a i) (a i)).trans (max_le_max (h i) le_rfl)
  simp only [sub_add_cancel] at hbnd
  refine ⟨?_,?_,?_⟩
  · have h4' : ‖a 0‖=1/4 := h4
    have hlt := (h 0).trans_lt (by norm_num : (1/8:ℝ)<1/4)
    rw [←h4'] at hlt
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel,max_eq_right hlt.le,h4'] at e
    exact e
  · intro i hi
    refine (hbnd i.succ).trans (max_le (by norm_num) ?_)
    fin_cases i <;> norm_num at hi <;> norm_num [a,h4,h2]
  · intro i hi
    refine (hbnd i.succ).trans (max_le (by norm_num) ?_)
    fin_cases i <;> norm_num at hi <;> norm_num [a,h4,h2]

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicFactorDraft

section JoinC10DyadicOrbitApplyDraft

/-! Specialize the 1+7 orbit theorem to the frozen C10 octic. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Octic Octic.Flex Polynomial Cyclic.Special C5.Realization
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
    [IsUltrametricDist L] [IsAlgClosure ℚ_[2] L]

private theorem octic_realized {R:Type} [CommRing R] (x:R) :
    x^8-C5.Octic.Row.value x (Smooth.original 3)=octicValue x := by
  change x^8-C5.Octic.Row.value x ⟨12,24,-112,84,0,-14,0,3⟩=octicValue x
  norm_num [C5.Octic.Row.value,octicValue]
  ring

omit [CharZero L] [IsAlgClosure ℚ_[2] L] in
private theorem root_norm {α:ℤ_[2]} {t:L}
    (hmod:PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8))
    (ht:(septicPoly (α:ℚ_[2])).aeval t=0) : ‖t‖^7=1/4 := by
  obtain ⟨h0,hlo,hhi⟩ := septic_limits hmod
  let g := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  have hmap : (algebraMap ℤ_[2] ℚ_[2]) ∘ rowAtRoot α=rowAtRoot (α:ℚ_[2]) := row_map _ _
  have he : t^7+g (rowAtRoot α 0)+(∑ i:Fin 6, g (rowAtRoot α i.succ)*t^(i.val+1))=0 := by
    simpa only [septicPoly,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,mul_one,Fin.val_succ,←hmap,Function.comp_apply,RingHom.comp_apply,g,add_assoc] using ht
  have hg (i:Fin 7) : ‖g (rowAtRoot α i)‖=‖rowAtRoot α i‖ := by
    simp only [g,RingHom.comp_apply,norm_algebraMap',PadicInt.algebraMap_apply,PadicInt.norm_coe]
  exact septic_norm (fun i=>g (rowAtRoot α i.succ)) ((hg 0).trans h0)
    (fun i hi => (hg i.succ).trans_le (hlo i hi)) (fun i hi => (hg i.succ).trans_le (hhi i hi)) he

theorem c10_split {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) :
    ∃ α:ℤ_[2], PadicInt.toZModPow (p:=2) 72 α=alphaSeed ∧
      (∃ ρ:K→ₐ[ℚ]L, ρ (θ:K)=algebraMap ℚ_[2] L (α:ℚ_[2])) ∧
      (∀ s:K→ₐ[ℚ]L, s (θ:K)=algebraMap ℚ_[2] L (α:ℚ_[2]) ∨
        (septicPoly (α:ℚ_[2])).aeval (s (θ:K))=0) ∧
      ∀ t:L, (septicPoly (α:ℚ_[2])).aeval t=0 → ‖t‖^7=1/4 := by
  obtain ⟨w,hw⟩ := root_near 0
  let α : ℤ_[2] := (centre 0:ℤ_[2])+2^72*w
  have ha : (f 0).aeval α=0 := hw
  have hmod : PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8) := by
    simp only [α,map_add,map_mul,map_pow,map_ofNat,map_intCast,
      show (2:ZMod 8)^72=0 by decide +kernel,zero_mul,add_zero]
    decide +kernel
  let a : L := algebraMap ℚ_[2] L (α:ℚ_[2])
  have hα : (Smooth.form ℚ (Smooth.original 3)).aeval a=0 := by
    rw [Smooth.form_eval, octic_realized]
    exact lifted_seed α ha
  have hθK : (θ:K)^8=C5.Octic.Row.value (θ:K) (Smooth.original 3) := by
    simpa only [map_pow,C5.Octic.Row.value_map] using congrArg (algebraMap (𝓞 K) K) hθ
  have hfθ : (Smooth.form ℚ (Smooth.original 3)).aeval (θ:K)=0 := by
    rw [Smooth.form_eval,hθK,sub_self]
  have hmin : minpoly ℚ P.gen=Smooth.form ℚ (Smooth.original 3) := by
    rw [hp]
    exact (minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 3) hfθ
      (Smooth.form_monic ℚ _)).symm
  have ha' : (minpoly ℚ P.gen).aeval a=0 := hmin.symm ▸ hα
  let ρ := P.lift a ha'
  have hρ : ρ (θ:K)=a := by rw [←hp];exact P.lift_gen a ha'
  have hM : PadicInt.toZModPow (p:=2) 72 α=alphaSeed := by
    simp only [α,map_add,map_mul,map_pow,map_ofNat,map_intCast,
      show (2:Base)^72=0 by decide +kernel,zero_mul,add_zero]
    decide +kernel
  refine ⟨α,hM,⟨ρ,hρ⟩,?_,fun _ h=>root_norm hmod h⟩
  intro s
  apply factor_with α ha
  rw [←octic_realized,←map_pow,hθK]
  exact sub_eq_zero.mpr (C5.Octic.Row.value_map s.toRingHom (θ:K) (Smooth.original 3))

theorem c10_orbits {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (τ:(K→ₐ[ℚ]L)≃Idx) {p:Gal(L/ℚ_[2])→Idx→Idx}
    (hPerm:∀ g ρ,p g (τ ρ)=τ (translate g ρ)) :
    ∃ a:Idx, (∀ g,p g a=a) ∧ ∀ i l:Idx,i≠a→l≠a→∃ g,p g i=l := by
  obtain ⟨α,_,ha,hSplit,hNewton⟩ := c10_split (L:=L) hθ P hp
  exact one_plus_seven P hp τ hPerm (α:ℚ_[2]) (septicPoly (α:ℚ_[2]))
    (septic_monic _) (septic_degree _) hNewton hSplit ha

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicOrbitApplyDraft
