import Conjectures.Goldbach.Anon16Fermat5p17.Sel052
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.LocalRing.Quotient
import Conjectures.Goldbach.Anon16Fermat5p17.Sel006
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Multiplicity
import Conjectures.Goldbach.Anon16Fermat5p17.Sel007
import Conjectures.Goldbach.Anon16Fermat5p17.Sel053
import Conjectures.Goldbach.Anon16Fermat5p17.Sel027

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A060 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part060 by bangbangcow. -/
namespace F517Half.Infinity
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem principalMaxImpliesPIR {v : R} (hm : maximalIdeal R = Ideal.span {v}) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hp hne
  have hle := IsLocalRing.le_maximalIdeal hp.ne_top
  rw [hm] at hle
  by_cases h : v ∈ P
  · exact ⟨v, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
  exfalso
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {v}) P (IsNoetherian.noetherian P)
  · intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hx)
    change x ∈ Ideal.span {v}*P
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨y,(hp.mem_or_mem (hy ▸ hx)).resolve_left h,hy.symm⟩
  · rw [← hm,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _

theorem specialPIR {π v : R} (hm : maximalIdeal R = Ideal.span {π,v}) :
    IsPrincipalIdealRing (R ⧸ Ideal.span {π}) := by
  let p := Ideal.span {π}
  have hp : p ≤ maximalIdeal R := by rw [hm];exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have : p ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hp
  let _ : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk p
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := IsLocalRing.of_surjective' q hs
  let _ := IsLocalHom.of_surjective q hs
  change IsPrincipalIdealRing (R ⧸ p)
  apply principalMaxImpliesPIR (v:=q v)
  have hq : (maximalIdeal (R ⧸ p)).comap q = maximalIdeal R := by
    ext x
    simp only [Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  have h0 : q π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← (maximalIdeal (R ⧸ p)).map_comap_of_surjective q hs,hq,hm,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,h0,Ideal.span_insert_zero]

theorem localPrincipal {π v : R} (hm : maximalIdeal R = Ideal.span {π,v})
    (L : Ideal R) (hsat : ∀ x : R, π*x ∈ L → x ∈ L) : L.IsPrincipal := by
  let _ := specialPIR hm
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let y := Submodule.IsPrincipal.generator (L.map q)
  obtain ⟨a,ha,h⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (show y ∈ L.map q from Submodule.IsPrincipal.generator_mem _)
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=Ideal.span {π}) (IsNoetherian.noetherian L)
  · rw [← Ideal.jacobson_bot]
    apply le_trans _ (maximalIdeal_le_jacobson _)
    rw [hm]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  intro x hx
  obtain ⟨b,hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (L.map q)).mp
    (Ideal.mem_map_of_mem q hx)
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) b
  have h0 : q (x-a*z)=0 := by rw [map_sub,map_mul,h]; exact sub_eq_zero.mpr hb
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hw' : w ∈ L := hsat w (by rw [← hw]; exact L.sub_mem hx (L.mul_mem_right _ ha))
  change x ∈ Ideal.span {a} ⊔ Ideal.span {π}*L
  exact Submodule.mem_sup.mpr ⟨a*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),π*w,
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hw', by linear_combination -hw⟩

end F517Half.Infinity

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A061 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part061 by bangbangcow. -/
namespace F517Half.CLocalTwo
open Polynomial GoodTwo
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open LocalTwo (translate)
noncomputable section

abbrev Integral := QuadraticAlgebra B[X] (X^17+5^16) (-390625)
abbrev Rational := QuadraticAlgebra ℚ[X] (X^17 - C (-(5^17/4))) 0
abbrev Fiber := LocalTwo.Fiber
def shift : ℚ[X] := C (390625/2)

def red : Integral →+* Fiber := by
  refine translate downP 0 ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat]
    have h5 : (5:K[X])=1 := by
      rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
    rw [h5,show downP X=X from Polynomial.map_X _]
    ring
  · rw [map_neg,map_ofNat,← map_ofNat (C : K →+* K[X]) 390625,← map_neg,
      show (-(390625:K))=1 by decide,map_one]
    ring

def inc : Integral →+* Rational := by
  refine translate upP shift ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat,show upP X=X from Polynomial.map_X _]
    unfold shift
    rw [zero_mul,add_zero,← map_pow,sub_sub]
    rw [show (5:ℚ[X])=C 5 by rw [map_ofNat], ← map_pow,← map_add]
    have he : -(5^17/4:ℚ)+(390625/2)^2 = -(5^16:ℚ) := by norm_num
    rw [he,map_neg];ring
  · rw [map_neg,map_ofNat,zero_sub]
    unfold shift
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 390625,← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]
    norm_num

theorem incInj : Function.Injective inc := by
  intro x y he
  have him : upP x.im = upP y.im := congrArg QuadraticAlgebra.im he
  have hre : upP x.re - shift * upP x.im = upP y.re - shift * upP y.im :=
    congrArg QuadraticAlgebra.re he
  rw [him] at hre
  exact QuadraticAlgebra.ext (upPInj (sub_left_inj.mp hre)) (upPInj him)

theorem redSurj : Function.Surjective red := by
  intro z
  obtain ⟨x,hx⟩ := downPSurj z.re
  obtain ⟨y,hy⟩ := downPSurj z.im
  refine ⟨⟨x,y⟩,QuadraticAlgebra.ext ?_ hy⟩
  change downP x - 0*downP y=z.re
  rw [zero_mul,sub_zero,hx]

theorem redKer : RingHom.ker red = Ideal.span {(2:Integral)} := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have he : downP z.re - 0*downP z.im=0 := congrArg QuadraticAlgebra.re h
    have hi : downP z.im=0 := congrArg QuadraticAlgebra.im h
    rw [zero_mul,sub_zero] at he
    obtain ⟨x,hx⟩ := downPKer.mp he
    obtain ⟨y,hy⟩ := downPKer.mp hi
    refine ⟨⟨x,y⟩,?_⟩
    apply QuadraticAlgebra.ext <;> simp [hx,hy,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  · rintro ⟨w,rfl⟩
    rw [map_mul,map_ofNat,show (2:Fiber)=0 by
      rw [←map_ofNat (algebraMap K[X] Fiber) 2,←map_ofNat (C : K →+* K[X]) 2,
        show (2:K)=0 by decide,map_zero,map_zero],zero_mul]


theorem denomChart (z : Rational) : ∃ (n : ℕ) (x : Integral), z*2^n=inc x := by
  obtain ⟨m,a,ha⟩ := clearP (z.re+shift*z.im)
  obtain ⟨n,b,hb⟩ := clearP z.im
  refine ⟨m+n,⟨a*2^n,b*2^m⟩,?_⟩
  rw [← map_ofNat (algebraMap ℚ[X] Rational) 2, ← map_pow]
  apply QuadraticAlgebra.ext
  · change z.re*2^(m+n)+(X^17-C (-(5^17/4)))*z.im*0=upP (a*2^n)-shift*upP (b*2^m)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,←ha,←hb,pow_add]
    ring
  · change z.re*0+z.im*2^(m+n)+0*z.im*0=upP (b*2^m)
    rw [map_mul,map_pow,map_ofNat,←hb,pow_add]
    ring

abbrev chartAlgebra : Algebra Integral Rational := inc.toAlgebra
local instance : Algebra Integral Rational := chartAlgebra

theorem awayChart : IsLocalization.Away (2:Integral) Rational := by
  apply IsLocalization.Away.mk
  · rw [map_ofNat,←map_ofNat (algebraMap ℚ[X] Rational) 2,←map_ofNat (C : ℚ →+* ℚ[X]) 2]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map _).map _
  · intro x
    rw [map_ofNat]
    exact denomChart x
  · intro a b e
    exact ⟨0,by rw [incInj (show inc a=inc b from e)]⟩

theorem rationalNormNe {z : Rational} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let f : ℚ[X] := X^17-C (-(5^17/4))
  have hd : f.natDegree=17 := natDegree_X_pow_sub_C _
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by unfold f; linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem rationalDomain : IsDomain Rational := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (rationalNormNe hh.1) (rationalNormNe hh.2) hn

theorem integralDomain : IsDomain Integral := by
  let _ := rationalDomain
  exact Function.Injective.isDomain inc incInj

theorem integralNoetherian : IsNoetherianRing Integral := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] Integral Integral := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  exact IsNoetherianRing.of_finite B[X] Integral

theorem twoNe : (2:Integral) ≠ 0 := by
  intro h
  have hh := congrArg inc h
  rw [map_ofNat,map_zero] at hh
  have h2 : (2:ℚ[X])=0 := congrArg QuadraticAlgebra.re hh
  norm_num at h2

theorem chartSeventeen : (X^17+1 : K[X]).natDegree = 17 := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem contractMul (I J : Ideal Rational) :
    (I*J).comap inc = I.comap inc * J.comap inc := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underMulGoodTwo chartSeventeen redSurj twoNe redKer I J

theorem contractPow (I : Ideal Rational) (n : ℕ) :
    (I^n).comap inc = (I.comap inc)^n := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underPowGoodTwo chartSeventeen redSurj twoNe redKer I n

end
end F517Half.CLocalTwo

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A068 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part068 by bangbangcow. -/
namespace F517Half.Overlap
open Polynomial GoodTwo LocalTwo F517BoundedPole
noncomputable section

theorem qaBounds {D : Type*} [CommRing D] [IsDomain D] {f h : D[X]}
    (hf : f.natDegree=17) (hm : f.Monic) (hh : h.natDegree ≤ 8)
    (z : QuadraticAlgebra D[X] f h) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  have he : z.norm=normPoly f (-h) z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh' : (-h).natDegree ≤ 8 := by rwa [natDegree_neg]
  rw [he]
  by_cases hb : z.im=0
  · simp [hb,normPoly,Bounded,Weight,natDegree_pow]
    rintro e; rw [e,natDegree_zero];omega
  by_cases ha : z.re=0
  · rw [(norm_odd hf hm hh' hb (Or.inl ha)).1]
    simp [ha,hb,Bounded,Weight]
  by_cases hl : 2*z.re.natDegree < 2*z.im.natDegree+17
  · rw [(norm_odd hf hm hh' hb (Or.inr hl)).1]
    simp [ha,hb,Bounded,Weight]
    omega
  · have hl' : 2*z.im.natDegree+17<2*z.re.natDegree := by omega
    rw [(norm_even hf hh' ha (Or.inr hl')).1]
    simp [ha,hb,Bounded,Weight]
    omega

theorem fiberBounds (z : Fiber) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds CLocalTwo.chartSeventeen
  · rw [←map_one (C : K →+* K[X])]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_one];decide

end
end F517Half.Overlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A069 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part069 by bangbangcow. -/
namespace F517Half.CInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^16*X^18) (-390625*X^9)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

theorem reverseEq : t*(1+5^16*t^17)=v*(v+390625*t^9) := by
  have he : v*v=base (X+5^16*X^18)+base (-390625*X^9)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^16*X^18)*1*1=X+5^16*X^18+((-390625*X^9)*0+(X+5^16*X^18)*0*1)
      ring
    · change 0*1+1*0+(-390625*X^9)*1*1=0+((-390625*X^9)*1+0*0+(-390625*X^9)*0*1)
      ring
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat] at he
  unfold t
  linear_combination -he

def val : A →+* K where
  toFun z := down (z.re.eval 0)
  map_zero' := by change down ((0:B[X]).eval 0)=0; simp
  map_one' := by change down ((1:B[X]).eval 0)=1; simp
  map_add' x y := by simp
  map_mul' x y := by simp

theorem vt : val t=0 := by change down ((X:B[X]).eval 0)=0; simp
theorem vv : val v=0 := by change down ((0:B[X]).eval 0)=0; simp
theorem v2 : val 2=0 := by rw [map_ofNat];decide

def center := RingHom.ker val
instance : center.IsPrime := RingHom.ker_isPrime _
abbrev Stalk := Localization.AtPrime center
def j : A →+* Stalk := algebraMap _ _

theorem stalkNoetherian : IsNoetherianRing Stalk := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] A A := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  have _ : IsNoetherianRing A := IsNoetherianRing.of_finite B[X] A
  exact IsLocalization.isNoetherianRing center.primeCompl Stalk inferInstance

theorem tDvd : j v ∣ j t := by
  have hu : IsUnit (j (1+5^16*t^17)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^16*t^17) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 17≠0),mul_zero,add_zero]
    exact one_ne_zero
  apply hu.dvd_mul_right.mp
  rw [← map_mul,reverseEq,map_mul]
  exact dvd_mul_right _ _

theorem closedPoint : maximalIdeal Stalk = Ideal.span {2,j v} := by
  have hm : maximalIdeal Stalk = center.map j := Localization.AtPrime.map_eq_maximalIdeal.symm
  rw [hm]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    let P := Ideal.span {(2:Stalk),j v}
    change j z ∈ P
    have h2 : (2:Stalk) ∈ P := Ideal.subset_span (by simp)
    have hv : j v ∈ P := Ideal.subset_span (by simp)
    have ht : j t ∈ P := by
      obtain ⟨w,hw⟩ := tDvd
      rw [hw]
      exact P.mul_mem_right _ hv
    change down (z.re.eval 0)=0 at hz
    rw [← coeff_zero_eq_eval_zero] at hz
    obtain ⟨b,hb⟩ := downKer.mp hz
    obtain ⟨p,hp⟩ := X_dvd_sub_C (p:=z.re)
    have he : z=base (C (z.re.coeff 0))+t*base p+v*base z.im := by
      unfold t
      rw [← map_mul]
      apply QuadraticAlgebra.ext
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^16*X^18)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-390625*X^9)*1*0)
        ring
    rw [he,hb,map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
    exact P.add_mem (P.add_mem (P.mul_mem_right _ h2) (P.mul_mem_right _ ht)) (P.mul_mem_right _ hv)
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,SetLike.mem_coe] at hx ⊢
    rcases hx with rfl|rfl
    · rw [←map_ofNat j 2]
      exact Ideal.mem_map_of_mem j (show (2:A) ∈ center from v2)
    · exact Ideal.mem_map_of_mem j (show v ∈ center from vv)

theorem stalkPrincipal (L : Ideal Stalk) (hs : ∀ x : Stalk, 2*x ∈ L → x ∈ L) :
    L.IsPrincipal := by
  let _ := stalkNoetherian
  exact localPrincipal (R:=Stalk) (π:=2) (v:=j v) closedPoint L hs

theorem puncturedInfinityPIR (S : Type*) [CommRing S] [Algebra Stalk S]
    [IsLocalization.Away (2:Stalk) S] : IsPrincipalIdealRing S := by
  constructor
  intro I
  have hs : ∀ x : Stalk, 2*x ∈ I.under Stalk → x ∈ I.under Stalk := by
    intro x hx
    rw [Ideal.mem_under,map_mul] at hx
    exact (I.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit 2)).mp hx
  have hh := stalkPrincipal _ hs
  have he := hh.map_ringHom (algebraMap Stalk S)
  rwa [IsLocalization.map_under (.powers (2:Stalk)) S I] at he

end
end F517Half.CInfinity

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A077 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part077 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial F517Half.GoodTwo F517Half.Overlap F517BoundedPole
noncomputable section

theorem fiber_unit {w : Fiber} (hu : IsUnit w) : w = 1 := by
  have hn := natDegree_eq_zero_of_isUnit (hu.map QuadraticAlgebra.norm)
  obtain ⟨hr,hi⟩ := (fiberBounds w 0).mp hn.le
  have hi' : w.im = 0 := hi.resolve_right (by omega)
  have hd : w.re.natDegree = 0 := by
    rcases hr with h|h
    · rw [h,natDegree_zero]
    · omega
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
  have hc' : c ≠ 0 := by
    intro e
    apply hu.ne_zero
    apply QuadraticAlgebra.ext
    · change w.re = 0
      rw [←hc,e,map_zero]
    · exact hi'
  have hone : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc'
  apply QuadraticAlgebra.ext
  · change w.re = 1
    rw [←hc,hone,map_one]
  · exact hi'

end
end F517Half.LocalTwo

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A078 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part078 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section

def affine : B[X] →+* Integral := algebraMap _ _
def z : Integral := ⟨0,1⟩
def polyUnits : Submonoid B[X] where
  carrier := {p | down p.leadingCoeff ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change down (p*q).leadingCoeff ≠ 0
    rw [leadingCoeff_mul,map_mul]
    exact mul_ne_zero hp hq
def S := polyUnits.map affine
abbrev W := Localization S
def ρ : Integral →+* W := algebraMap _ _
def ψ := ρ.comp affine
def x : W := ψ X

theorem monicUnit (p : B[X]) (hp : p ∈ polyUnits) : IsUnit (ψ p) :=
  IsLocalization.map_units W (⟨affine p,p,hp,rfl⟩ : S)
theorem xUnit : IsUnit x := monicUnit X (by change down (X:B[X]).leadingCoeff ≠ 0; simp)
local instance ix : Invertible x := xUnit.invertible
def evalT : B[X] →+* W := eval₂RingHom (ψ.comp C) (⅟x)

theorem evalX (p : B[X]) : eval₂ (ψ.comp C) x p = ψ p := by
  have h : eval₂RingHom (ψ.comp C) x=ψ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ (ψ.comp C) x (C a) = _
      rw [eval₂_C];rfl
    · change eval₂ (ψ.comp C) x X = _
      rw [eval₂_X];rfl
  exact DFunLike.congr_fun h p

theorem reflectX (p : B[X]) : evalT p.reverse*x^p.natDegree = ψ p := by
  rw [←evalX]
  exact eval₂_reverse_mul_pow (ψ.comp C) x p

theorem reflectT (p : B[X]) : ψ p.reverse*(⅟x)^p.natDegree=evalT p := by
  have h := eval₂_reverse_mul_pow (ψ.comp C) (⅟x) p
  rw [invOf_invOf,evalX] at h
  exact h

theorem evalTUnit (p : B[X]) (hp : down (p.coeff 0) ≠ 0) : IsUnit (evalT p) := by
  have h : p.reverse.coeff p.natDegree=p.coeff 0 := by
    rw [coeff_reverse,revAt_le le_rfl,tsub_self]
  have hne : p.reverse.coeff p.natDegree ≠ 0 := by intro e; exact hp (by rw [← h,e,map_zero])
  have hd := le_antisymm (reverse_natDegree_le p) (le_natDegree_of_ne_zero hne)
  have hg : p.reverse ∈ polyUnits := by
    change down p.reverse.leadingCoeff ≠ 0
    rw [leadingCoeff,hd,h]
    exact hp
  rw [←reflectT]
  exact (monicUnit _ hg).mul ((isUnit_of_invertible (⅟x)).pow _)

theorem zEquation : z*z=affine (X^17+5^16)-390625*z := by
  apply QuadraticAlgebra.ext
  · change 0*0+(X^17+5^16)*1*1=X^17+5^16-(390625*0+(X^17+5^16)*0*1)
    ring
  · change 0*1+1*0+(-390625)*1*1=0-(390625*1+0*0+(-390625)*0*1)
    ring

def y := ρ z * (⅟x)^9

theorem yEquation : y*y=evalT (X+5^16*X^18)+evalT (-390625*X^9)*y := by
  have h := congrArg ρ zEquation
  rw [map_mul,map_sub,map_mul,map_ofNat] at h
  change ρ z*ρ z= ψ (X^17+5^16)-390625*ρ z at h
  rw [map_add,map_pow,map_pow,map_ofNat] at h
  change ρ z*ρ z=x^17+5^16-390625*ρ z at h
  have hx : x^17*(⅟x)^17=1 := by rw [←mul_pow,mul_invOf_self,one_pow]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,
    show evalT X=⅟x from eval₂_X _ _]
  unfold y
  calc
    _ = (ρ z*ρ z)*(⅟x)^18 := by ring
    _ = (x^17*(⅟x)^17)*(⅟x)+5^16*(⅟x)^18 + -(390625:W)*(⅟x)^9*(ρ z*(⅟x)^9) := by rw [h];ring
    _ = _ := by rw [hx];ring

def raw : A →+* W where
  toFun a := evalT a.re+evalT a.im*y
  map_zero' := by simp
  map_one' := by change evalT 1+evalT 0*y=1; simp
  map_add' a b := by simp;ring
  map_mul' a b := by
    have hy := yEquation
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul] at hy ⊢
    calc
      _ = evalT a.re * evalT b.re +
          (evalT a.re*evalT b.im+evalT a.im*evalT b.re)*y +
          evalT a.im*evalT b.im*(y*y) := by rw [hy];ring
      _ = _ := by ring

theorem rawBase (p : B[X]) : raw (base p)=evalT p := by
  change evalT p+evalT 0*y=evalT p
  simp

theorem rawUnit (a : center.primeCompl) : IsUnit (raw a) := by
  have ha : val a.val ≠ 0 := a.prop
  have h0 : down ((QuadraticAlgebra.norm a.val).coeff 0) ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, QuadraticAlgebra.norm_def]
    change down (a.val.re.eval 0) ≠ 0 at ha
    simp [ha]
  have hu := (rawBase (QuadraticAlgebra.norm a.val)).symm ▸ evalTUnit _ h0
  change IsUnit (raw (algebraMap B[X] A (QuadraticAlgebra.norm a.val))) at hu
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

def gluing : Stalk →+* W := IsLocalization.lift rawUnit
theorem glue (a : A) : gluing (j a)=raw a := IsLocalization.lift_eq rawUnit _

end
end F517Half.COverlap
end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Invertible x := ix
local instance : Algebra Integral Rational := chartAlgebra

theorem homogenize (a : Integral) : ∃ (b : A) (n : ℕ), raw b*x^n=ρ a := by
  let m := a.re.natDegree
  let n := a.im.natDegree
  let p := a.re.reverse * X^(n+9)
  let q := a.im.reverse * X^m
  refine ⟨⟨p,q⟩,m+n+9,?_⟩
  have hr : a=affine a.re + affine a.im * z := by
    apply QuadraticAlgebra.ext
    · change a.re=a.re+(a.im*0+(X^17+5^16)*0*1)
      ring
    · change a.im=0+(a.im*1+0*0+(-390625)*0*1)
      ring
  have hh : ρ a=ψ a.re + ψ a.im*ρ z := by
    change ρ a=ρ (affine a.re)+ρ (affine a.im)*ρ z
    rw [←map_mul,←map_add,←hr]
  change (evalT p+evalT q*y)*x^(m+n+9)=ρ a
  unfold p q y
  rw [map_mul,map_pow,map_mul,map_pow,show evalT X=⅟x from eval₂_X _ _]
  have h1 (k : ℕ) : (⅟x)^k*x^k=1 := by rw [←mul_pow,invOf_mul_self,one_pow]
  calc
    _ = (evalT a.re.reverse*x^m)*((⅟x)^(n+9)*x^(n+9)) +
         (evalT a.im.reverse*x^n)*ρ z*((⅟x)^(m+9)*x^(m+9)) := by simp only [pow_add];ring
    _ = ρ a := by rw [h1,h1, mul_one,mul_one,show evalT a.re.reverse*x^m=ψ a.re from reflectX _,
                       show evalT a.im.reverse*x^n=ψ a.im from reflectX _,hh]

theorem scaledCover (w : W) : ∃ (b : Stalk) (u : W), IsUnit u ∧ gluing b=w*u := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  obtain ⟨b,n,he⟩ := homogenize a
  have hn := xUnit.pow n
  obtain ⟨y,hy⟩ := hn.exists_right_inv
  refine ⟨j b,ρ s*y, (IsLocalization.map_units W s).mul (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hy⟩),?_⟩
  rw [glue,← mul_assoc]
  change raw b=IsLocalization.mk' W a s * algebraMap Integral W s * y
  rw [IsLocalization.mk'_spec]
  change raw b=ρ a*y
  rw [← he,mul_assoc,hy,mul_one]

theorem glueContraction (J : Ideal W) : (J.comap gluing).map gluing = J := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro w hw
  obtain ⟨b,u,hu,hb⟩ := scaledCover w
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [←hb]
  exact Ideal.mem_map_of_mem _ (show gluing b ∈ J by rw [hb];exact J.mul_mem_right _ hw)

theorem satExtend {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    ∀ w : W, 2*w ∈ I.map ρ → w ∈ I.map ρ := by
  intro w hw
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  have hs : IsUnit (ρ s) := IsLocalization.map_units W s
  have he : IsLocalization.mk' W a s * ρ s=ρ a := IsLocalization.mk'_spec W a s
  have h := (I.map ρ).mul_mem_right (ρ s) hw
  rw [mul_assoc,he,←map_ofNat ρ 2,←map_mul] at h
  obtain ⟨b,hb,hh⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I (2*a)).mp h
  rw [mul_left_comm] at hh
  apply (Ideal.mul_unit_mem_iff_mem _ hs).mp
  rw [he]
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I a).mpr ⟨b,hb,hi _ hh⟩

theorem onOverlap {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    (I.map ρ).IsPrincipal := by
  have hs : ∀ x : Stalk, 2*x ∈ (I.map ρ).comap gluing → x ∈ (I.map ρ).comap gluing := by
    intro x hx
    rw [Ideal.mem_comap,map_mul,map_ofNat] at hx
    exact satExtend hi _ hx
  have hh := (stalkPrincipal _ hs).map_ringHom gluing
  rwa [glueContraction] at hh

theorem principalAtInfinity (I : Ideal Rational) : ((I.comap inc).map ρ).IsPrincipal := by
  apply onOverlap
  intro x hx
  rw [Ideal.mem_comap,map_mul] at hx
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact (I.unit_mul_mem_iff_mem h).mp hx

end
end F517Half.COverlap
end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A083 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part083 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem clearFinite (I L : Ideal Integral) (h : I.map ρ ≤ L.map ρ) :
    ∃ s : S, ∀ a ∈ I, s.val*a ∈ L := by
  let _ := integralNoetherian
  have hh : ∀ J : Ideal Integral, J.FG →
      (J.map ρ ≤ L.map ρ → ∃ s : S, ∀ a ∈ J, s.val*a ∈ L) := by
    apply Submodule.fg_induction
    · intro x hx
      have h1 : ρ x ∈ L.map ρ := hx (Ideal.mem_map_of_mem ρ
        (show x ∈ Ideal.span {x} from Ideal.subset_span (by simp)))
      obtain ⟨s,hs,h2⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W L x).mp h1
      refine ⟨⟨s,hs⟩,?_⟩
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {x} from ha)
      change s*(x*b) ∈ L
      rw [←mul_assoc]
      exact L.mul_mem_right _ h2
    · intro J K _ _ hJ hK hsup
      obtain ⟨s,hs⟩ := hJ ((Ideal.map_mono le_sup_left).trans hsup)
      obtain ⟨u,hu⟩ := hK ((Ideal.map_mono le_sup_right).trans hsup)
      refine ⟨s*u,?_⟩
      intro a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      change (s.val*u.val)*(b+c) ∈ L
      rw [mul_add,mul_comm s.val u.val, mul_assoc u.val s.val b,mul_comm u.val s.val,mul_assoc]
      exact L.add_mem (L.mul_mem_left _ (hs b hb)) (L.mul_mem_left _ (hu c hc))
  exact hh I (IsNoetherian.noetherian I) h

theorem clearGenerator (I : Ideal Integral) (h : (I.map ρ).IsPrincipal) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ b ∈ I, a ∣ affine p*b := by
  let y := Submodule.IsPrincipal.generator (I.map ρ)
  have hy : y ∈ I.map ρ := Submodule.IsPrincipal.generator_mem _
  obtain ⟨⟨⟨a,ha⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff S W).mp hy
  have hI : I.map ρ = (Ideal.span {a}).map ρ := by
    rw [Ideal.map_span,Set.image_singleton]
    change y*ρ s=ρ a at he
    have hu : IsUnit (ρ s) := IsLocalization.map_units W s
    rw [←he,Ideal.span_singleton_mul_right_unit hu]
    exact (Ideal.span_singleton_generator _).symm
  obtain ⟨⟨b,⟨p,hp,rfl⟩⟩,hb⟩ := clearFinite I _ hI.le
  exact ⟨a,ha,p,hp,fun t ht => Ideal.mem_span_singleton.mp (hb t ht)⟩

theorem clearRational (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨b,hb,p,hp,hd⟩ := clearGenerator _ (principalAtInfinity I)
  refine ⟨inc b,hb,p,hp,?_⟩
  intro x hx
  obtain ⟨n,t,ht⟩ := denomChart x
  have ht' : t ∈ I.comap inc := by rw [Ideal.mem_comap,←ht];exact I.mul_mem_right _ hx
  have h := map_dvd inc (hd t ht')
  rw [map_mul,←ht,←mul_assoc] at h
  have hu : IsUnit (2:Rational) := by
    let _ := awayChart
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  exact (hu.pow n).dvd_mul_right.mp h

theorem unitLC {b : B} (hb : down b ≠ 0) : IsUnit b := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
  have ha : a ∈ M := by
    intro h
    apply hb
    apply (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mpr
    rw [mul_zero]
    exact h
  have hh : IsUnit (algebraMap ℤ B a) := IsLocalization.map_units B (⟨a,ha⟩ : M)
  rw [←IsLocalization.mk'_spec B a s] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem clearMonic (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p.Monic ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨a,ha,p,hp,hd⟩ := clearRational I
  obtain ⟨c,hc⟩ := (unitLC (b:=p.leadingCoeff) hp).exists_right_inv
  refine ⟨a,ha,p*C c,?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  · intro t ht
    rw [map_mul,map_mul,mul_comm (inc (affine p)),mul_assoc]
    exact dvd_mul_of_dvd_right (hd t ht) _

theorem affineNe {p : B[X]} (hp : p.Monic) : inc (affine p) ≠ 0 := by
  intro h
  rw [←map_zero inc] at h
  exact hp.ne_zero (congrArg QuadraticAlgebra.re (incInj h))

theorem normalizeIdeal (I : Ideal Rational) (hi : I ≠ ⊥) :
    ∃ (J : Ideal Rational) (p : B[X]) (a : Rational),
      p.Monic ∧ inc (affine p) ∈ J ∧ a ≠ 0 ∧
      Ideal.span {a}*J = Ideal.span {inc (affine p)}*I := by
  let _ := rationalDomain
  obtain ⟨a,ha,p,hp,hd⟩ := clearMonic I
  let r := inc (affine p)
  have hn : a ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro t ht
    have hu := hd t ht
    rw [e,zero_dvd_iff] at hu
    exact (mul_eq_zero.mp hu).resolve_left (affineNe hp)
  let J := (Ideal.span {r}*I).colon {a}
  refine ⟨J,p,a,hp,?_,hn,?_⟩
  · exact Submodule.mem_colon_singleton.mpr (Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩)
  · apply Ideal.ext
    intro t
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mul_comm a z]
      exact Submodule.mem_colon_singleton.mp hz
    · intro ht
      obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht
      obtain ⟨b,hb⟩ := hd x hx
      refine ⟨b,Submodule.mem_colon_singleton.mpr ?_,hb.symm⟩
      change b*a ∈ Ideal.span {inc (affine p)}*I
      rw [mul_comm b a,←hb]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A087 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part087 by bangbangcow. -/
noncomputable section
namespace F517Half.CPole
open Polynomial LocalTwo GoodTwo
open COverlap (unitLC)
variable {x y : ℚ}

theorem unit_or_den (x : ℚ) :
    (∃ a : B, up a=x) ∨ ∃ n : ℕ, 0<n ∧ ∃ a : B, down a ≠ 0 ∧ x*2^n=up a := by
  classical
  let n := Nat.find (clearQ x)
  obtain ⟨a,ha⟩ := Nat.find_spec (clearQ x)
  change x*2^n=up a at ha
  by_cases hz : n=0
  · left;exact ⟨a,by simpa [hz] using ha.symm⟩
  right
  refine ⟨n,Nat.pos_of_ne_zero hz,a,?_,ha⟩
  intro h
  obtain ⟨b,hb⟩ := downKer.mp h
  have he : x*2^(n-1)=up b := by
    rw [hb,map_mul,map_ofNat] at ha
    apply mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),ha,mul_comm]
  exact (Nat.find_min (clearQ x) (show n-1 < n by omega)) ⟨b,he⟩

theorem inv_parameter (h : ¬∃ a : B, up a=x) : ∃ t : B, down t=0 ∧ x*up t=1 := by
  obtain ⟨n,hn,a,ha,he⟩ := (unit_or_den x).resolve_left h
  obtain ⟨b,hb⟩ := (unitLC ha).exists_right_inv
  refine ⟨2^n*b,?_,?_⟩
  · rw [map_mul,map_pow,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',zero_mul]
  · rw [map_mul,map_pow,map_ofNat,←mul_assoc,he,←map_mul,hb,map_one]

theorem integral_root {t : B} {z : ℚ}
    (he : z^2+390625*(up t)^9*z=up t+5^16*(up t)^18) :
    ∃ l : B, up l=z ∧ l^2+390625*t^9*l=t+5^16*t^18 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+390625*t^9*a*2^n=(t+5^16*t^18)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*he
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem prime_two : Prime (2:B) := by
  have h2 : (2:B) ≠ 0 := by
    intro h
    have he := congrArg up h
    rw [map_ofNat,map_zero] at he
    norm_num at he
  refine ⟨h2,?_,?_⟩
  · intro h
    have hn := (h.map down).ne_zero
    exact hn (by rw [map_ofNat];decide)
  · intro a b h
    rw [←downKer,map_mul,mul_eq_zero] at h
    exact h.imp downKer.mp downKer.mp

theorem max_order {l : B} (h0 : l ≠ 0) (h : down l = 0) :
    ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨e,he,he'⟩ := (FiniteMultiplicity.of_prime_left prime_two h0).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 l,?_,e,mt downKer.mp he',he⟩
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero,one_mul] at he
  exact he' (downKer.mp (by rwa [←he]))

theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^9 ∧
      l^2+390625*t^9*l=t+5^16*t^18 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^9)^2 + 390625*(up t)^9*(y*(up t)^9)=up t+5^16*(up t)^18 := by
    have h0 : x^17*(up t)^18=up t := by rw [pow_succ (up t) 17,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^18*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 18 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^16*t^17) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+390625*t^9)*c
  have hw : down w=0 := by
    rw [show w=(l+390625*t^9)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F517Half.CPole

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A088 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part088 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B)

noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem dividePrincipal {D : Type*} [CommRing D] [IsDomain D] (I : Ideal D) {a s : D}
    (ha : a ≠ 0) (hs : s ≠ 0) (h : Ideal.span {a}*I=Ideal.span {s}) :
    ∃ t : D, t ≠ 0 ∧ I=Ideal.span {t} := by
  have hh : s ∈ Ideal.span {a}*I := by rw [h];exact Ideal.subset_span (by simp)
  obtain ⟨t,_,ht⟩ := Ideal.mem_span_singleton_mul.mp hh
  refine ⟨t,fun e => hs (by rw [←ht,e,mul_zero]),?_⟩
  apply (Ideal.span_singleton_mul_left_inj ha).mp
  rw [mul_comm I,h,Ideal.span_singleton_mul_span_singleton,mul_comm t,ht]

def HasHalf (I : Ideal Rational) : Prop :=
  ∃ (J : Ideal Rational) (s : Rational), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

def Good (I : Ideal Rational) : Prop :=
  ∃ p : B[X], p.Monic ∧ inc (affine p) ∈ I

theorem Good.nonzero {I : Ideal Rational} (hi : Good I) : I ≠ ⊥ := by
  obtain ⟨p,hp,hm⟩ := hi
  rintro he
  rw [he,Submodule.mem_bot] at hm
  exact affineNe hp hm

theorem Good.mul {I J : Ideal Rational} (hi : Good I) (hj : Good J) : Good (I*J) := by
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨q,hq,hn⟩ := hj
  refine ⟨p*q,hp.mul hq,?_⟩
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_mul hm hn

theorem normalizedHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (s : Rational), Good L ∧ s ≠ 0 ∧ Good (Ideal.span {s}) ∧
      L^2=Ideal.span {s}*I := by
  let _ := rationalDomain
  obtain ⟨J,s,hs,he⟩ := h
  have hj : J ≠ ⊥ := by
    intro e
    rw [e,sq,Ideal.bot_mul,Ideal.mul_bot] at he
    exact hs (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨K,p,a,hp,hm,ha,hk⟩ := normalizeIdeal J hj
  have hg : Good K := ⟨p,hp,hm⟩
  let t := inc (affine p)
  have hr : Ideal.span {a^2}*(I*K^2) = Ideal.span {t^2*s} := by
    calc
      _ = I*(Ideal.span {a}*K)^2 := by rw [←Ideal.span_singleton_pow];ring
      _ = I*(Ideal.span {t}*J)^2 := by rw [hk]
      _ = Ideal.span {t}^2*(I*J^2) := by ring
      _ = _ := by rw [he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  obtain ⟨r,hr0,hr⟩ := dividePrincipal _ (pow_ne_zero 2 ha) (mul_ne_zero (pow_ne_zero 2 (affineNe hp)) hs) hr
  refine ⟨I*K,r,hi.mul hg,hr0,?_,?_⟩
  · rw [←hr,sq]
    exact hi.mul (hg.mul hg)
  · rw [←hr];ring

theorem redZero {x : Integral} : CLocalTwo.red x=0 ↔ 2 ∣ x := by
  rw [←RingHom.mem_ker,redKer,Ideal.mem_span_singleton]

theorem primitiveGenerator {s : Rational} (hs : s ≠ 0) :
    ∃ u : Integral, CLocalTwo.red u ≠ 0 ∧ Ideal.span {s}=Ideal.span {inc u} := by
  let _ := integralDomain
  let _ := integralNoetherian
  let _ := rationalDomain
  let _ := awayChart
  obtain ⟨n,x,hx⟩ := denomChart s
  have hu : IsUnit (2:Rational) := by
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact mul_ne_zero hs (hu.pow n).ne_zero hx
  have hd : FiniteMultiplicity (2:Integral) x := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have he : x ∈ ⨅ k : ℕ, RingHom.ker CLocalTwo.red^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [redKer,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top CLocalTwo.red),Submodule.mem_bot] at he
    exact hn he
  obtain ⟨u,he,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,mt redZero.mp ho,?_⟩
  rw [he,map_mul,map_pow,map_ofNat] at hx
  rw [←Ideal.span_singleton_mul_right_unit (x:=s) (hu.pow n),hx,
      Ideal.span_singleton_mul_left_unit (hu.pow _)]

theorem contractPrimitive {u : Integral} (hu : CLocalTwo.red u ≠ 0) :
    (Ideal.span {inc u}).comap inc=Ideal.span {u} := by
  let _ := integralDomain
  let _ := ASDomain chartSeventeen
  apply Ideal.ext
  intro t
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨?_,map_dvd inc⟩
  rintro ⟨x,hx⟩
  obtain ⟨n,b,hb⟩ := denomChart x
  have e : t*2^n=u*b := by apply incInj;rw [map_mul,map_mul,map_pow,map_ofNat,hx,mul_assoc,hb]
  clear x hx hb
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using e⟩
  | succ n ih =>
    have hd : 2 ∣ u*b := by rw [←e,pow_succ (2:Integral) n,←mul_assoc];exact dvd_mul_left _ _
    rw [← redZero,map_mul] at hd
    obtain ⟨d,rfl⟩ := redZero.mp ((mul_eq_zero.mp hd).resolve_left hu)
    apply ih d
    apply mul_right_cancel₀ twoNe
    rw [pow_succ (2:Integral) n,←mul_assoc, mul_comm (2:Integral) d,←mul_assoc] at e
    exact e

theorem integralHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (u : Integral), Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨L,s,hL,hs,⟨p,hp,hp'⟩,he⟩ := normalizedHalf I hi h
  obtain ⟨u,hu,hg⟩ := primitiveGenerator hs
  refine ⟨L,u,hL,hu,⟨p,hp,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg]
    exact hp'
  · rw [←contractPow,he,contractMul,hg,contractPrimitive hu]

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A093 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part093 by bangbangcow. -/
noncomputable section
namespace F517Half.CPole
open Polynomial GoodTwo F517Profile
open LocalTwo (B up down)
open COverlap (unitLC)

def base : B[X] := X^17+5^16

def err (t w : B) : B[X] :=
  5^16*C w*X*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7) +
  (5^16*C w*(C t)^8-390625)*X^9*(1+C t*X+(C t*X)^2+(C t*X)^3+(C t*X)^4+(C t*X)^5+(C t*X)^6+(C t*X)^7+(C t*X)^8)

def raw (t l w : B) := base + C l*err t w

variable {t l w : B}

theorem cover (htw : t=l*w) (he : l^2+390625*t^9*l=t+5^16*t^18) :
    (1-C t*X)*raw t l w = X^17+5^16-390625*C l*X^9-(C l)^2*X^18 := by
  have he' := congrArg (C : B →+* B[X]) he
  simp only [map_pow,map_add,map_mul,map_ofNat] at he'
  have ht : C t=C l*C w := by rw [htw,map_mul]
  unfold raw err base
  rw [ht] at he' ⊢
  linear_combination X^18*he'

theorem err_reduction (ht : down t=0) (hw : down w=0) :
    (err t w).map down = (X:K[X])^9 := by
  simp only [err,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_ofNat,map_C,map_X,ht,hw,map_zero,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 8 ≠ 0),add_zero,mul_one]
  rw [←map_ofNat (C : K →+* K[X]) 390625,show (390625:K)=1 by decide,map_one]
  have hn : (-1 : K[X]) = 1 := by
    rw [←map_one (C : K →+* K[X]),←map_neg,show (-1:K)=1 by decide]
  rw [zero_sub,hn,one_mul,zero_add]

theorem base_coeff : base.coeff 17 = 1 := by
  rw [base,coeff_add,coeff_X_pow_self,←map_ofNat (C : B →+* B[X]) 5,←map_pow,coeff_C]
  norm_num

theorem raw_degree (t l w : B) : (raw t l w).natDegree ≤ 17 := by
  unfold raw base err
  compute_degree

theorem err_top (ht : down t=0) (hw : down w=0) : down ((err t w).coeff 17)=0 := by
  rw [← coeff_map,err_reduction ht hw,coeff_X_pow];decide

theorem normal (ht : down t=0) (hw : down w=0)
    {k : ℕ} {e : B} (he : down e ≠ 0) (hl : l=2^k*e) :
    ∃ c : B, IsUnit c ∧ (C c*raw t l w).Monic ∧
      (C c*raw t l w).natDegree=17 ∧ Perturb down k 17 8 (C c*raw t l w) base := by
  have hq := err_top ht hw
  have hu : down (1+l*(err t w).coeff 17)=1 := by rw [map_add,map_mul,hq,mul_zero,add_zero,map_one]
  obtain ⟨c,hc⟩ := (unitLC (by rw [hu];exact one_ne_zero)).exists_left_inv
  have hc1 : down c=1 := by
    have h := congrArg down hc
    rwa [map_mul,hu,mul_one,map_one] at h
  have hcu := unitLC (by rw [hc1];exact one_ne_zero)
  have hm : (C c*raw t l w).coeff 17 = 1 := by
    rw [coeff_C_mul,raw,coeff_add,coeff_C_mul,base_coeff,hc]
  have hd : (C c*raw t l w).natDegree ≤ 17 := by
    rw [natDegree_C_mul hcu.ne_zero];exact raw_degree _ _ _
  refine ⟨c,hcu,monic_of_natDegree_le_of_coeff_eq_one 17 hd hm,?_,?_⟩
  · exact hd.antisymm (le_natDegree_of_ne_zero (by rw [hm];exact one_ne_zero))
  let E := C e*C c*(err t w-C ((err t w).coeff 17)*base)
  have her : E.map down = X^9 := by
    have h1 : down e=1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ he
    rw [show E=C e*C c*(err t w-C ((err t w).coeff 17)*base) by rfl,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_C,h1,hc1,hq,
      map_zero,map_one,zero_mul,sub_zero,one_mul,one_mul,err_reduction ht hw]
  refine ⟨E,?_,by rw [her];exact pow_ne_zero _ X_ne_zero,by rw [her,natDegree_X_pow]⟩
  have heq := congrArg (C : B →+* B[X]) hc
  rw [hl] at heq
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at heq
  unfold E raw
  rw [hl,map_mul,map_pow,map_ofNat]
  linear_combination base*heq

end F517Half.CPole

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A094 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part094 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B)
noncomputable section

/-- Stop at the first ideal which cannot be halved, or at the requested depth. -/
theorem maximal (k : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral),
      n ≤ k ∧ (n=k ∨ ¬ HasHalf L) ∧ Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  let _ := ASDomain chartSeventeen
  induction k generalizing I with
  | zero =>
    refine ⟨0,I,1,le_rfl,Or.inl rfl,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
    rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]
  | succ k ih =>
    by_cases h : HasHalf I
    · obtain ⟨J,v,hJ,hv,⟨p,hp,hvp⟩,hstep⟩ := integralHalf I hi h
      obtain ⟨n,L,u,hn,hstop,hL,hu,⟨q,hq,huq⟩,hit⟩ := ih J hJ
      refine ⟨n+1,L,u^2*v,Nat.succ_le_succ hn,hstop.imp_left (fun e => by omega),
        hL,?_,⟨q^2*p,(hq.pow _).mul hp,?_⟩,?_⟩
      · rw [map_mul,map_pow];exact mul_ne_zero (pow_ne_zero 2 hu) hv
      · rw [map_mul,map_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd huq _) hvp
      · rw [pow_succ (2:ℕ) n,pow_mul,hit,mul_pow,hstep,
          ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
        ring
    · refine ⟨0,I,1,Nat.zero_le _,Or.inr h,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
      rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A095 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part095 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

open Overlap (qaBounds fiberBounds)

theorem integralBounds (z : Integral) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  · rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_neg,←map_ofNat (C : B →+* B[X]) 390625,natDegree_C];decide

theorem redNorm (z : Integral) : (CLocalTwo.red z).norm=downP z.norm := by
  have hre : (CLocalTwo.red z).re=downP z.re := by
    change downP z.re-0*downP z.im=_
    ring
  have him : (CLocalTwo.red z).im=downP z.im := rfl
  have h5 : (5:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
  have h6 : -(390625:K[X])=1 := by
    rw [← map_ofNat (C : K →+* K[X]) 390625,←map_neg,show (-(390625:K))=1 by decide,map_one]
  simp only [QuadraticAlgebra.norm_def,hre,him,map_add,map_mul,map_neg,map_ofNat,
     map_sub,map_pow,show downP X=X from Polynomial.map_X _,h5,h6,one_pow]

theorem normUnit {u : Integral} {p : B[X]} (hp : p.Monic) (hu : u ∣ affine p) :
    IsUnit u.norm.leadingCoeff := by
  have h := map_dvd QuadraticAlgebra.norm hu
  unfold affine at h
  rw [QuadraticAlgebra.norm_algebraMap] at h
  obtain ⟨v,hv⟩ := h
  have hc := (hp.pow 2).leadingCoeff
  rw [hv,leadingCoeff_mul] at hc
  exact isUnit_of_mul_isUnit_left (by rw [hc];exact isUnit_one : IsUnit (u.norm.leadingCoeff*v.leadingCoeff))

theorem redNormDegree {u : Integral} (hu : IsUnit u.norm.leadingCoeff) :
    (CLocalTwo.red u).norm.natDegree=u.norm.natDegree := by
  rw [redNorm]
  exact natDegree_map_eq_of_isUnit_leadingCoeff down hu

theorem lowLift (g : Fiber) : ∃ k : Integral, CLocalTwo.red k=g ∧ k.norm.natDegree ≤ g.norm.natDegree := by
  obtain ⟨a,ha,ha'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.re)
  obtain ⟨b,hb,hb'⟩ := exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective downSurj g.im)
  refine ⟨⟨a,b⟩,QuadraticAlgebra.ext ?_ hb,?_⟩
  · change downP a-0*downP b=g.re
    rw [zero_mul,sub_zero];exact ha
  · rw [integralBounds]
    have hh := (fiberBounds g _).mp le_rfl
    change Bounded _ a b
    unfold Bounded Weight at *
    rw [natDegree_eq_of_degree_eq ha',natDegree_eq_of_degree_eq hb']
    exact ⟨hh.1.imp_left (fun h => degree_eq_bot.mp (ha'.trans (degree_eq_bot.mpr h))),
      hh.2.imp_left (fun h => degree_eq_bot.mp (hb'.trans (degree_eq_bot.mpr h)))⟩

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A097 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part097 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem redPow {m : ℕ} (hm : 0 < m) (e : Integral) : CLocalTwo.red (2^m*e) = 0 := by
  rw [redZero]
  exact dvd_mul_of_dvd_left (dvd_pow_self (2:Integral) hm.ne') _

theorem fiber_le {g l : Fiber} (hl : l ≠ 0) (he : Ideal.span {l} ≤ Ideal.span {g}) :
    g.norm.natDegree ≤ l.norm.natDegree := by
  obtain ⟨r,hr⟩ := (show g ∣ l from Ideal.span_singleton_le_span_singleton.mp he)
  have hn : g.norm*r.norm ≠ 0 := by rw [← map_mul,←hr];exact ASNormNe chartSeventeen hl
  rw [hr,map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

theorem fiber_degree {g l : Fiber} (hg : g ≠ 0) (hl : l ≠ 0) (he : Ideal.span {g}=Ideal.span {l}) :
    g.norm.natDegree=l.norm.natDegree :=
  le_antisymm (fiber_le hl he.ge) (fiber_le hg he.le)

local instance : IsDomain F517Residue.Special.S := F517Residue.Special.domain
noncomputable abbrev exponent := Nat.card (ClassGroup F517Residue.Special.S)

theorem exponent_odd : Odd exponent := F517Residue.Special.odd_card

def Approx (I : Ideal Integral) (M n : ℕ) : Prop :=
    ∃ k : Integral, CLocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ M ∧
      ∃ t ∈ I^exponent, ∃ e : Integral, k=t+2^n*e

theorem first (I : Ideal Integral) (g : Fiber) (hg : g ≠ 0)
    (he : (I.map CLocalTwo.red)^exponent=Ideal.span {g}) : Approx I g.norm.natDegree 1 := by
  obtain ⟨k,hk,hN⟩ := lowLift g
  have hh : g ∈ (I^exponent).map CLocalTwo.red := by rw [Ideal.map_pow,he];exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,ht'⟩ := (Ideal.mem_map_iff_of_surjective CLocalTwo.red redSurj).mp hh
  obtain ⟨e,ha⟩ := redZero.mp (show CLocalTwo.red (k-t)=0 by rw [map_sub,hk,ht',sub_self])
  refine ⟨k,by rw [hk];exact hg,hN,t,ht,e,?_⟩
  rw [pow_one];linear_combination ha

end
end F517Half.COverlap
end

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem powerApprox (I : Ideal Integral) {k t e : Integral} (ht : t ∈ I)
    (he : k=t+2*e) (n : ℕ) :
    ∃ q ∈ I^(2^n), ∃ c : Integral, k^(2^n)=q+2^(n+1)*c := by
  induction n with
  | zero => exact ⟨t,by simpa, e,by simpa⟩
  | succ n ih =>
    obtain ⟨q,hq,c,hc⟩ := ih
    rw [pow_succ (2:ℕ) n,pow_mul,pow_mul]
    exact square_lift _ (Nat.succ_pos n) hq hc

theorem residuePrincipal (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g} := by
  let _ := ASDomain chartSeventeen
  let _ := integralNoetherian
  let _ := integralDomain
  let _ := chartAlgebra
  let _ := awayChart
  exact F517Residue.Special.odd_principal _ (underNonzero redKer hi.nonzero)

end
end F517Half.COverlap
end

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A098 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part098 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile
open LocalTwo (B)

theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^17+5^16)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-390625)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 390625*(t.re*e.im+t.im*e.re) - 2*(X^17+5^16)*t.im*e.im + 2^r*e.norm,?_⟩
  simp only [QuadraticAlgebra.norm_def,hre,him]
  ring

theorem close_constant_mul {q F T : B[X]} (hq : q.Monic) (hF : F.natDegree ≤ q.natDegree)
    (hd : q ∣ T) {r : ℕ} {W : B[X]} (h : F = T + 2^r*W) :
    ∃ c : B, ∃ R : B[X], F = C c*q + 2^r*R := by
  have hd0 : (F /ₘ q).natDegree = 0 := by
    rw [natDegree_divByMonic F hq,Nat.sub_eq_zero_of_le hF]
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd0
  have hmod : F %ₘ q = 2^r*(W %ₘ q) := by
    rw [h, add_modByMonic, (modByMonic_eq_zero_iff_dvd hq).mpr hd,zero_add,
      ← map_ofNat (C:B →+* B[X]) 2,←map_pow,C_mul',C_mul',smul_modByMonic]
  refine ⟨c,W %ₘ q,?_⟩
  rw [hc,←hmod,mul_comm,add_comm,modByMonic_add_div]

theorem normCoeff (G H t e : Integral) (q : B[X]) (ε : B) (k : ℕ)
    (hq : q.Monic) (hG : G.norm.natDegree ≤ q.natDegree) (hd : q ∣ t.norm)
    (h : G=t+2^(k+1)*e) (hTop : TopAgree k q.natDegree H.norm G.norm)
    (hε : H.norm.coeff q.natDegree=ε) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨W,hw⟩ := norm_error G t e (k+1) h
  obtain ⟨c,R,hc⟩ := close_constant_mul hq hG hd hw
  have hu := hTop.trans (top_of_deep (by omega) hc)
  have he := hu q.natDegree (by omega)
  rw [hε,coeff_C_mul,hq.coeff_natDegree,mul_one] at he
  apply hu.trans
  intro i _
  rw [coeff_C_mul,coeff_C_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A102 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part102 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem baseZero : CharZero B := by
  constructor
  intro m n h
  have hh := congrArg LocalTwo.up h
  rw [map_natCast,map_natCast] at hh
  exact Nat.cast_injective hh
local instance : CharZero B := baseZero

def Near (I : Ideal Integral) (k : ℕ) (H : Integral) :=
  ∃ t ∈ I, ∃ e : Integral, H=t+2^k*e

variable {I : Ideal Integral} {n m k : ℕ} {H G Y : Integral}

theorem Near.zero (I : Ideal Integral) (n : ℕ) : Near I n 0 :=
  ⟨0,I.zero_mem,0,by rw [mul_zero,add_zero]⟩

theorem Near.weaken (h : Near I n H) (h' : m ≤ n) : Near I m H := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨d,hd⟩ := pow_dvd_pow (2:Integral) h'
  exact ⟨t,ht,d*e,by rw [he,hd,mul_assoc]⟩

theorem Near.sub (h : Near I n H) (h' : Near I n G) : Near I n (H-G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t-u,I.sub_mem ht hu,e-d,by rw [he,hd];ring⟩

theorem Near.compose (h : Near I (n+1) H) (h' : Near I n G) :
    Near I (n+1) (H+2*G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t+2*u,I.add_mem ht (I.mul_mem_left _ hu),e+d,
    by rw [he,hd,pow_succ (2:Integral) n];ring⟩

theorem Near.of_double (h : Near I (n+1) (2*H)) (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I) :
    Near I n H := by
  obtain ⟨t,ht,e,he⟩ := h
  refine ⟨H-2^n*e,hs _ ?_,e,by ring⟩
  rw [mul_sub,←mul_assoc,←pow_succ' (2:Integral) n,he,add_sub_cancel_right]
  exact ht

theorem Near.redmem (h : Near I n H) (hn : 0 < n) : CLocalTwo.red H ∈ I.map CLocalTwo.red := by
  obtain ⟨t,ht,e,he⟩ := h
  rw [he,map_add,redPow hn,add_zero]
  exact Ideal.mem_map_of_mem CLocalTwo.red ht

theorem Near.fixed {g : Fiber} (h : Near I n H) (hn : 0 < n)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hr : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ g.norm.natDegree) :
    CLocalTwo.red H = g := by
  have hh := h.redmem hn
  rw [he,Ideal.mem_span_singleton] at hh
  obtain ⟨r,hrr⟩ := hh
  have hm := ASNormNe chartSeventeen hr
  have hg := congrArg QuadraticAlgebra.norm hrr
  rw [map_mul] at hg
  have h0 := mul_ne_zero_iff.mp (hg ▸ hm : g.norm*r.norm ≠ 0)
  have h1 := congrArg natDegree hg
  rw [natDegree_mul h0.1 h0.2] at h1
  have h2 : (CLocalTwo.red H).norm.natDegree ≤ H.norm.natDegree := by
    rw [redNorm];exact natDegree_map_le
  have hd : r.norm.natDegree=0 := by omega
  have hu : IsUnit r := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr
      (fun e => h0.2 (by rw [←hc,e,map_zero])),hc⟩
  rw [hrr,LocalTwo.fiber_unit hu,mul_one]

theorem decompose {H G E : Integral} (he : G=H+2^k*E) :
    G.re=H.re+2^k*E.re ∧ G.im=H.im+2^k*E.im := by
  rw [he,←map_ofNat affine 2,←map_pow]
  change H.re+(2^k*E.re+(X^17+5^16)*0*E.im)=_ ∧
    H.im+(2^k*E.im+0*E.re+(-390625)*0*E.im)=_
  simp

theorem halveBudget {R : Integral} (hH : H.norm.natDegree ≤ m)
    (hG : G.norm.natDegree ≤ m) (hr : H-G=2*R) : R.norm.natDegree ≤ m := by
  have he : H=G+2^1*R := by rw [pow_one];linear_combination hr
  have hc := decompose he
  rw [integralBounds] at hH hG ⊢
  exact F517Profile.bounded_diff hG hH hc.1 hc.2

theorem combineBudget {R : Integral} (hG : G.norm.natDegree ≤ m)
    (hR : R.norm.natDegree ≤ m) : (G+2*R).norm.natDegree ≤ m := by
  have hc := decompose (show G+2*R=G+2^1*R by rw [pow_one])
  rw [integralBounds] at hG hR ⊢
  rw [hc.1,hc.2]
  have h2 : Weight 0 0 ((2:B[X])^1) := by
    right;rw [pow_one,← map_ofNat (C:B →+* B[X]) 2,natDegree_C]
  constructor
  · exact add_weight hG.1 (by simpa using mul_weight h2 hR.1)
  · exact add_weight hG.2 (by simpa using mul_weight h2 hR.2)

theorem extend_one {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hY : Near I (k+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ G : Integral, Near I (k+1) G ∧ G.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ E : Integral, G=H+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,Near.zero _ _,by simp,-H,by simp⟩
  | succ k ih =>
    have chooseY : ∃ A : Integral, Near I (k+2) A ∧ A.norm.natDegree ≤ g.norm.natDegree ∧
        CLocalTwo.red H=CLocalTwo.red A := by
      by_cases h0 : CLocalTwo.red H=0
      · exact ⟨0,Near.zero _ _,by simp,by rw [h0,map_zero]⟩
      · exact ⟨Y,hY,hY',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hY.fixed (Nat.succ_pos _) he hyr hY').symm⟩
    obtain ⟨A,hA,hA',hra⟩ := chooseY
    obtain ⟨R,hR⟩ := redZero.mp (show CLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub (hA.weaken (Nat.le_succ _))
    rw [hR] at hh
    obtain ⟨S,hS,hS',E,hE⟩ := ih (hY.weaken (Nat.le_succ _)) (hh.of_double hs)
      (halveBudget hH' hA' hR)
    refine ⟨A+2*S,hA.compose hS,combineBudget hA' hS',E,?_⟩
    rw [hE,pow_succ (2:Integral) k]
    linear_combination -hR

theorem near_degree {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0) :
    g.norm.natDegree ≤ H.norm.natDegree := by
  have hm := hH.redmem hk
  rw [he] at hm
  have hl : g.norm.natDegree ≤ (CLocalTwo.red H).norm.natDegree :=
    fiber_le hH' ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  apply hl.trans
  rw [redNorm]
  exact natDegree_map_le

theorem match_degree {g : Fiber} {q : B[X]} (hq : q.Monic)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hd : ∀ t ∈ I, q ∣ t.norm)
    (hY : Near I (n+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0)
    (hN : H.norm.natDegree ≤ q.natDegree) :
    g.norm.natDegree=q.natDegree := by
  apply le_antisymm ((near_degree he hH hk hH').trans hN)
  have hh := hY.fixed (Nat.succ_pos n) he hyr hY'
  have hg : g ≠ 0 := hh ▸ hyr
  obtain ⟨t,ht,e,hT⟩ := hY
  rw [hT,map_add,redPow (Nat.succ_pos n),add_zero] at hh
  have h : q.map down ∣ g.norm := by
    rw [←hh, redNorm]
    obtain ⟨v,hv⟩ := hd _ ht
    refine ⟨downP v,?_⟩
    rw [hv,map_mul];rfl
  obtain ⟨z,hz⟩ := h
  have h0 : q.map down*z ≠ 0 := by rw [←hz];exact ASNormNe chartSeventeen hg
  rw [hz,natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hq.natDegree_map]
  exact Nat.le_add_right _ _

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A104 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part104 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517BoundedPole F517Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {I : Ideal Integral} {n m k : ℕ} {H G : Integral} {g : Fiber}

theorem proportional (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : CLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ (c : B) (E : Integral), H=affine (C c)*G+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,H,by rw [map_zero,map_zero,zero_mul,pow_zero,one_mul,zero_add]⟩
  | succ k ih =>
    have choose : ∃ (A : Integral) (a : B), Near I (k+1) A ∧
        A.norm.natDegree ≤ g.norm.natDegree ∧ CLocalTwo.red H=CLocalTwo.red A ∧
        A=affine (C a)*G := by
      by_cases h0 : CLocalTwo.red H=0
      · exact ⟨0,0,Near.zero _ _,by simp,by rw [h0,map_zero],by rw [map_zero,map_zero,zero_mul]⟩
      · exact ⟨G,1,hG,hG',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hG.fixed (Nat.succ_pos _) he hgr hG').symm,by rw [map_one,map_one,one_mul]⟩
    obtain ⟨A,a,hA,hA',hra,ha⟩ := choose
    obtain ⟨R,hR⟩ := redZero.mp (show CLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub hA
    rw [hR] at hh
    obtain ⟨b,E,he'⟩ := ih (hG.weaken (Nat.le_succ _)) (hh.of_double hs) (halveBudget hH' hA' hR)
    refine ⟨a+2*b,E,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_ofNat,map_ofNat,pow_succ (2:Integral) k]
    rw [ha,he'] at hR
    linear_combination hR

theorem compare (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hG : Near I k G) (hG' : G.norm.natDegree ≤ g.norm.natDegree)
    (hgr : CLocalTwo.red G ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) (hk : 0<k) :
    let d := g.norm.natDegree
    TopAgree k d (C (G.norm.coeff d)*H.norm) (C (H.norm.coeff d)*G.norm) := by
  obtain ⟨c,E,hE⟩ := proportional he hs hG hG' hgr hH hH'
  let A := affine (C c)*G
  have hN : A.norm=C (c^2)*G.norm := by
    unfold A affine
    rw [map_mul,QuadraticAlgebra.norm_algebraMap,map_pow]
  have hA' : A.norm.natDegree ≤ g.norm.natDegree := by
    rw [hN]
    have ht := natDegree_mul_le (p:=C (c^2)) (q:=G.norm)
    rw [natDegree_C,zero_add] at ht
    exact ht.trans hG'
  have hx : TopAgree k g.norm.natDegree H.norm (C (c^2)*G.norm) := by
    rw [←hN]
    have ha := (integralBounds _ _).mp hA'
    have hh := (integralBounds _ _).mp hH'
    obtain ⟨h1,h2⟩ := decompose (show H=A+2^k*E from hE)
    have hev := bounded_diff ha hh h1 h2
    have hq (z : Integral) : z.norm=normPoly (X^17+5^16) 390625 z.re z.im := by
      rw [QuadraticAlgebra.norm_def,normPoly];ring
    rw [hq H,hq A,h1,h2]
    exact norm_linear_top A.re A.im E.re E.im _ ha hev hk
  intro d j hj
  have hj' := hx j hj
  have hd := hx d (by unfold d;omega)
  rw [coeff_C_mul] at hj' hd
  rw [coeff_C_mul,coeff_C_mul]
  have hv := dvd_sub (dvd_mul_of_dvd_left hj' (G.norm.coeff d))
    (dvd_mul_of_dvd_left hd (G.norm.coeff j))
  convert hv using 1
  ring

end
end F517Half.COverlap

end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A105 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part105 by bangbangcow. -/
namespace F517Half.Ideals
open Polynomial
noncomputable def sectionY (f r : ℚ[X]) : Curve f := ⟨-r,1⟩
noncomputable def pairIdeal (f u r : ℚ[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f r}
end F517Half.Ideals

noncomputable section
namespace F517Half.CPole
open Polynomial F517Profile Ideals
open LocalTwo (B up down upP)
open COverlap (Good affine z)
open CLocalTwo (Integral Rational inc)

abbrev model : ℚ[X] := X^17 - C (-(5^17/4))
def v (l : B) := upP (C l * X^9) + C (390625/2:ℚ)
def I (p : B[X]) (l : B) : Ideal Rational := pairIdeal model (upP p) (v l)
def H (l : B) : Integral := ⟨-(C l*X^9),1⟩

theorem model_identity (l : B) : model - (v l)^2 =
    X^17+5^16-390625*C (up l)*X^9-(C (up l))^2*X^18 := by
  let s := C (390625/2:ℚ)
  have h2 : s+s=390625 := by unfold s; rw [←map_add,show (390625/2:ℚ)+390625/2=390625 by norm_num,map_ofNat]
  have hq : -C (-(5^17/4:ℚ)) - s^2 = 5^16 := by
    unfold s
    rw [←map_neg,←map_pow,←map_sub,show - -(5^17/4:ℚ) - (390625/2)^2 = 5^16 by norm_num,
      map_pow,map_ofNat]
  unfold model v
  rw [map_mul,map_pow,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _]
  change X^17-C (-(5^17/4:ℚ)) - (C (up l)*X^9+s)^2 = _
  linear_combination hq-C (up l)*X^9*h2

theorem model_dvd {p : B[X]} {t l c : B} (hc : IsUnit c)
    (he : (1-C t*X)*p = C c * (X^17+5^16-390625*C l*X^9-(C l)^2*X^18)) :
    upP p ∣ model - (v l)^2 := by
  have h := congrArg upP he
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,show upP X=X from Polynomial.map_X _,
    show upP (C l)=C (up l) from Polynomial.map_C _] at h
  rw [model_identity]
  apply ((hc.map C).map upP).dvd_mul_left.mp
  rw [←h]
  exact dvd_mul_left _ _

theorem good {p : B[X]} (hp : p.Monic) (l : B) : Good (I p l) := by
  refine ⟨p,hp,?_⟩
  have he : inc (affine p) = embed model (upP p) := by
    apply QuadraticAlgebra.ext
    · change upP p-CLocalTwo.shift*upP 0=upP p
      rw [map_zero,mul_zero,sub_zero]
    · exact map_zero _
  rw [he]
  exact Ideal.subset_span (by simp)

theorem H_mem (p : B[X]) (l : B) : H l ∈ (I p l).comap inc := by
  have he : inc (H l) = sectionY model (v l) := by
    apply QuadraticAlgebra.ext
    · change upP (-(C l*X^9)) - CLocalTwo.shift * upP 1 = -(v l)
      rw [map_neg,map_one,mul_one,CLocalTwo.shift,v];ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (by simp)

theorem H_close {l e : B} {k : ℕ} (he : l = 2^k*e) :
    H l = z + 2^k * affine (-(C e*X^9)) := by
  rw [←map_ofNat affine 2,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change -(C l * X^9) = 0+2^k * -(C e * X^9)
    rw [he,map_mul,map_pow,map_ofNat];ring
  · change (1:B[X]) = 1+0
    rw [add_zero]

theorem base_full : Full down 17 base := by
  have h : base.map down = X^17+1 := by
    rw [base,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_ofNat,
      map_X,←map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,show (5:GoodTwo.K)=1 by decide,map_one,
      one_pow]
  unfold Full
  rw [h]
  exact ⟨fun he => by have hd := CLocalTwo.chartSeventeen;rw [he,natDegree_zero] at hd;omega,
    CLocalTwo.chartSeventeen⟩

theorem at_pole {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ k : ℕ, 0<k ∧ ∃ (p : B[X]) (l e : B), p.Monic ∧ p.natDegree=17 ∧ l=2^k*e ∧
      Perturb down k 17 8 p base ∧ Perturb down k (17*COverlap.exponent) 8 (p^COverlap.exponent) (base^COverlap.exponent) ∧
      Good (I p l) ∧ upP p ∣ model-(v l)^2 ∧
      z + 2^k * affine (-(C e*X^9)) ∈ (I p l).comap inc := by
  obtain ⟨t,l,w,ht,_,_,he,_,hw,htw,k,hk,e,he0,hl⟩ := pole_parameters h hy
  obtain ⟨c,hc,hm,hd,hg⟩ := normal ht hw he0 hl
  refine ⟨k,hk,C c*raw t l w,l,e,hm,hd,hl,hg,
    hg.odd_pow base_full hk (by decide) (r:=COverlap.exponent) COverlap.exponent_odd,good hm _,?_,?_⟩
  · apply model_dvd (t:=t) hc
    rw [mul_left_comm,cover htw he]
  · rw [← H_close hl]
    exact H_mem _ _

end F517Half.CPole

end
end

section

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A107 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part107 by bangbangcow. -/
section
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

abbrev c17f := CPole.model
def pointP := Ideals.pointIdeal c17f 5 (1953125/2)

theorem inc_affine (p : B[X]) : inc (affine p)=Ideals.embed c17f (upP p) := by
  apply QuadraticAlgebra.ext
  · change upP p-CLocalTwo.shift*upP 0=upP p
    rw [map_zero,mul_zero,sub_zero]
  · exact map_zero _

def finiteI (x z : B) : Ideal Rational :=
  Ideals.pairIdeal c17f (upP (X-C x)) (C (up z+390625/2))

theorem finiteDiv {x z : B} (he : z^2+390625*z=x^17+5^16) :
    upP (X-C x) ∣ c17f - C (up z+390625/2)^2 := by
  have hh := congrArg up he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  change (X-C x : B[X]).map up ∣ _
  rw [Polynomial.map_sub,map_X,map_C,dvd_iff_isRoot,IsRoot.def,
    c17f,CPole.model,eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
  linear_combination -hh

theorem finiteGood (x z : B) : Good (finiteI x z) := by
  refine ⟨X-C x,monic_X_sub_C _,?_⟩
  rw [inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteP : finiteI 5 781250 = pointP := by
  have hx : upP (X-C 5) = X-C 5 := by
    change (X-C 5 : B[X]).map up = _
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat]
  have hz : up 781250+390625/2 = 1953125/2 := by rw [map_ofNat];norm_num
  rw [finiteI,hx,hz]
  rfl

theorem finiteVertical {x z : B} (he : z^2+390625*z=x^17+5^16) (hz : down z = 0) :
    x-5 ∣ z-781250 := by
  have hunit : IsUnit (z+1171875) := by
    apply unitLC
    rw [map_add,hz,map_ofNat,zero_add]
    decide
  apply hunit.dvd_mul_right.mp
  rw [show (z-781250)*(z+1171875) = x^17-5^17 by linear_combination he]
  exact sub_dvd_pow_sub_pow _ _ _

theorem finiteX (x z : B) : affine (X-C x) ∈ (finiteI x z).comap inc := by
  rw [Ideal.mem_comap,inc_affine]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem finiteZ (x z : B) : (⟨-C z,1⟩ : Integral) ∈ (finiteI x z).comap inc := by
  have he : inc (⟨-C z,1⟩ : Integral) = Ideals.sectionY c17f (C (up z+390625/2)) := by
    apply QuadraticAlgebra.ext
    · change upP (-C z)-CLocalTwo.shift*upP 1= -C (up z+390625/2)
      rw [map_one,mul_one,map_neg,CLocalTwo.shift,map_add,show upP (C z) = C (up z) from map_C _]
      ring
    · exact map_one _
  rw [Ideal.mem_comap,he]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))


theorem dyadic_finite {x z : B} (he : z^2+390625*z=x^17+5^16) (hn : x ≠ 5) :
    ∃ (k : ℕ) (u : B), 0 < k ∧ x = 5 + 2^k*u ∧ down u ≠ 0 := by
  have hh := congrArg down he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  have hf : ∀ a b : ZMod 2, b^2+390625*b=a^17+5^16 → a-5=0 := by decide
  have hdiv : 2 ∣ x-5 := downKer.mp (by rw [map_sub,map_ofNat]; exact hf _ _ hh)
  have hd : FiniteMultiplicity 2 (x-5) := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have hm : x-5 ∈ ⨅ k : ℕ, Ideal.span {(2:B)}^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    have hne : Ideal.span {(2:B)} ≠ ⊤ := by
      have hker : Ideal.span {(2:B)} = RingHom.ker down := by
        ext v
        rw [Ideal.mem_span_singleton,RingHom.mem_ker,downKer]
      rw [hker]
      exact RingHom.ker_ne_top down
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hne,Submodule.mem_bot] at hm
    exact hn (sub_eq_zero.mp hm)
  obtain ⟨u,hu,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 (x-5),u,?_,by linear_combination hu,mt downKer.mp ho⟩
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,pow_zero,one_mul] at hu
  exact ho (hu ▸ hdiv)

private theorem evalUp (p : B[X]) : (upP p).eval 5 = up (p.eval 5) := by
  have hh := eval_map_apply (p:=p) up (5:B)
  rw [map_ofNat] at hh
  exact hh

private theorem vanishP {t : Integral} (ht : t ∈ pointP.comap inc) :
    X-C 5 ∣ t.re+C 781250*t.im := by
  change inc t ∈ Ideal.span { (⟨(X-C 5),0⟩ : Rational),
    (⟨-(C (1953125/2)),1⟩ : Rational)} at ht
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp ht
  have hp := congrArg (fun w : Rational => w.re.eval 5+(1953125/2)*w.im.eval 5) ha
  change (_:ℚ) = (upP t.re-CLocalTwo.shift*upP t.im).eval 5+(1953125/2)*(upP t.im).eval 5 at hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,CLocalTwo.shift,eval_add,eval_mul,eval_pow,eval_neg,
    eval_sub,eval_X,eval_zero,eval_one,eval_C,evalUp] at hp
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C]
  apply upInj
  rw [map_add,map_mul,map_ofNat,map_zero]
  linear_combination -hp

private theorem contractionP : pointP.comap inc ≤
    Ideal.span {affine (X-C 5), (⟨-C 781250,1⟩ : Integral)} := by
  intro t ht
  obtain ⟨q,hq⟩ := vanishP ht
  refine Ideal.mem_span_pair.mpr ⟨affine q,affine t.im,?_⟩
  rw [mul_comm (affine q),←map_mul,←hq]
  apply QuadraticAlgebra.ext <;> simp [affine]; ring


theorem finite_lift {x z u : B} {k : ℕ} (he : z^2+390625*z=x^17+5^16) (hz : down z=0)
    (hx : x = 5 + 2^k*u) :
    pointP.comap inc ≤ (finiteI x z).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
  have hu : x-5 = 2^k*u := by rw [hx,add_sub_cancel_left]
  obtain ⟨v,hv⟩ := finiteVertical he hz
  rw [hu,mul_assoc] at hv
  have hmem {a b c : B} (h : a-b = 2^k*c) :
      affine (C (a-b)) ∈ Ideal.span {(2:Integral)^k} := by
    rw [h,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine contractionP.trans (Ideal.span_le.mpr ?_)
  rintro t (rfl|ht)
  · refine Submodule.mem_sup.mpr ⟨_,finiteX x z,_,hmem hu,?_⟩
    rw [←map_add,map_sub]
    congr 1
    ring
  · rw [Set.mem_singleton_iff] at ht
    subst t
    refine Submodule.mem_sup.mpr ⟨_,finiteZ x z,_,hmem hv,?_⟩
    apply QuadraticAlgebra.ext <;> simp [affine]; ring

end
end F517Half.COverlap

end

section
namespace F517Half.Ideals
open Polynomial
noncomputable section

theorem pair_conj_le {f p v : ℚ[X]} (h : p ∣ f-v^2) :
    pairIdeal f p v * Ideal.map (conjugate f) (pairIdeal f p v) ≤ Ideal.span {embed f p} := by
  have h1 : conjugate f (embed f p) = embed f p := (conjugate f).commutes _
  have hn : QuadraticAlgebra.norm (sectionY f v) = v^2-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+0*(-v)*1-f*1*1=_
    ring
  unfold pairIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h1,Ideal.span_pair_mul_span_pair,
      Ideal.span_le]
  intro x hx
  rw [SetLike.mem_coe,Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · change embed f p ∣ sectionY f v * star (sectionY f v)
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp h)

theorem separableTriple {f u g v : ℚ[X]} (hsep : IsCoprime f (derivative f))
    (hf : f=v^2+u*g) : ∃ a b c : ℚ[X], a*u+b*g+c*v=1 := by
  obtain ⟨p,q,h⟩ := hsep
  rw [hf] at h
  simp only [map_add,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat] at h
  exact ⟨p*g+q*derivative g, q*derivative u,p*v+2*q*derivative v,by linear_combination h⟩

theorem pair_conj {f p v : ℚ[X]} (hs : IsCoprime f (derivative f)) (h : p ∣ f-v^2) :
    pairIdeal f p v * Ideal.map (conjugate f) (pairIdeal f p v) = Ideal.span {embed f p} := by
  refine le_antisymm (pair_conj_le h) ?_
  obtain ⟨g,hg⟩ := h
  obtain ⟨a,b,c,he⟩ := separableTriple hs (show f=v^2+p*g by linear_combination hg)
  let φ := embed f
  let r := sectionY f v
  let s := conjugate f r
  let J := pairIdeal f p v
  let K := J.map (conjugate f)
  let P := J*K
  have h1 : conjugate f (φ p) = φ p := (conjugate f).commutes _
  have h2 : r*s = φ (-(p*g)) := by
    change sectionY f v * star (sectionY f v) = _
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change φ (QuadraticAlgebra.norm (sectionY f v)) = _
    rw [QuadraticAlgebra.norm_def]
    congr 1
    change (-v)*(-v)+0*(-v)*1-f*1*1=_
    linear_combination -hg
  have h3 : r+s=φ (-(2*v)) := by
    change (⟨-v,1⟩ : Curve f)+star (⟨-v,1⟩ : Curve f) = (⟨-(2*v),0⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext <;> simp; ring
  have hp : φ p ∈ J := Ideal.subset_span (by simp [φ])
  have hr : r ∈ J := Ideal.subset_span (by simp [r])
  have hq : φ p ∈ K := h1 ▸ Ideal.mem_map_of_mem (conjugate f) hp
  have hs' : s ∈ K := Ideal.mem_map_of_mem (conjugate f) hr
  have hpp : φ p*φ p ∈ P := Ideal.mul_mem_mul hp hq
  have hpg : φ p*φ g ∈ P := by
    have h' : r*s ∈ P := Ideal.mul_mem_mul hr hs'
    rwa [h2,map_neg,map_mul,neg_mem_iff] at h'
  have hv : φ p*φ (2*v) ∈ P := by
    have h' : φ p*(r+s) ∈ P := by
      rw [mul_add,mul_comm (φ p) r]
      exact P.add_mem (Ideal.mul_mem_mul hr hq) (Ideal.mul_mem_mul hp hs')
    rwa [h3,map_neg,mul_neg,neg_mem_iff] at h'
  have h2u : IsUnit (2:ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_ofNat]
  obtain ⟨d,hd⟩ := (h2u.map φ).exists_left_inv
  have he' := congrArg φ he
  simp only [map_add,map_mul,map_one] at he'
  rw [Ideal.span_singleton_le_iff_mem]
  change φ p ∈ P
  rw [show φ p = φ a*(φ p*φ p)+φ b*(φ p*φ g)+(φ c*d)*(φ p*φ (2*v)) by
    rw [map_mul]
    linear_combination -φ p*he' - φ c*φ p*φ v*hd]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ hpp) (P.mul_mem_left _ hpg))
    (P.mul_mem_left _ hv)
end
end F517Half.Ideals

namespace F517Half.COverlap
open Polynomial Ideals CLocalTwo
open LocalTwo (B upP up down downKer upInj)
noncomputable section

theorem sep17 : IsCoprime c17f (derivative c17f) := by
  let a := C (4/5^17:ℚ)
  have ha : a * C (-(5^17/4:ℚ)) = -1 := by
    unfold a
    rw [←map_mul,show (4/5^17:ℚ)* -(5^17/4)= -1 by norm_num,map_neg,map_one]
  have hb : C (1/17:ℚ)*17=1 := by
    rw [←map_ofNat (C : ℚ →+* ℚ[X]) 17,←map_mul,show (1/17:ℚ)*17=1 by norm_num,map_one]
  refine ⟨a,-a*X*C (1/17:ℚ),?_⟩
  simp only [c17f,CPole.model,map_sub,derivative_C,sub_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat]
  linear_combination -ha - a*X^17*hb

def Pinned (I : Ideal Rational) (p : B[X]) :=
  I * I.map (conjugate c17f) = Ideal.span {inc (affine p)}

theorem pin_pair {p : B[X]} {v : ℚ[X]} (h : upP p ∣ c17f-v^2) :
    Pinned (pairIdeal c17f (upP p) v) p := by
  rw [Pinned,inc_affine]; exact pair_conj sep17 h

theorem Pinned.mul {I J : Ideal Rational} {p q : B[X]} (hi : Pinned I p) (hj : Pinned J q) :
    Pinned (I*J) (p*q) := by
  rw [Pinned,Ideal.map_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_mul]

theorem doubleBar (I : Ideal Rational) : (I.map (conjugate c17f)).map (conjugate c17f)=I := by
  let c := (conjugate c17f).toRingEquiv.toRingHom
  change (I.map c).map c = I
  rw [Ideal.map_map]
  have he : (conjugate c17f).toRingEquiv.toRingHom.comp
      (conjugate c17f).toRingEquiv.toRingHom = RingHom.id Rational := by
    apply RingHom.ext; intro t
    exact star_star t
  change c.comp c = RingHom.id Rational at he
  rw [he,Ideal.map_id]

theorem Pinned.conj {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) :
    Pinned (I.map (conjugate c17f)) p := by
  rw [Pinned,doubleBar,mul_comm];exact hi

theorem Pinned.good {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic) :
    Good I := by
  refine ⟨p,hp,?_⟩
  have h : inc (affine p) ∈ I*I.map (conjugate c17f) := by
    rw [hi];exact Ideal.subset_span (by simp)
  exact Ideal.mul_le_left h

end
end F517Half.COverlap

end

end
