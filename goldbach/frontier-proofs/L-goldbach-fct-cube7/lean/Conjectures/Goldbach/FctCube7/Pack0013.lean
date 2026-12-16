import Conjectures.Goldbach.FctCube7.Pack0012
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

section

/-!
Affine coordinate ring of the elliptic quotient of the Klein quartic.
We use the point ideals and their explicit inverses of the affine
elliptic curve library to prove normality, then the valuation criterion.
This is for the degree three norm in the descent of Poonen et al.
-/

namespace FctCubeSeven.Cyclic.AffineRing

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

private theorem principal_factor {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    {I J : Ideal A} {a : A} (ha : a ≠ 0)
    (h : I * J = Ideal.span {a}) : I.IsPrincipal := by
  let M := IsLocalRing.maximalIdeal A
  have ht : ¬ I * J ≤ M * Ideal.span {a} := by
    intro hh
    rw [h] at hh
    obtain ⟨b,hb,he⟩ := Ideal.mem_mul_span_singleton.mp
      (hh (Ideal.subset_span (Set.mem_singleton a)))
    have hb1 : b = 1 := by apply mul_right_cancel₀ ha; rw [he,one_mul]
    exact (show ¬ IsUnit b from hb) (by rw [hb1]; exact isUnit_one)
  rw [Ideal.mul_le] at ht
  push Not at ht
  obtain ⟨b,hb,c,hc,ht⟩ := ht
  have hd : ∀ t ∈ I, a ∣ t*c := fun t ht' =>
    Ideal.mem_span_singleton.mp (h ▸ Ideal.mul_mem_mul ht' hc)
  obtain ⟨d,hd'⟩ := hd b hb
  have hu : IsUnit d := by
    by_contra hn
    exact ht (Ideal.mem_mul_span_singleton.mpr ⟨d,hn,(mul_comm _ _).trans hd'.symm⟩)
  have hc0 : c ≠ 0 := fun h0 => ht (by rw [h0,mul_zero]; exact Ideal.zero_mem _)
  refine ⟨b,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hb)⟩
  intro t ht'
  have hdiv : b*c ∣ t*c := by rw [hd',hu.mul_right_dvd]; exact hd t ht'
  exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_right hc0).mp hdiv)

theorem from_bounds {A F L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field L] [Algebra F L]
    (z : F) (h : ∀ V : ValuationSubring L, (∀ a : A,
      V.valuation (algebraMap F L (algebraMap A F a)) ≤ 1) →
      V.valuation (algebraMap F L z) ≤ 1) :
    ∃ a : A, algebraMap A F a = z := by
  let i := (algebraMap F L).comp (algebraMap A F)
  let : Algebra A L := i.toAlgebra
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective i :=
    (algebraMap F L).injective.comp (IsFractionRing.injective A F)
  let e : A ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he),i.rangeRestrict_surjective⟩
  apply (isIntegrallyClosed_iff F).mp inferInstance
  apply (isIntegral_algebraMap_iff (B := L)).mp
  apply (RingEquiv.isIntegral_iff e rfl _).mpr
  change algebraMap F L z ∈ (integralClosure i.range L).toSubring
  have hcl := iInf_valuationSubring_superset (s := (i.range : Set L))
  rw [Subring.closure_eq] at hcl
  rw [← hcl,Subring.mem_iInf]
  intro V
  apply (V.1.valuation_le_one_iff _).mp
  apply h V.1
  intro a
  exact (V.1.valuation_le_one_iff _).mpr (V.2 ⟨a,rfl⟩)

abbrev R (k : Type) [Field k] := (E k).CoordinateRing
abbrev Fr (k : Type) [Field k] := (E k).FunctionField

variable {k : Type} [Field k]

def xx (k : Type) [Field k] : R k := CoordinateRing.mk (E k) (Polynomial.C Polynomial.X)
def yy (k : Type) [Field k] : R k := CoordinateRing.mk (E k) Polynomial.X

theorem x_sub (a : k) : xx k - algebraMap k (R k) a = CoordinateRing.XClass (E k) a := by
  rw [CoordinateRing.XClass, map_sub, map_sub]
  rfl

theorem y_sub (a : k) :
    yy k - algebraMap k (R k) a = CoordinateRing.YClass (E k) (Polynomial.C a) := by
  rw [CoordinateRing.YClass, map_sub]
  rfl

theorem coordinates : yy k ^ 2 = xx k ^ 3 - 35 * xx k - 98 := by
  have he : CoordinateRing.mk (E k) Polynomial.X ^ 2 = CoordinateRing.mk (E k)
      (Polynomial.C (Polynomial.X ^ 3 - 35 * Polynomial.X - 98)) := by
    apply AdjoinRoot.mk_eq_mk.mpr
    refine ⟨1,?_⟩
    rw [polynomial]
    dsimp only [E]
    simp only [map_zero,map_neg,map_ofNat,zero_mul,add_zero,mul_one,sub_eq_add_neg,neg_mul]
  simpa only [xx,yy,map_pow,map_sub,map_mul,map_ofNat] using he

variable [CharZero k] [IsAlgClosed k]

private theorem closed_point (P : Ideal (R k)) [hp : P.IsMaximal] :
    ∃ a b : k, (E k).Nonsingular a b ∧ P = CoordinateRing.XYIdeal (E k) a (Polynomial.C b) := by
  let : Module.Finite (Polynomial k) (R k) := Module.Finite.of_basis
    (CoordinateRing.basis (E k))
  let : Algebra.FiniteType k (R k) :=
    Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  let : Field (R k ⧸ P) := Ideal.Quotient.field P
  let : Module.Finite k (R k ⧸ P) := finite_of_finite_type_of_isJacobsonRing k (R k ⧸ P)
  have hi : Function.Bijective (algebraMap k (R k ⧸ P)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := hi.2 (Ideal.Quotient.mk P (xx k))
  obtain ⟨b,hb⟩ := hi.2 (Ideal.Quotient.mk P (yy k))
  have hab : b ^ 2 = a ^ 3 - 35 * a - 98 := by
    apply hi.1
    simp only [map_pow,map_sub,map_mul,map_ofNat,ha,hb]
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using
      congrArg (Ideal.Quotient.mk P) (coordinates (k := k))
  have ns : (E k).Nonsingular a b := by
    have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination hab
  refine ⟨a,b,ns,?_⟩
  have hm : (CoordinateRing.XYIdeal (E k) a (Polynomial.C b)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ ((CoordinateRing.quotientXYIdealEquiv
      (W' := E k) (x := a) (y := Polynomial.C b) ns.1).toRingEquiv.toMulEquiv.isField
        (Field.toIsField k))
  apply (hm.eq_of_le hp.ne_top ?_).symm
  rw [CoordinateRing.XYIdeal,← x_sub,← y_sub]
  apply Ideal.span_le.mpr
  rintro _ (rfl | h)
  · rw [SetLike.mem_coe,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha.symm
  · rw [Set.mem_singleton_iff] at h
    subst h
    rw [SetLike.mem_coe,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact hb.symm

theorem normal (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : IsIntegrallyClosed (R k) := by
  let : Module.Finite (Polynomial k) (R k) := Module.Finite.of_basis
    (CoordinateRing.basis (E k))
  let : IsNoetherianRing (R k) := IsNoetherianRing.of_finite (Polynomial k) (R k)
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  obtain ⟨a,b,ns,he⟩ := closed_point P
  let f := algebraMap (R k) (Localization.AtPrime P)
  have hfi : Function.Injective f :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have hh := congrArg (Ideal.map f) (CoordinateRing.XYIdeal_neg_mul ns)
  rw [← he,Ideal.map_mul,mul_comm,CoordinateRing.XIdeal,Ideal.map_span,
    Set.image_singleton] at hh
  have hn := (map_ne_zero_iff f hfi).mpr (CoordinateRing.XClass_ne_zero (W' := E k) a)
  have hs : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact principal_factor hn hh
  have he' : IsIntegrallyClosed (Localization.AtPrime P) ∧
      ∀ J : Ideal (Localization.AtPrime P), J ≠ ⊥ → J.IsPrime →
        J = IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (Localization.AtPrime P)).out 5 4).mp hs
  exact he'.1

end
end FctCubeSeven.Cyclic.AffineRing

/-!
Generic fibres of the cyclic quotient. Over an algebraically closed
constant field, a nonconstant projective point stays nonconstant
through any invertible constant matrix and the cubic quotient.
-/

namespace FctCubeSeven.Cyclic.Norm
open Matrix WeierstrassCurve WeierstrassCurve.Affine Family Octic
open scoped Classical
noncomputable section

abbrev Vec (k : Type) := Fin 3 → k
abbrev Mat (k : Type) := Matrix (Fin 3) (Fin 3) k

variable {k L : Type} [Field k] [Field L]

def rot (u : Vec L) : Vec L := ![u 1,u 2,u 0]
def xc (u : Vec L) := X (u 0) (u 1) (u 2)
def yc (u : Vec L) := Y (u 0) (u 1) (u 2)
def FiniteAt (u : Vec L) : Prop := u 0*u 1*u 2≠0
def Moves (ι : k →+* L) (u : Vec L) : Prop :=
  ∀ (P : Vec k) (d : L), u ≠ d • (ι ∘ P)

omit [Field L] in
theorem rot3 (u : Vec L) : rot (rot (rot u))=u := by
  funext j
  fin_cases j <;> rfl

theorem rot_smul (u : Vec L) (d : L) : rot (d • u)=d • rot u := by
  funext j
  fin_cases j <;> rfl

theorem rot_map (ι : k →+* L) (P : Vec k) : rot (ι ∘ P)=ι ∘ rot P := by
  funext j
  fin_cases j <;> rfl

theorem clean_rot {u : Vec L} (h : Clean u) : Clean (rot u) := by
  change klein (u 1) (u 2) (u 0)=0
  unfold Clean klein at h
  unfold klein
  linear_combination h

theorem clean_map (ι : k →+* L) {P : Vec k} (h : Clean P) : Clean (ι ∘ P) := by
  simpa only [Clean,klein,Function.comp_apply,map_add,map_mul,map_pow,map_zero]
    using congrArg ι h

theorem xc_map (ι : k →+* L) (P : Vec k) : xc (ι ∘ P)=ι (xc P) := by
  simp only [xc,X,U,Function.comp_apply,map_add,map_mul,map_pow,map_sub,map_div₀,map_ofNat]

theorem yc_map (ι : k →+* L) (P : Vec k) : yc (ι ∘ P)=ι (yc P) := by
  simp only [yc,Y,W,U,V,Function.comp_apply,map_add,map_mul,map_pow,map_neg,map_div₀,map_ofNat]

theorem xc_smul (u : Vec L) (d : L) (hd : d≠0) : xc (d • u)=xc u := by
  have hu : U (d*u 0) (d*u 1) (d*u 2)=d^3*U (u 0) (u 1) (u 2) := by unfold U; ring
  simp only [xc,X,Pi.smul_apply,smul_eq_mul,hu]
  rw [show d*u 0*(d*u 1)*(d*u 2)=d^3*(u 0*u 1*u 2) by ring,
    ← mul_assoc,mul_comm 4 (d^3),mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem yc_smul (u : Vec L) (d : L) (hd : d≠0) : yc (d • u)=yc u := by
  have hw : W (d*u 0) (d*u 1) (d*u 2)=d^3*W (u 0) (u 1) (u 2) := by unfold W U V; ring
  simp only [yc,Y,Pi.smul_apply,smul_eq_mul,hw]
  rw [show d*u 0*(d*u 1)*(d*u 2)=d^3*(u 0*u 1*u 2) by ring,
    ← mul_assoc,mul_comm 4 (d^3),mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem components {u : Vec L} : u ≠ 0 ↔ u 0≠0 ∨ u 1≠0 ∨ u 2≠0 := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rintro h rfl
    simp at h

theorem orbit_cases {u w : Vec L} (h : Orbit (u 0) (u 1) (u 2) (w 0) (w 1) (w 2)) :
    ∃ d : L, d≠0 ∧ (w=d • u ∨ w=d • rot u ∨ w=d • rot (rot u)) := by
  have lift {v : Vec L} {d : L} (ha : w 0=d*v 0) (hb : w 1=d*v 1) (hc : w 2=d*v 2) :
      w=d • v := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rcases h with ⟨d,hd,p,q,r⟩ | ⟨d,hd,p,q,r⟩ | ⟨d,hd,p,q,r⟩
  · exact ⟨d,hd,.inl (lift p q r)⟩
  · exact ⟨d,hd,.inr (.inl (lift p q r))⟩
  · exact ⟨d,hd,.inr (.inr (lift p q r))⟩

variable {ι : k →+* L} {u : Vec L}

theorem Moves.ne (h : Moves ι u) : u≠0 := by simpa using h 0 0

theorem Moves.rotate (h : Moves ι u) : Moves ι (rot u) := by
  intro P d he
  have hj := congrArg (fun v => rot (rot v)) he
  simp only [rot3,rot_smul,rot_map] at hj
  exact h _ _ hj

theorem Moves.act (h : Moves ι u) {A B : Mat k} (hab : B*A=1) :
    Moves ι (A.map ι *ᵥ u) := by
  intro P d he
  have hj := congrArg (fun v => B.map ι *ᵥ v) he
  change B.map ι *ᵥ (A.map ι *ᵥ u) = B.map ι *ᵥ (d • (ι ∘ P)) at hj
  rw [mulVec_mulVec,← Matrix.map_mul,hab,Matrix.map_one _ (map_zero ι) (map_one ι),
    one_mulVec,mulVec_smul] at hj
  apply h (B *ᵥ P) d
  rw [hj]
  exact congrArg (d • ·) (funext (ι.map_mulVec B P)).symm

theorem Moves.of_x (hn : u≠0) (he : ∀ a, xc u ≠ ι a) : Moves ι u := by
  intro P d hd
  have h : d≠0 := by rintro rfl; exact hn (by rw [hd,zero_smul])
  exact he (xc P) (by rw [hd,xc_smul _ _ h,xc_map])

variable [CharZero L]

theorem Moves.omit_orbit (h : Moves ι u) {P : Vec k}
    (hP : P≠0) (hp : Clean P) (hu : Clean u)
    (he : image _ _ _ (clean_map ι hp) = image _ _ _ hu) : False := by
  have hm : (ι ∘ P) ≠ 0 := by
    intro hh
    apply hP
    funext i
    apply ι.injective
    simpa only [Function.comp_apply,Pi.zero_apply,map_zero] using congrFun hh i
  obtain ⟨d,_,hd⟩ := orbit_cases (u := ι ∘ P) (w := u)
    (fiber (clean_map ι hp) hu (components.mp hm) (components.mp h.ne) he)
  simp only [rot_map] at hd
  rcases hd with h'|h'|h' <;> exact h _ _ h'

theorem Moves.finite (h : Moves ι u) (hu : Clean u) : FiniteAt u := by
  intro hn
  let P : Vec k := ![1,0,0]
  have hp : Clean P := by simp [Clean,P,klein]
  have hP : P≠0 := components.mpr (Or.inl one_ne_zero)
  apply h.omit_orbit hP hp hu
  rw [image_infty hu hn,image_infty (clean_map ι hp) (by simp [P])]

variable [CharZero k] [IsAlgClosed k]

theorem affine_lift {a b : k} (he : b^2=a^3-35*a-98) :
    ∃ P : Vec k, Clean P ∧ P≠0 ∧ FiniteAt P ∧ xc P=a ∧ yc P=b := by
  have hd : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
  have hp : (E k).Nonsingular a b := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination he
  obtain ⟨x,y,z,hf,hn,hi⟩ := surjective (Point.some a b hp)
  by_cases ho : x*y*z=0
  · rw [image_infty hf ho,Point.zero_def] at hi
    contradiction
  rw [image_finite hf ho,Point.some.injEq] at hi
  exact ⟨![x,y,z],hf,components.mpr hn,ho,hi⟩

theorem Moves.outside (h : Moves ι u) (hu : Clean u) (a : k) : xc u≠ι a := by
  intro ha
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a^3-35*a-98) (by decide : 0< (2:ℕ))
  have hf := h.finite hu
  have hs : yc u^2=(ι t)^2 := by
    have he : yc u^2=xc u^3-35*xc u-98 := equation hu hf
    rw [he,ha,← map_pow ι t,ht,map_sub,map_sub,map_pow,map_mul,map_ofNat,map_ofNat]
  have hb : ∃ b : k, b^2=a^3-35*a-98 ∧ yc u=ι b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h'|h'
    · exact ⟨t,ht,h'⟩
    · exact ⟨-t,by rw [neg_sq,ht],by rw [map_neg,h']⟩
  obtain ⟨b,hb,hy⟩ := hb
  obtain ⟨P,hp,hn,hfP,hx,hr⟩ := affine_lift hb
  have hfin : FiniteAt (ι ∘ P) := by
    unfold FiniteAt
    simp only [Function.comp_apply,← map_mul]
    exact (map_ne_zero ι).mpr hfP
  apply h.omit_orbit hn hp hu
  rw [image_finite (clean_map ι hp) hfin,image_finite hu hf,Point.some.injEq]
  change xc (ι ∘ P)=xc u ∧ yc (ι ∘ P)=yc u
  simp only [xc_map,yc_map,hx,hr,ha,hy,and_self]

theorem lift (Q : (E k).Point) :
    ∃ P : Vec k, Clean P ∧ P≠0 ∧ value P=Q := by
  obtain ⟨x,y,z,hf,hn,he⟩ := surjective Q
  let P : Vec k := ![x,y,z]
  have hp : Clean P := hf
  exact ⟨P,hp,components.mpr hn,(value_eq hp).trans he⟩

end
end FctCubeSeven.Cyclic.Norm

/-!
Valuative detection of a principal point divisor on the elliptic
quotient. The minus point ideal supplies the inverse and avoids any
choice of a discrete uniformizer in an algebraic closure.
-/
namespace FctCubeSeven.Cyclic.AffineRing

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

section
variable {A F L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field L] [Algebra F L]

def toL (F L : Type) [Field F] [Algebra A F] [Field L] [Algebra F L] : A →+* L :=
  (algebraMap F L).comp (algebraMap A F)

private theorem divides (F L : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra F L] {x y : A} (hx : x ≠ 0)
    (h : ∀ V : ValuationSubring L, (∀ a : A, V.valuation (toL F L a) ≤ 1) →
      V.valuation (toL F L y) ≤ V.valuation (toL F L x)) : x ∣ y := by
  let i := algebraMap A F
  have hi : i x ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A F)).mpr hx
  have ht : ∀ V : ValuationSubring L, (∀ a : A, V.valuation (toL F L a) ≤ 1) →
      V.valuation (algebraMap F L (i y / i x)) ≤ 1 := by
    intro V hV
    have hn : 0 < V.valuation (algebraMap F L (i x)) :=
      zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr hi))
    rw [map_div₀,map_div₀,div_le_one₀ hn]
    exact h V hV
  obtain ⟨b,hb⟩ := from_bounds (i y / i x) ht
  refine ⟨b,IsFractionRing.injective A F ?_⟩
  rw [map_mul,hb,mul_comm]
  exact (div_mul_cancel₀ (i y) hi).symm

private theorem principal_pair (a b : A) (ha : a ≠ 0)
    (J : Ideal A) (hJ : J * Ideal.span {a,b} = Ideal.span {a})
    {z : F} (hz : z ≠ 0)
    (h : ∀ V : ValuationSubring L, (∀ r : A, V.valuation (toL F L r) ≤ 1) →
      V.valuation (algebraMap F L z) =
        max (V.valuation (toL F L a)) (V.valuation (toL F L b))) :
    ∃ x : A, x ≠ 0 ∧ Ideal.span {a,b} = Ideal.span {x} := by
  obtain ⟨x,hx⟩ := from_bounds (A := A) (L := L) z (fun V hV => by
    rw [h V hV]
    exact max_le (hV a) (hV b))
  have hx' : x ≠ 0 := by rintro rfl; exact hz (hx.symm.trans (map_zero _))
  refine ⟨x,hx',le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro t ht
    apply Ideal.mem_span_singleton.mpr
    apply divides F L hx'
    intro V hV
    change V.valuation (toL F L t) ≤ V.valuation (algebraMap F L (algebraMap A F x))
    rw [hx,h V hV]
    rcases ht with h1 | h1
    · exact h1.symm ▸ le_max_left _ _
    · rw [Set.mem_singleton_iff] at h1
      exact h1.symm ▸ le_max_right _ _
  · apply (Ideal.span_singleton_mul_left_mono ha).mp
    have hsmall : Ideal.span {x} * J ≤ Ideal.span {a} := by
      apply Ideal.span_singleton_mul_le_iff.mpr
      intro t ht
      apply Ideal.mem_span_singleton.mpr
      apply divides F L ha
      intro V hV
      have hd : ∀ u ∈ Ideal.span ({a,b} : Set A),
          V.valuation (toL F L u) * V.valuation (toL F L t) ≤ V.valuation (toL F L a) := by
        intro u hu
        have ht' : u*t ∈ Ideal.span ({a} : Set A) := by
          rw [← hJ,mul_comm]
          exact Ideal.mul_mem_mul hu ht
        obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp ht'
        rw [← map_mul,← map_mul,hd,map_mul,map_mul]
        exact mul_le_of_le_one_right zero_le (hV d)
      rw [map_mul,map_mul]
      have hxv : V.valuation (toL F L x) =
          max (V.valuation (toL F L a)) (V.valuation (toL F L b)) := by
        change V.valuation (algebraMap F L (algebraMap A F x)) = _
        rw [hx,h V hV]
      rw [hxv,max_mul]
      exact max_le (hd a (Ideal.subset_span (by simp))) (hd b (Ideal.subset_span (by simp)))
    calc
      Ideal.span {x} * Ideal.span {a} = Ideal.span {x} * J * Ideal.span {a,b} := by
        rw [mul_assoc,hJ]
      _ ≤ Ideal.span {a} * Ideal.span {a,b} := Ideal.mul_mono hsmall le_rfl
      _ = _ := mul_comm _ _
end

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {L : Type} [Field L]
  [Algebra (Fr k) L]

theorem exclude_one {a b : k} (hn : (E k).Nonsingular a b) {z : Fr k} (hz : z ≠ 0)
    (h : ∀ V : ValuationSubring L, (∀ r : R k, V.valuation (toL (Fr k) L r) ≤ 1) →
      V.valuation (algebraMap (Fr k) L z) =
        max (V.valuation (toL (Fr k) L (CoordinateRing.XClass (E k) a)))
          (V.valuation (toL (Fr k) L (CoordinateRing.YClass (E k) (Polynomial.C b))))) : False := by
  let : IsIntegrallyClosed (R k) := normal k
  have hpr := principal_pair _ _ (CoordinateRing.XClass_ne_zero (W' := E k) a) _
    (CoordinateRing.XYIdeal_neg_mul hn) hz h
  have he : Point.toClass (Point.some _ _ hn) = 0 :=
    (ClassGroup.mk_eq_one_of_coe_ideal (CoordinateRing.XYIdeal'_eq hn)).mpr hpr
  exact Point.some_ne_zero hn ((Point.toClass_eq_zero _).mp he)

end
end FctCubeSeven.Cyclic.AffineRing

/-!
The product over an oriented cyclic fibre descends to the elliptic
function field. The orbit retains all three factors even on a
ramified fibre. This argument works for arbitrary invariant tests
and in particular for every quotient of lines in the descent.
-/
namespace FctCubeSeven.Cyclic.Norm

open Matrix Family WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {F L : Type} [Field F] [Field L] [CharZero L]

def orbitProd {T : Type} [Mul T] (q : Vec L → T) (u : Vec L) :=
  q u * q (rot u) * q (rot (rot u))

theorem orbit_eq {T : Type} [CommMonoid T] (q : Vec L → T)
    (hs : ∀ (v : Vec L) (d : L), d≠0 → q (d • v)=q v)
    {u w : Vec L} (hu : Clean u) (hw : Clean w)
    (hnu : u≠0) (hnw : w≠0) (he : value u=value w) :
    orbitProd q u=orbitProd q w := by
  rw [value_eq hu,value_eq hw] at he
  obtain ⟨d,hd,h⟩ := orbit_cases (u := u) (w := w)
    (fiber hu hw (components.mp hnu) (components.mp hnw) he)
  rcases h with rfl|rfl|rfl <;>
    simp only [orbitProd,rot_smul,rot3,hs _ _ hd] <;> ac_rfl

omit [CharZero L] in
theorem finite_map (σ : L →+* L) {u : Vec L} (hu : FiniteAt u) :
    FiniteAt (σ ∘ u) := by
  unfold FiniteAt
  simp only [Function.comp_apply,← map_mul]
  exact (map_ne_zero σ).mpr hu

theorem orbit_fix {u : Vec L} (hu : Clean u) (hn : FiniteAt u)
    (σ : L →+* L) (hx : σ (xc u) = xc u) (hy : σ (yc u) = yc u)
    (q : Vec L → L) (hs : ∀ (v : Vec L) (d : L), d≠0 → q (d • v)=q v)
    (hc : ∀ v : Vec L, σ (q v)=q (σ ∘ v)) :
    σ (orbitProd q u)=orbitProd q u := by
  have hz {v : Vec L} (h : FiniteAt v) : v≠0 := by rintro rfl; simp [FiniteAt] at h
  have ht : value (σ ∘ u)=value u := by
    rw [value_eq (clean_map σ hu),value_eq hu,image_finite (clean_map σ hu) (finite_map σ hn),
      image_finite hu hn, Point.some.injEq]
    exact ⟨(xc_map _ _).trans hx,(yc_map _ _).trans hy⟩
  rw [show σ (orbitProd q u)=orbitProd q (σ ∘ u) by
    simp only [orbitProd,map_mul,hc,rot_map]]
  exact orbit_eq q hs (clean_map σ hu) hu (hz (finite_map σ hn)) (hz hn) ht

variable [Algebra F L]

theorem orbit_invariant [IsGalois F L] {u : Vec L} (hu : Clean u) (hn : FiniteAt u)
    {x y : F} (hx : xc u=algebraMap F L x) (hy : yc u=algebraMap F L y)
    (q : Vec L → L) (hs : ∀ (v : Vec L) (d : L), d≠0 → q (d • v)=q v)
    (hc : ∀ σ : L ≃ₐ[F] L, ∀ v : Vec L, σ (q v)=q (σ ∘ v)) :
    ∃ z : F, algebraMap F L z=orbitProd q u := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  exact orbit_fix hu hn σ.toRingEquiv.toRingHom
    (by rw [hx]; exact σ.commutes _) (by rw [hy]; exact σ.commutes _) q hs (hc σ)

omit [CharZero L] in
theorem matrix_map {k : Type} [Field k] (ι : k →+* L)
    (A : Mat k) (u : Vec L) (σ : L →+* L) (hσ : ∀ a, σ (ι a)=ι a) :
    σ ∘ (A.map ι *ᵥ u) = A.map ι *ᵥ (σ ∘ u) := by
  have ha : (A.map ι).map σ = A.map ι := by
    ext i j
    exact hσ (A i j)
  funext i
  rw [Function.comp_apply,RingHom.map_mulVec,ha]

end
end FctCubeSeven.Cyclic.Norm

/-!
Divisors of the seven tangent functions on the standard Klein
quartic, for the eight triangle descent in section eleven of
Poonen, Schaefer and Stoll. We use multiplicative valuations.
The median of the coordinate values is the distance to the
coordinate triangle on a primitive tuple. This records ramified
pullbacks as well as smooth local parameters.
-/

namespace FctCubeSeven.KleinDiv

open Octic Octic.Flex Cyclic

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ)

def width (x y z : F) := max (v x) (max (v y) (v z))
def dist (x y z : F) := max (v x*v y) (max (v y*v z) (v z*v x))

private theorem dist_rotate (x y z : F) :
    dist v y z x = dist v x y z := by
  unfold dist
  rw [←max_assoc,max_comm (max _ _)]

theorem axis (x y z : F) (hf : klein x y z=0) (hx : v x=1)
    (hy : v y≤1) (hz : v z≤1) : v y=v z^3 := by
  by_cases h : v y=1 ∧ v z=1
  · rw [h.1,h.2,one_pow]
  have hlt : v (y^2*z)<1 := by
    rw [v.map_mul,v.map_pow]
    by_cases h' : v y=1
    · rw [h',one_pow,one_mul]
      exact hz.lt_of_ne (fun h'' => h ⟨h',h''⟩)
    · exact (mul_le_of_le_one_right zero_le hz).trans_lt
        ((pow_le_of_le_one zero_le hy two_ne_zero).trans_lt (hy.lt_of_ne h'))
  have he : (x^3+y^2*z)*y= -(z^3*x) := by
    unfold klein at hf
    linear_combination hf
  have hv := congrArg v he
  have hx' : v (x^3)=1 := by rw [v.map_pow,hx,one_pow]
  rw [v.map_mul,v.map_add_eq_of_lt_left (show v (y^2*z)<v (x^3) by rw [hx'];exact hlt),hx',
    v.map_neg,v.map_mul,v.map_pow,hx,one_mul,mul_one] at hv
  exact hv

theorem axis_order (x y z : F) (hf : klein x y z=0) (hx : v x=1)
    (hy : v y≤1) (hz : v z≤1) : v (x*y*z)=(dist v x y z)^4 := by
  have he := axis v x y z hf hx hy hz
  have ha : v y≤v z := he.le.trans (pow_le_of_le_one zero_le hz (by decide))
  have hb : v y*v z≤v z := mul_le_of_le_one_left zero_le hy
  unfold dist
  rw [v.map_mul,v.map_mul,hx,one_mul,mul_one,max_eq_right hb,max_eq_right ha,he,pow_succ _ 3]

theorem axes (x y z : F) (hf : klein x y z=0) (hw : width v x y z=1) :
    v (x*y*z)=(dist v x y z)^4 := by
  obtain ⟨hx,hy,hz⟩ : v x≤1 ∧ v y≤1 ∧ v z≤1 := by
    simpa only [width,max_le_iff] using hw.le
  rcases (le_max_iff.mp (show 1≤max (v x) (max (v y) (v z)) from hw.ge)) with h|h
  · exact axis_order v x y z hf (le_antisymm hx h) hy hz
  rcases le_max_iff.mp h with h|h
  · rw [show x*y*z=y*z*x by ring,← dist_rotate v x y z]
    exact axis_order v y z x (by unfold klein at hf ⊢;linear_combination hf)
      (le_antisymm hy h) hz hx
  · rw [show x*y*z=z*x*y by ring,dist_rotate v z x y]
    exact axis_order v z x y (by unfold klein at hf ⊢;linear_combination hf)
      (le_antisymm hz h) hx hy

private theorem row_le {r x y z : F} {a : Γ} (hr : v r≤1)
    (hx : v x≤a) (hy : v y≤a) (hz : v z≤a) : v (row r x y z)≤a := by
  have hb : v (1-r^2)≤1 := v.map_sub_le (v.map_one.le)
    (by rw [v.map_pow]; exact pow_le_one₀ zero_le hr)
  unfold row
  apply v.map_add_le
  · apply v.map_add_le hx
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hr).trans hy
  · rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hb).trans hz

private theorem width_le (x y z r : F) (hr : v r≤1) :
    width v (row r x y z) (row r z x y) (row r y z x) ≤ width v x y z := by
  obtain ⟨ha,hb,hc⟩ : v x≤width v x y z ∧ v y≤width v x y z ∧ v z≤width v x y z :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  exact max_le (row_le v hr ha hb hc) (max_le (row_le v hr hc ha hb) (row_le v hr hb hc ha))

private theorem width_row (x y z r : F) (hr : v r≤1) (hd : v (d r)=1)
    (he : r^3+r^2-2*r-1=0) :
    width v (row r x y z) (row r z x y) (row r y z x)=width v x y z := by
  have h : ∀ x y z : F, row r (row r x y z) (row r z x y) (row r y z x)=d r ^ 2*x := by
    intro x y z
    unfold row d
    linear_combination (2*x-y-z)*he
  apply le_antisymm (width_le v x y z r hr)
  have hh := width_le v (row r x y z) (row r z x y) (row r y z x) r hr
  have h' : ∀ x y z : F, row r (row r y z x) (row r x y z) (row r z x y)=d r ^ 2*y :=
    fun x y z => h y z x
  rw [h,h',h z x y] at hh
  simpa only [width,v.map_mul,v.map_pow,hd,one_pow,one_mul] using hh

def reach (r t x y z : F) :=
  dist v (row r (t*x) (t^4*y) (t^2*z)) (row r (t^2*z) (t*x) (t^4*y))
    (row r (t^4*y) (t^2*z) (t*x))

private theorem label_order (x y z r t : F) (hr : v r≤1) (hd : v (d r)=1)
    (he : r^3+r^2-2*r-1=0) (ht : t^7=1) (h7 : v 7=1)
    (hf : klein x y z=0) (hw : width v x y z=1) :
    v (label t x y z)=(reach v r t x y z)^4 := by
  have ht' : v t=1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 7≠0)).mp
    rw [←v.map_pow,ht,v.map_one,one_pow]
  have hw' : width v (t*x) (t^4*y) (t^2*z)=1 := by
    simpa only [width,v.map_mul,v.map_pow,ht',one_pow,one_mul] using hw
  have hf' := (diagonal t ht x y z).1.trans hf
  have hh := axes v _ _ _ ((klein_row r he _ _ _).trans (by rw [hf',mul_zero]))
    ((width_row v _ _ _ r hr hd he).trans hw')
  have h := congrArg v (triple r he (t*x) (t^4*y) (t^2*z))
  rw [v.map_mul,h7,one_mul,v.map_mul (d r ^ 3),v.map_pow,hd,one_pow,one_mul] at h
  exact h.symm.trans hh

theorem divisor (x y z r t : F) (hr : v r≤1) (hd : v (d r)=1)
    (he : r^3+r^2-2*r-1=0) (ht : t^7=1) (h7 : v 7=1)
    (hf : klein x y z=0) (hw : width v x y z=1) (hn : x*y*z≠0) :
    v (A t x y z/(x*y*z)) * (dist v x y z)^2 = (reach v r t x y z)^2 := by
  have ha : v (A t x y z) = (dist v x y z)^2*(reach v r t x y z)^2 := by
    apply (pow_left_inj₀ zero_le zero_le two_ne_zero).mp
    rw [←v.map_pow,half_label t x y z ht hf,v.map_mul,axes v x y z hf hw,
      label_order v x y z r t hr hd he ht h7 hf hw,mul_pow,←pow_mul,←pow_mul]
  rw [v.map_div,div_mul_eq_mul_div]
  apply (div_eq_iff ((v.ne_zero_iff).mpr hn)).mpr
  rw [ha,axes v x y z hf hw]
  rw [show (dist v x y z)^4 = (dist v x y z)^2*(dist v x y z)^2 by rw [←pow_add]]
  ac_rfl

end FctCubeSeven.KleinDiv

/-!
Specialization of the seven square roots on the flex triangles
of Poonen, Schaefer and Stoll. In the orientation of Cyclic the
product over the three finite points has sign plus seven times
the quadratic period.
-/

namespace FctCubeSeven.KleinDiv

open Octic Octic.Flex Cyclic

variable {F : Type} [Field F]

def value (t x y z : F) := A t x y z/(x*y*z)

def evaluate (s t x y z : F) :=
  value s (t⁻¹*x) ((t⁻¹)^4*y) ((t⁻¹)^2*z)

def mark (s t r : F) :=
  evaluate s t 1 r (1-r^2)*evaluate s t r (1-r^2) 1*evaluate s t (1-r^2) 1 r

private theorem translate (s t x y z : F) (ht : t^7=1) :
    evaluate s t x y z=value (s/t) x y z := by
  have hu : (t⁻¹)^7=1 := by rw [inv_pow,ht,inv_one]
  have ha : A s (t⁻¹*x) ((t⁻¹)^4*y) ((t⁻¹)^2*z)=A (s/t) x y z := by
    unfold A
    rw [div_eq_mul_inv]
    linear_combination (s^3*(t⁻¹)^3*y^2*z+x*y*z)*hu
  have hb : (t⁻¹*x)*((t⁻¹)^4*y)*((t⁻¹)^2*z)=x*y*z := by
    linear_combination x*y*z*hu
  unfold evaluate value
  rw [ha,hb]

private def M (r a b c : F) := 1+a*(1-r-r^2)+b*r+c*(r^2-2)
private def S (a b c : F) := a^3+3*a^2*b-4*a^2*c-2*a^2-a+3*a*b
private def T (a b c : F) := 1-a*b*c+S a b c+S b c a+S c a b
private def R (r a b c : F) :=
  (1-r^2)*(a^3-a^2*b-2*a^2*c+2*a*b*c)+
  r^3*(-a^2*b+a^2*c)+r*(5*a^2*b-4*a^2*c-a^2-a*b*c+a*b)

set_option maxHeartbeats 1500000 in
private theorem product (r a b c : F) (hr : r^3+r^2-2*r-1=0) :
    M r a b c*M r c a b*M r b c a=T a b c := by
  have h := congrArg (fun w => (R r a b c+R r b c a+R r c a b)*w) hr
  dsimp only [R] at h
  unfold M T S
  linear_combination h

private theorem cyclo (t : F) (ht : t^7=1) (hn : t≠1) :
    t^6+t^5+t^4+t^3+t^2+t+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination ht

private theorem product_at (t r : F) (ht : t^7=1) (hn : t≠1) (hr : r^3+r^2-2*r-1=0) :
    value t 1 r (1-r^2)*value t r (1-r^2) 1*value t (1-r^2) 1 r=7*D t := by
  have hb : r*(1-r^2)≠0 := by
    have hh : r*(1-r^2)*(r^2-3)=1 := by linear_combination (-r^2+r+1)*hr
    exact left_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
  have h1 : value t 1 r (1-r^2)=M r (t^6) (t^3) (t^5) := by
    unfold value
    rw [one_mul,div_eq_iff hb]
    unfold A M
    linear_combination (-t^5+r^2*(-t^6+t^5))*hr
  have h2 : value t r (1-r^2) 1=M r (t^5) (t^6) (t^3) := by
    unfold value
    rw [mul_one,div_eq_iff hb]
    unfold A M
    linear_combination (-t^3+r^2*(t^3-t^5))*hr
  have h3 : value t (1-r^2) 1 r=M r (t^3) (t^5) (t^6) := by
    unfold value
    rw [mul_one,mul_comm (1-r^2),div_eq_iff hb]
    unfold A M
    linear_combination (-t^6+r^2*(t^6-t^3))*hr
  rw [h1,h2,h3,product r _ _ _ hr]
  unfold T S D
  linear_combination (t^12-5*t^11+7*t^10+t^9-5*t^8-3*t^7-2*t^6+13*t^5-13*t^4+
    13*t^3-8*t-6)*cyclo t ht hn

private theorem nonzero (t : F) (ht : t^7=1) : t≠0 := by
  intro h
  rw [h,zero_pow (by decide)] at ht
  exact zero_ne_one ht

theorem mark_eq (s t r : F) (hs : s^7=1) (ht : t^7=1) (hn : s≠t)
    (hr : r^3+r^2-2*r-1=0) : mark s t r=7*D (s/t) := by
  have h : (s/t)^7=1 := by rw [div_pow,hs,ht,div_one]
  have hm : s/t≠1 := mt (div_eq_one_iff_eq (nonzero t ht)).mp hn
  simp only [mark,translate _ _ _ _ _ ht]
  exact product_at _ _ h hm hr

private theorem inverse (t : F) (ht : t^7=1) (hn : t≠1) : D t⁻¹= -D t := by
  have hi : t⁻¹=t^6 := by
    apply mul_left_cancel₀ (nonzero t ht)
    rw [mul_inv_cancel₀ (nonzero t ht),←pow_succ',ht]
  rw [hi]
  unfold D
  linear_combination (2*t^18-2*t^17+2*t^11-2*t^10+2*t^6-2*t^5+2*t^4-
    2*t^3+2)*cyclo t ht hn

theorem opposite (s t r : F) (hs : s^7=1) (ht : t^7=1) (hn : s≠t)
    (hr : r^3+r^2-2*r-1=0) : mark t s r= -mark s t r := by
  have h : (s/t)^7=1 := by rw [div_pow,hs,ht,div_one]
  have hm : s/t≠1 := mt (div_eq_one_iff_eq (nonzero t ht)).mp hn
  rw [mark_eq s t r hs ht hn hr,mark_eq t s r ht hs hn.symm hr,
    ←inv_div,inverse _ h hm,mul_neg]

theorem pair [CharZero F] (s t r : F) (hs : s^7=1) (ht : t^7=1) (hn : s≠t)
    (hr : r^3+r^2-2*r-1=0) : mark t s r/mark s t r= -1 := by
  have h : (s/t)^7=1 := by rw [div_pow,hs,ht,div_one]
  have hm : s/t≠1 := mt (div_eq_one_iff_eq (nonzero t ht)).mp hn
  have hd : D (s/t)≠0 := by
    intro h0
    have := D_square _ h hm
    rw [h0] at this
    norm_num at this
  rw [opposite _ _ _ hs ht hn hr,mark_eq _ _ _ hs ht hn hr,neg_div,
    div_self (mul_ne_zero (by norm_num) hd)]

end FctCubeSeven.KleinDiv

namespace FctCubeSeven.KleinDiv

open Octic Octic.Flex Cyclic WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F]

private theorem at_marker {x y z : F} (hf : klein x y z=0) (hp : x*y*z≠0) :
    image x y z hf=T₀ F ↔ U x y z=0 := by
  rw [image_finite hf hp,T₀,Point.some.injEq]
  constructor
  · rintro ⟨hx,_⟩
    unfold X at hx
    apply (mul_eq_zero.mp ?_).resolve_left (by norm_num : (4:F)≠0)
    apply (div_eq_zero_iff.mp ?_).resolve_right hp
    linear_combination -hx
  · intro h
    have hx : X x y z=7 := by simp [X,h]
    have hy := equation hf hp
    rw [hx] at hy
    exact ⟨hx,sq_eq_zero_iff.mp (by linear_combination hy)⟩

theorem support {r t x y z : F} (hr : r^3+r^2-2*r-1=0)
    (ht : t^7=1) (hf : klein x y z=0) (hn : x*y*z≠0) :
    label t x y z=0 ↔ Orbit 1 r (1-r^2) (t*x) (t^4*y) (t^2*z) := by
  have hm : klein 1 r (1-r^2)=0 := by unfold klein; linear_combination (-r^3+r-1)*hr
  have h0 : 1*r*(1-r^2)≠0 := by
    have hh : 1*r*(1-r^2)*(r^2-3)=1 := by linear_combination (-r^2+r+1)*hr
    exact left_ne_zero_of_mul (show 1*r*(1-r^2)*(r^2-3)≠0 by rw [hh]; exact one_ne_zero)
  have hi := (at_marker hm h0).mpr (by unfold U;linear_combination -hr)
  have hq := (diagonal t ht x y z).1.trans hf
  have hp : (t*x)*(t^4*y)*(t^2*z)≠0 := by
    rw [show (t*x)*(t^4*y)*(t^2*z)=x*y*z by linear_combination x*y*z*ht]
    exact hn
  have ha : U (t*x) (t^4*y) (t^2*z)=A t x y z := by
    unfold U A
    linear_combination (t^3*y^2*z+x*y*z)*ht
  have hb : label t x y z=0 ↔ image (t*x) (t^4*y) (t^2*z) hq=T₀ F := by
    rw [at_marker hq hp,ha,← sq_eq_zero_iff (a := A t x y z),
      half_label t x y z ht hf,mul_eq_zero]
    simp only [hn,false_or]
  rw [hb,←hi]
  refine ⟨fun h => fiber hm hq (Or.inl one_ne_zero) ?_ h.symm,
    fun h => (orbit_image hm hq h).symm⟩
  exact Or.inl (left_ne_zero_of_mul (left_ne_zero_of_mul hp))

end FctCubeSeven.KleinDiv

/-!
The cyclic quotient in the descent of Poonen, Schaefer and Stoll.
The elliptic distance is the product of the three distances to
cyclic translates, including the branch points with multiplicity.
The signed discriminant rather than its square distinguishes the
two cyclic orientations. No assertion about a Jacobian is used.
-/

namespace FctCubeSeven.KleinDiv.Fibre

open Cyclic Octic

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ)

section
variable {k : Type} [Field k]

def EDist (ι : k →+* F) (x y : F) : (E k).Point → Γ
  | .zero => if v x ≤ 1 then 1 else v x/v y
  | .some a b _ => if v x ≤ 1 then max (v (x-ι a)) (v (y-ι b)) else 1

def KDist (ι : k →+* F) (u : Fin 3 → F) (P : Fin 3 → k) :=
  max (v (u 0*ι (P 1)-u 1*ι (P 0))) (max (v (u 1*ι (P 2)-u 2*ι (P 1)))
    (v (u 2*ι (P 0)-u 0*ι (P 2)))) / width v (u 0) (u 1) (u 2)
end



def s (x y z : F) := x+y+z
def t (x y z : F) := x*y+y*z+z*x
def d (x y z : F) := (x-y)*(x-z)*(y-z)

structure On (x y z : F) : Prop where
  one : x*y*z=1
  orient : d x y z=2*s x y z+2*(s x y z)^2+(s x y z-4)*t x y z-3

theorem ratios {x y z : F} (hf : klein x y z=0) (hn : x*y*z≠0) :
    On (x/z) (y/x) (z/y) := by
  obtain ⟨⟨hx,hy⟩,hz⟩ := (show (x≠0 ∧ y≠0) ∧ z≠0 from by
    simpa only [mul_ne_zero_iff] using hn)
  have h : ∀ a b c : F, a≠0 → b≠0 → c≠0 → klein a b c=0 →
      a/c+(b/a)^2+b/a*(c/b)^2=0 := by
    intro a b c ha hb hc h
    unfold klein at h
    field_simp
    linear_combination h
  have h1 := h x y z hx hy hz hf
  have h2 := h y z x hy hz hx (by unfold klein at hf ⊢; linear_combination hf)
  have h3 := h z x y hz hx hy (by unfold klein at hf ⊢; linear_combination hf)
  have he : x/z*(y/x)*(z/y)=1 := by field_simp
  refine ⟨he,?_⟩
  unfold s t d
  linear_combination -2*h1-2*h2-2*h3-3*he

def close (x y z a b c : F) :=
  max (v (x-a)) (max (v (y-b)) (v (z-c)))

def delta (x y z a b c : F) :=
  max (v (s x y z-s a b c)) (v (t x y z-t a b c))

def Triple (x y z a b c : F) : Prop :=
  delta v x y z a b c=close v x y z a b c*close v y z x a b c*close v z x y a b c

variable {v} {x y z a b c : F} {r : Γ}

private theorem left (ha : v a≤1) (hb : v b≤r) : v (a*b)≤r := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans hb

private theorem right (ha : v a≤r) (hb : v b≤1) : v (a*b)≤r := by
  rw [mul_comm]
  exact left hb ha

private theorem small (v : Valuation F Γ) (n : ℕ) : v (n:F)≤1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih v.map_one.le

private theorem prod_diff (hx : v x≤1) (hb : v b≤1)
    (ha : v (x-a)≤r) (hy : v (y-b)≤r) : v (x*y-a*b)≤r := by
  rw [show x*y-a*b=x*(y-b)+(x-a)*b by ring]
  exact v.map_add_le (left hx hy) (right ha hb)

private theorem close_le (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) :
    close v x y z a b c ≤ 1 :=
  max_le (v.map_sub_le hx ha) (max_le (v.map_sub_le hy hb) (v.map_sub_le hz hc))

private theorem near (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) :
    delta v x y z a b c≤close v x y z a b c := by
  have h : v (x-a)≤close v x y z a b c ∧ v (y-b)≤close v x y z a b c ∧
      v (z-c)≤close v x y z a b c := by
    simpa only [close,max_le_iff] using (le_refl (close v x y z a b c))
  apply max_le
  · rw [show s x y z-s a b c=(x-a)+(y-b)+(z-c) by unfold s;ring]
    exact v.map_add_le (v.map_add_le h.1 h.2.1) h.2.2
  · rw [show t x y z-t a b c=(x*y-a*b)+(y*z-b*c)+(z*x-c*a) by unfold t;ring]
    exact v.map_add_le (v.map_add_le (prod_diff hx hb h.1 h.2.1)
      (prod_diff hy hc h.2.1 h.2.2)) (prod_diff hz ha h.2.2 h.1)

private theorem On.rotate (h : On x y z) : On y z x := by
  obtain ⟨h₁,h₂⟩ := h
  unfold s t d at h₂
  constructor
  · linear_combination h₁
  · unfold s t d
    linear_combination h₂

private theorem delta_rotate (v : Valuation F Γ) (x y z a b c : F) :
    delta v y z x a b c=delta v x y z a b c := by
  unfold delta
  rw [show s y z x=s x y z by unfold s;ring,
    show t y z x=t x y z by unfold t;ring]

private theorem Triple.rotate (h : Triple v y z x a b c) : Triple v x y z a b c := by
  unfold Triple at *
  rw [delta_rotate] at h
  rw [h]
  ac_rfl

private theorem Triple.turn (h : Triple v y z x b c a) : Triple v x y z a b c := by
  have hh (x y z a b c : F) : close v y z x b c a=close v x y z a b c := by
    unfold close
    rw [←max_assoc,max_comm (max _ _)]
  unfold Triple at *
  rw [delta_rotate,show delta v x y z b c a=delta v x y z a b c by
    unfold delta
    rw [show s b c a=s a b c by unfold s;ring,
      show t b c a=t a b c by unfold t;ring],
    hh x y z a b c,hh y z x a b c,hh z x y a b c] at h
  exact h

private theorem discr (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1)
    (hp : On x y z) (hq : On a b c)
    (hs : v (s x y z-s a b c)≤r) (ht : v (t x y z-t a b c)≤r) :
    v (d x y z-d a b c)≤r := by
  have h2 : v 2≤1 := by simpa only [Nat.cast_ofNat] using small v 2
  have h4 : v 4≤1 := by simpa only [Nat.cast_ofNat] using small v 4
  have h₁ : v (s x y z)≤1 := v.map_add_le (v.map_add_le hx hy) hz
  have h₂ : v (s a b c)≤1 := v.map_add_le (v.map_add_le ha hb) hc
  have h₃ : v (t a b c)≤1 := v.map_add_le (v.map_add_le (left ha hb) (left hb hc)) (left hc ha)
  rw [hp.orient,hq.orient]
  generalize s x y z=j at *; generalize s a b c=k at *
  generalize t x y z=p at *; generalize t a b c=q at *
  rw [show 2*j+2*j^2+(j-4)*p-3-(2*k+2*k^2+(k-4)*q-3)=
    (2+2*(j+k)+q)*(j-k)+(j-4)*(p-q) by ring]
  exact v.map_add_le (left (v.map_add_le (v.map_add_le h2
    (left h2 (v.map_add_le h₁ h₂))) h₃) hs) (left (v.map_sub_le h₁ h4) ht)

private theorem cubic (hx : v x≤1) (hp : On x y z) (hq : On a b c)
    (hs : v (s x y z-s a b c)≤r) (ht : v (t x y z-t a b c)≤r) :
    v ((x-a)*(x-b)*(x-c))≤r := by
  have h : (x-a)*(x-b)*(x-c)=x*(x*(s x y z-s a b c)-(t x y z-t a b c)) := by
    unfold s t
    linear_combination hp.one-hq.one
  rw [h]
  exact left hx (v.map_sub_le (left hx hs) ht)

private theorem aligned (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) (h2 : v 2=1)
    (hp : On x y z) (hq : On a b c)
    (hab : v (a-b)=1) (hac : v (a-c)=1)
    (hxa : v (x-a)<1) : Triple v x y z a b c := by
  have hxb : v (x-b)=1 := by
    rw [show x-b=(x-a)+(a-b) by ring,
      v.map_add_eq_of_lt_right (hxa.trans_eq hab.symm),hab]
  have hxc : v (x-c)=1 := by
    rw [show x-c=(x-a)+(a-c) by ring,
      v.map_add_eq_of_lt_right (hxa.trans_eq hac.symm),hac]
  have h1 : close v y z x a b c=1 := by
    apply le_antisymm (close_le hy hz hx ha hb hc)
    exact hxc.ge.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : close v z x y a b c=1 := by
    apply le_antisymm (close_le hz hx hy ha hb hc)
    exact hxb.ge.trans ((le_max_left _ _).trans (le_max_right _ _))
  unfold Triple
  rw [h1,h3,mul_one,mul_one]
  apply le_antisymm (near hx hy hz ha hb hc)
  let r := delta v x y z a b c
  have hs : v (s x y z-s a b c)≤r := le_max_left _ _
  have ht : v (t x y z-t a b c)≤r := le_max_right _ _
  have hd := discr hx hy hz ha hb hc hp hq hs ht
  have hxa' := cubic hx hp hq hs ht
  rw [v.map_mul,v.map_mul,hxb,hxc,mul_one,mul_one] at hxa'
  have he : v (y+z-(b+c))≤r := by
    rw [show y+z-(b+c)=(s x y z-s a b c)-(x-a) by unfold s;ring]
    exact v.map_sub_le hs hxa'
  have hq' : v ((x-y)*(x-z)-(a-b)*(a-c))≤r := by
    have hh : v (x*(y+z)-a*(b+c))≤r := prod_diff hx (v.map_add_le hb hc) hxa' he
    have hk : v (x*x-a*a)≤r := prod_diff hx ha hxa' hxa'
    rw [show (x-y)*(x-z)-(a-b)*(a-c)=(x*x-a*a)-2*(x*(y+z)-a*(b+c))+
      (t x y z-t a b c) by unfold t;ring]
    exact v.map_add_le (v.map_sub_le hk (left h2.le hh)) ht
  have hm : v (y-z-(b-c))≤r := by
    have hj := v.map_sub_le hd (right hq' (v.map_sub_le hy hz))
    rw [show d x y z-d a b c-((x-y)*(x-z)-(a-b)*(a-c))*(y-z)=
      (a-b)*(a-c)*(y-z-(b-c)) by unfold d;ring,
      v.map_mul,v.map_mul,hab,hac,one_mul,one_mul] at hj
    exact hj
  apply max_le hxa'
  apply max_le
  · have hu := v.map_add_le he hm
    rw [show y+z-(b+c)+(y-z-(b-c))=2*(y-b) by ring,v.map_mul,h2,one_mul] at hu
    exact hu
  · have hu := v.map_sub_le he hm
    rw [show y+z-(b+c)-(y-z-(b-c))=2*(z-c) by ring,v.map_mul,h2,one_mul] at hu
    exact hu

private theorem large (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1)
    (hp : On x y z) (hq : On a b c)
    (he : v (x-a)≥1) (hf : v (y-a)≥1) (hg : v (z-a)≥1) :
    Triple v x y z a b c := by
  have h1 := le_antisymm (close_le hx hy hz ha hb hc) (he.trans (le_max_left _ _))
  have h2 := le_antisymm (close_le hy hz hx ha hb hc) (hf.trans (le_max_left _ _))
  have h3 := le_antisymm (close_le hz hx hy ha hb hc) (hg.trans (le_max_left _ _))
  unfold Triple
  rw [h1,h2,h3,one_mul,one_mul]
  apply le_antisymm ((near hx hy hz ha hb hc).trans h1.le)
  have hs : v (s a b c-s x y z)≤delta v x y z a b c := by
    rw [v.map_sub_swap]; exact le_max_left _ _
  have ht : v (t a b c-t x y z)≤delta v x y z a b c := by
    rw [v.map_sub_swap]; exact le_max_right _ _
  have hu := cubic ha hq hp hs ht
  rw [v.map_mul,v.map_mul,v.map_sub_swap a x,v.map_sub_swap a y,v.map_sub_swap a z] at hu
  exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hf) hg).trans hu

private theorem at_one (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) (h2 : v 2=1)
    (hp : On x y z) (hq : On a b c)
    (hab : v (a-b)=1) (hac : v (a-c)=1) :
    Triple v x y z a b c := by
  rcases lt_or_ge (v (x-a)) 1 with he|he
  · exact aligned hx hy hz ha hb hc h2 hp hq hab hac he
  rcases lt_or_ge (v (y-a)) 1 with hf|hf
  · exact Triple.rotate (aligned hy hz hx ha hb hc h2 hp.rotate hq hab hac hf)
  rcases lt_or_ge (v (z-a)) 1 with hg|hg
  · exact Triple.rotate (Triple.rotate
      (aligned hz hx hy ha hb hc h2 hp.rotate.rotate hq hab hac hg))
  exact large hx hy hz ha hb hc hp hq he hf hg

private theorem ramified (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hp : On x y z) (hq : On a a a)
    (hu : v (2+8*a+6*a^2)=1) :
    Triple v x y z a a a := by
  have h1 : close v y z x a a a=close v x y z a a a := by
    unfold close;rw [←max_assoc,max_comm (max _ _)]
  have h2 : close v z x y a a a=close v x y z a a a := by
    unfold close;rw [max_comm (v (z-a)),max_assoc]
  unfold Triple
  rw [h1,h2,←sq,←pow_succ]
  let r := close v x y z a a a
  let ε := delta v x y z a a a
  have hbound : r≤1 := close_le hx hy hz ha ha ha
  have hle : ε≤r := near hx hy hz ha ha ha
  apply le_antisymm
  · rcases lt_or_eq_of_le hbound with hr|hr
    · have hr1 : v (x-a)≤r := le_max_left _ _
      have hr2 : v (y-a)≤r := (le_max_left _ _).trans (le_max_right _ _)
      have hr3 : v (z-a)≤r := (le_max_right _ _).trans (le_max_right _ _)
      have hs : v (s x y z-s a a a)≤r := (le_max_left _ _).trans hle
      have h4 : v 4≤1 := by simpa only [Nat.cast_ofNat] using small v 4
      have he : v ((t x y z-t a a a)-a*(s x y z-s a a a))≤r^3 := by
        have heq : a*((t x y z-t a a a)-a*(s x y z-s a a a))=
            (a-x)*(a-y)*(a-z) := by
          unfold t s
          linear_combination hp.one-hq.one
        have hev : v a=1 := by
          apply (pow_left_inj₀ zero_le zero_le (by decide : 3≠0)).mp
          rw [←v.map_pow,show a^3=a*a*a by ring,hq.one,v.map_one,one_pow]
        have H := congrArg v heq
        rw [v.map_mul,hev,one_mul,v.map_mul,v.map_mul,v.map_sub_swap a x,
          v.map_sub_swap a y,v.map_sub_swap a z] at H
        rw [H,pow_succ,sq]
        exact mul_le_mul' (mul_le_mul' hr1 hr2) hr3
      have hd : v (d x y z)≤r^3 := by
        have hxy : v (x-y)≤r := by rw [← sub_sub_sub_cancel_right x y a]; exact v.map_sub_le hr1 hr2
        have hxz : v (x-z)≤r := by rw [← sub_sub_sub_cancel_right x z a]; exact v.map_sub_le hr1 hr3
        have hyz : v (y-z)≤r := by rw [← sub_sub_sub_cancel_right y z a]; exact v.map_sub_le hr2 hr3
        rw [d,v.map_mul,v.map_mul,pow_succ,sq]
        exact mul_le_mul' (mul_le_mul' hxy hxz) hyz
      have hj : v (s x y z-4)≤1 :=
        v.map_sub_le (v.map_add_le (v.map_add_le hx hy) hz) h4
      have hk := v.map_sub_le hd (left hj he)
      have heq : d x y z-(s x y z-4)*((t x y z-t a a a)-a*(s x y z-s a a a))=
          (2+8*a+6*a^2+(2+a)*(s x y z-s a a a))*(s x y z-s a a a) := by
        rw [hp.orient]
        have hh := hq.orient
        unfold d s t at hh
        unfold s t
        linear_combination -hh
      have htwo : v 2≤1 := by simpa only [Nat.cast_ofNat] using small v 2
      have hu' := (left (v.map_add_le htwo ha) hs).trans_lt (hr.trans_eq hu.symm)
      rw [heq,v.map_mul,v.map_add_eq_of_lt_left hu',hu,one_mul] at hk
      apply max_le hk
      rw [←sub_add_cancel (t x y z-t a a a) (a*(s x y z-s a a a))]
      exact v.map_add_le he (left ha hk)
    · change ε≤r^3
      exact hle.trans (by rw [hr,one_pow])
  · have hl {x y z : F} (hx : v x≤1) (hp : On x y z)
        (he : delta v x y z a a a=ε) : v (x-a)^3≤ε := by
      rw [←he]
      simpa only [v.map_mul,pow_succ,pow_zero,one_mul] using
        (cubic hx hp hq (r:=delta v x y z a a a) (le_max_left _ _) (le_max_right _ _))
    have hδ : delta v y z x a a a=ε := delta_rotate v x y z a a a
    have hδ' : delta v z x y a a a=ε := (delta_rotate v y z x a a a).trans hδ
    unfold close
    rcases max_choice (v (x-a)) (max (v (y-a)) (v (z-a))) with h|h <;> rw [h]
    · exact hl hx hp rfl
    · rcases max_choice (v (y-a)) (v (z-a)) with h|h <;> rw [h]
      · exact hl hy hp.rotate hδ
      · exact hl hz hp.rotate.rotate hδ'

theorem product (hx : v x≤1) (hy : v y≤1) (hz : v z≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1)
    (hp : On x y z) (hq : On a b c) (h2 : v 2=1)
    (hab : a=b ∨ v (a-b)=1) (hac : a=c ∨ v (a-c)=1) (_hbc : b=c ∨ v (b-c)=1)
    (hu : a=b → a=c → v (2+8*a+6*a^2)=1) :
    Triple v x y z a b c := by
  rcases hab with rfl|hab
  · rcases hac with rfl|hac
    · exact ramified hx hy hz ha hp hq (hu rfl rfl)
    · rw [v.map_sub_swap] at hac
      exact Triple.turn (Triple.turn (at_one hz hx hy hc ha ha h2
        hp.rotate.rotate hq.rotate.rotate hac hac))
  · rcases hac with rfl|hac
    · rw [v.map_sub_swap] at hab
      exact Triple.turn (at_one hy hz hx hb ha ha h2 hp.rotate hq.rotate hab hab)
    · exact at_one hx hy hz ha hb hc h2 hp hq hab hac

variable {k : Type} [Field k]
  (ι : k →+* F)

def minor (x y z : F) (a b c : k) :=
  max (v (x*ι b-y*ι a)) (max (v (y*ι c-z*ι b)) (v (z*ι a-x*ι c)))

private theorem affine {L : Type} [Field L] {x y z : L} (hn : x*y*z≠0) :
    X x y z=3-4*s (x/z) (y/x) (z/y) ∧
    Y x y z=4-12*s (x/z) (y/x) (z/y)+8*t (x/z) (y/x) (z/y) := by
  simp only [mul_ne_zero_iff] at hn
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  dsimp only [X,Y,W,U,V,s,t]
  constructor <;> field_simp <;> ring

private theorem affine_dist (h₂ : v 2=1) (x y z a b c : F) :
    max (v ((3-4*s x y z)-(3-4*s a b c)))
      (v ((4-12*s x y z+8*t x y z)-(4-12*s a b c+8*t a b c))) =
      delta v x y z a b c := by
  have h4 : v 4=1 := by rw [show (4:F)=2^2 by norm_num,v.map_pow,h₂,one_pow]
  have h8 : v 8=1 := by rw [show (8:F)=2^3 by norm_num,v.map_pow,h₂,one_pow]
  have h12 : v 12≤1 := by simpa only [Nat.cast_ofNat] using small v 12
  set j := s x y z-s a b c
  set h := t x y z-t a b c
  rw [show (3-4*s x y z)-(3-4*s a b c)= -(4*j) by unfold j;ring,
    show (4-12*s x y z+8*t x y z)-(4-12*s a b c+8*t a b c)=
      8*h-12*j by unfold j h;ring,v.map_neg,v.map_mul,h4,one_mul]
  have hh : v (8*h)=v h := by rw [v.map_mul,h8,one_mul]
  have hj : v (12*j)≤v j := left h12 le_rfl
  apply le_antisymm
  · exact max_le (le_max_left _ _) (v.map_sub_le (hh.le.trans (le_max_right _ _))
      (hj.trans (le_max_left _ _)))
  · apply max_le (le_max_left _ _)
    change v h ≤ _
    rw [←hh]
    conv_lhs => rw [←sub_add_cancel (8*h) (12*j)]
    exact v.map_add_le (le_max_right _ _) (hj.trans (le_max_left _ _))

private theorem minor_ratio {x y : F} {a b : k} (hy : v y=1) (hb : v (ι b)=1) :
    v (x/y-ι (a/b))=v (x*ι b-y*ι a) := by
  have hy' : y≠0 := v.ne_zero_iff.mp (by rw [hy];exact one_ne_zero)
  have hb' : ι b≠0 := v.ne_zero_iff.mp (by rw [hb];exact one_ne_zero)
  rw [map_div₀,div_sub_div _ _ hy' hb',v.map_div,v.map_mul,hy,hb,one_mul,div_one]

private theorem minor_close {a b c : k} (hx : v x=1) (hy : v y=1) (hz : v z=1)
    (ha : v (ι a)=1) (hb : v (ι b)=1) (hc : v (ι c)=1) :
    close v (x/z) (y/x) (z/y) (ι (a/c)) (ι (b/a)) (ι (c/b))=minor (v:=v) ι x y z a b c := by
  rw [close,minor,minor_ratio ι hz hc,minor_ratio ι hx ha,minor_ratio ι hy hb,
    v.map_sub_swap (x*ι c),v.map_sub_swap (y*ι a),v.map_sub_swap (z*ι b),
    max_comm (v (z*ι a-x*ι c)),max_assoc]

private theorem transport [CharZero k] (hv : ∀ m:k, m≠0→v (ι m)=1)
    (hx : v x≤1) (hy : v y≤1) (hz : v z≤1) (h : On x y z)
    {a b c:k} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hq : On a b c) :
    Triple v x y z (ι a) (ι b) (ι c) := by
  have h2 : v 2=1 := by simpa only [map_ofNat] using hv 2 (by norm_num)
  have sep (a b:k) : ι a=ι b ∨ v (ι a-ι b)=1 := by
    by_cases hh : a=b
    · exact Or.inl (congrArg ι hh)
    · exact Or.inr (by rw [←map_sub];exact hv _ (sub_ne_zero.mpr hh))
  have hh : On (ι a) (ι b) (ι c) := by
    constructor
    · rw [←map_mul,←map_mul,hq.one,map_one]
    · simpa only [d,s,t,map_sub,map_add,map_mul,map_ofNat,map_pow] using congrArg ι hq.orient
  apply product hx hy hz (hv a ha).le (hv b hb).le (hv c hc).le h hh h2
    (sep a b) (sep a c) (sep b c)
  intro he hf
  have hb' := ι.injective he
  have hc' := ι.injective hf
  subst b c
  have he' : 2+8*a+6*a^2≠0 := by
    intro h0
    have hm := hq.one
    have hn : (112:k)=0 := by
      linear_combination (13*a^2+5*a-11)*h0-(78*a+134)*hm
    norm_num at hn
  simpa only [map_add,map_mul,map_pow,map_ofNat] using hv _ he'

private theorem undeformed [CharZero k] (hv : ∀ m:k, m≠0→v (ι m)=1)
    (hx : v x=1) (hy : v y=1) (hz : v z=1)
    (hp : klein x y z=0) (hn : x*y*z≠0)
    {a b c : k} (hq : klein a b c=0) (hm : a*b*c≠0) :
    EDist v ι (X x y z) (Y x y z) (image a b c hq)=
      minor (v:=v) ι x y z a b c*minor (v:=v) ι y z x a b c*minor (v:=v) ι z x y a b c := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := (show (a≠0 ∧ b≠0) ∧ c≠0 from by
    simpa only [mul_ne_zero_iff] using hm)
  have ha' := hv a ha
  have hb' := hv b hb
  have hc' := hv c hc
  have rx : v (x/z)≤1 := by rw [v.map_div,hx,hz,div_one]
  have ry : v (y/x)≤1 := by rw [v.map_div,hy,hx,div_one]
  have rz : v (z/y)≤1 := by rw [v.map_div,hz,hy,div_one]
  have he := transport ι hv rx ry rz (ratios hp hn) (div_ne_zero ha hc)
    (div_ne_zero hb ha) (div_ne_zero hc hb) (ratios hq hm)
  have hvx : v (X x y z)≤1 := by
    rw [(affine hn).1]
    apply v.map_sub_le
    · simpa only [Nat.cast_ofNat] using small v 3
    · exact left (by simpa only [Nat.cast_ofNat] using small v 4)
        (v.map_add_le (v.map_add_le rx ry) rz)
  have h2 : v 2=1 := by simpa only [map_ofNat] using hv 2 (by norm_num)
  unfold Triple at he
  rw [minor_close ι hx hy hz ha' hb' hc',minor_close ι hy hz hx ha' hb' hc',
    minor_close ι hz hx hy ha' hb' hc'] at he
  rw [image_finite hq hm,EDist,ite_eq_left hvx,(affine hn).1,(affine hn).2,
    (affine hm).1,(affine hm).2]
  simp only [s,t,map_add,map_mul,map_sub,map_ofNat]
  exact (affine_dist h2 _ _ _ _ _ _).trans he

private theorem degree (h2 : v 2=1) (hp : klein x y z=0) (hn : x*y*z≠0)
    (hx : v x=1) (hy : v y≤1) (hz : v z<1) :
    1<v (X x y z) ∧ v (X x y z)/v (Y x y z)=v z := by
  have h' := axis v x y z hp hx hy hz.le
  have hz' : 0<v z := v.pos_iff.mpr (right_ne_zero_of_mul hn)
  have ht : v z^3<v z^2 := pow_lt_pow_right_of_lt_one₀ hz' hz (by decide)
  have hs : v z^2<v z := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hz' hz (show 1<2 by decide)
  have h4 : v 4=1 := by rw [show (4:F)=2^2 by norm_num,v.map_pow,h2,one_pow]
  have hxyz : v (x*y*z)=v z^4 := by
    rw [v.map_mul,v.map_mul,hx,h',one_mul,pow_succ _ 3]
  have hh : v z^4<v z^2 := pow_lt_pow_right_of_lt_one₀ hz' hz (by decide)
  have hu : v (U x y z)=v z^2 := by
    have hxy : v (x^2*y)<v z^2 := by
      rw [v.map_mul,v.map_pow,hx,h',one_pow,one_mul];exact ht
    have hyz : v (y^2*z)<v z^2 := by
      rw [v.map_mul,v.map_pow,h']
      exact (mul_le_of_le_one_right zero_le hz.le).trans_lt
        ((pow_le_of_le_one zero_le (ht.le.trans (hs.le.trans hz.le)) two_ne_zero).trans_lt ht)
    have hzx : v (z^2*x)=v z^2 := by rw [v.map_mul,v.map_pow,hx,mul_one]
    have hsum : v (x^2*y+y^2*z+z^2*x)=v z^2 := by
      rw [v.map_add_eq_of_lt_right ((v.map_add_lt hxy hyz).trans_eq hzx.symm),hzx]
    rw [U,v.map_add_eq_of_lt_left (hxyz.trans_lt (hh.trans_eq hsum.symm)),hsum]
  have hw : v (W x y z)=v z := by
    have hh₁ : v (x*y^2)<v z := by
      rw [v.map_mul,hx,one_mul,v.map_pow]
      exact (pow_le_of_le_one zero_le hy two_ne_zero).trans_lt (h'.trans_lt (ht.trans hs))
    have hh₂ : v (y*z^2)<v z := by
      rw [v.map_mul,v.map_pow];exact (mul_le_of_le_one_left zero_le hy).trans_lt hs
    have hh₃ : v (z*x^2)=v z := by rw [v.map_mul,v.map_pow,hx,one_pow,mul_one]
    have hv : v (2*V x y z)=v z := by
      rw [v.map_mul,h2,one_mul,V,v.map_add_eq_of_lt_right
        ((v.map_add_lt hh₁ hh₂).trans_eq hh₃.symm),hh₃]
    have hw₁ : v (-(3:F)*U x y z)<v z := by
      rw [v.map_mul,v.map_neg,hu]
      have h3 : v 3≤1 := by simpa only [Nat.cast_ofNat] using small v 3
      exact (mul_le_of_le_one_left zero_le h3).trans_lt hs
    have hw₂ : v (4*x*y*z)<v z := by
      rw [show 4*x*y*z=4*(x*y*z) by ring,v.map_mul,h4,one_mul,hxyz]
      exact hh.trans hs
    have hw₃ : v (-3*U x y z+2*V x y z)=v z := by
      rw [v.map_add_eq_of_lt_right (hw₁.trans_eq hv.symm),hv]
    rw [W,v.map_add_eq_of_lt_left (hw₂.trans_eq hw₃.symm),hw₃]
  have hk : 1<v (4*U x y z/(x*y*z)) := by
    rw [v.map_div,v.map_mul,h4,hu,one_mul,hxyz]
    exact (one_lt_div₀ (pow_pos hz' 4)).mpr hh
  have h7 : v 7≤1 := by simpa only [Nat.cast_ofNat] using small v 7
  rw [X,v.map_sub_eq_of_lt_right (h7.trans_lt hk)]
  refine ⟨hk,?_⟩
  rw [Y,v.map_div,v.map_div,hxyz,v.map_mul,v.map_mul,h4,hu,hw,one_mul,one_mul]
  have hn' := hz'.ne'
  field_simp

private def Sweep [CharZero k] (v : Valuation F Γ) (ι : k →+* F)
    (x y z : F) (a b c : k) (hq : klein a b c=0) :=
  EDist v ι (X x y z) (Y x y z) (image a b c hq)=
    minor (v:=v) ι x y z a b c*minor (v:=v) ι y z x a b c*minor (v:=v) ι z x y a b c

private theorem minor_cycle (v : Valuation F Γ) (x y z : F) (a b c : k) :
    minor (v:=v) ι y z x b c a=minor (v:=v) ι x y z a b c := by
  rw [minor,minor,←max_assoc,max_comm (max _ _)]

private theorem Sweep.rotate [CharZero k] {ι : k →+* F}
    {a b c : k} {hq : klein a b c=0}
    (h : Sweep v ι y z x a b c hq) : Sweep v ι x y z a b c hq := by
  have hu : U y z x=U x y z := by unfold U;ring
  have hw : W y z x=W x y z := by unfold W U V;ring
  have hh : y*z*x=x*y*z := by ring
  unfold Sweep X Y at *
  rw [hu,hw,hh] at h
  rw [h]
  ac_rfl

private theorem Sweep.turn [CharZero k] {ι : k →+* F}
    {a b c : k} {hq : klein a b c=0} {hr : klein b c a=0}
    (h : Sweep v ι x y z b c a hr) : Sweep v ι x y z a b c hq := by
  have hi : image a b c hq=image b c a hr :=
    orbit_image hq hr (Or.inr (Or.inl ⟨1,one_ne_zero,by simp,by simp,by simp⟩))
  unfold Sweep at *
  rw [hi,h,minor_cycle ι v z x y a b c,minor_cycle ι v x y z a b c,minor_cycle ι v y z x a b c]
  ac_rfl

private theorem along [CharZero k] (hv : ∀ m:k,m≠0→v (ι m)=1)
    (hp : klein x y z=0) (hn : x*y*z≠0)
    (hx : v x=1) (hy : v y≤1) (hz : v z≤1)
    {a : k} (ha : a≠0) (hq : klein a 0 0=0) :
    Sweep v ι x y z a 0 0 hq := by
  have hh := axis v x y z hp hx hy hz
  have hle := hh.le.trans (pow_le_of_le_one zero_le hz (by decide : 3≠0))
  have h1 (x y z : F) : minor (v:=v) ι x y z a 0 0=max (v y) (v z) := by
    simp [minor,v.map_mul,hv a ha]
  rw [Sweep,image_infty hq (by simp),WeierstrassCurve.Affine.Point.zero_def,
    EDist,h1,h1,h1,hx,max_eq_right hle,max_eq_right hz,max_eq_left hy,mul_one,mul_one]
  rcases hz.lt_or_eq with hz'|hz'
  · have h2 : v 2=1 := by simpa only [map_ofNat] using hv 2 (by norm_num)
    obtain ⟨h3,h4⟩ := degree h2 hp hn hx hy hz'
    rw [ite_eq_right h3.not_ge,h4]
  · have hy' : v y=1 := by rw [hh,hz',one_pow]
    have hxl : v (X x y z)≤1 := by
      rw [(affine hn).1]
      apply v.map_sub_le
      · simpa only [Nat.cast_ofNat] using small v 3
      · apply left (by simpa only [Nat.cast_ofNat] using small v 4)
        apply v.map_add_le
        · apply v.map_add_le <;> simp only [v.map_div,hx,hy',hz',div_one,le_refl]
        · simp only [v.map_div,hy',hz',div_one,le_refl]
    rw [ite_eq_left hxl,hz']

private theorem at_axis [CharZero k] (hv : ∀ m:k,m≠0→v (ι m)=1)
    (hp : klein x y z=0) (hn : x*y*z≠0)
    (hx : v x=1) (hy : v y≤1) (hz : v z≤1)
    {a b c : k} (hq : klein a b c=0) (hm : a≠0 ∨ b≠0 ∨ c≠0) :
    Sweep v ι x y z a b c hq := by
  by_cases hh : a*b*c=0
  · simp only [mul_eq_zero] at hh
    rcases hh with (rfl | rfl) | rfl
    · have h' : b=0 ∨ c=0 := by
        simpa [klein] using hq
      rcases h' with rfl | rfl
      · have hc : c≠0 := by simpa using hm
        exact Sweep.turn (hr:=by simp [klein]) (Sweep.turn
          (along ι hv hp hn hx hy hz hc (by simp [klein])))
      · have hb : b≠0 := by simpa using hm
        exact Sweep.turn (along ι hv hp hn hx hy hz hb (by simp [klein]))
    · have h' : c=0 ∨ a=0 := by simpa [klein] using hq
      rcases h' with rfl | rfl
      · exact along ι hv hp hn hx hy hz (by simpa using hm) hq
      · have hc : c≠0 := by simpa using hm
        exact Sweep.turn (hr:=by simp [klein]) (Sweep.turn
          (along ι hv hp hn hx hy hz hc (by simp [klein])))
    · have h' : a=0 ∨ b=0 := by simpa [klein] using hq
      rcases h' with rfl | rfl
      · have hb : b≠0 := by simpa using hm
        exact Sweep.turn (along ι hv hp hn hx hy hz hb (by simp [klein]))
      · exact along ι hv hp hn hx hy hz (by simpa using hm) hq
  rcases hz.lt_or_eq with hz'|hz'
  · have h2 : v 2=1 := by simpa only [map_ofNat] using hv 2 (by norm_num)
    have h3 := (degree h2 hp hn hx hy hz').1
    obtain ⟨⟨ha,hb⟩,hc⟩ := (show (a≠0 ∧ b≠0) ∧ c≠0 from by
      simpa only [mul_ne_zero_iff] using hh)
    have h (i j l : k) (hi : i≠0) (hj : j≠0) (hl : l≠0) :
        minor (v:=v) ι x y z i j l=1 := by
      have hz1 : v (z*ι i)<v (x*ι l) := by
        rw [v.map_mul,v.map_mul,hx,hv i hi,hv l hl,mul_one,mul_one]
        exact hz'
      have h1 : v (z*ι i-x*ι l)=1 := by
        rw [v.map_sub_eq_of_lt_right hz1,v.map_mul,hx,hv l hl,one_mul]
      have h2 := v.map_sub_le (left hx.le (hv j hj).le) (left hy (hv i hi).le)
      have h3 := v.map_sub_le (left hy (hv l hl).le) (left hz (hv j hj).le)
      rw [minor,h1,max_eq_right h3,max_eq_right h2]
    rw [Sweep,image_finite hq hh,EDist,ite_eq_right h3.not_ge,h a b c ha hb hc,
      minor_cycle ι v x y z c a b,←minor_cycle ι v z x y a b c,h c a b hc ha hb,
      h b c a hb hc ha,one_mul,one_mul]
  · have hy' : v y=1 := by rw [axis v x y z hp hx hy hz,hz',one_pow]
    exact undeformed ι hv hx hy' hz' hp hn hq hh

private theorem normalized [CharZero k] (hv : ∀ m:k,m≠0→v (ι m)=1)
    (hp : klein x y z=0) (hn : x*y*z≠0)
    (hw : width v x y z=1) {a b c:k}
    (hq : klein a b c=0) (hm : a≠0 ∨ b≠0 ∨ c≠0) :
    Sweep v ι x y z a b c hq := by
  obtain ⟨hx,hy,hz⟩ : v x≤1 ∧ v y≤1 ∧ v z≤1 := by
    simpa only [width,max_le_iff] using hw.le
  rcases le_max_iff.mp (show 1≤max (v x) (max (v y) (v z)) from hw.ge) with h|h
  · exact at_axis ι hv hp hn (le_antisymm hx h) hy hz hq hm
  rcases le_max_iff.mp h with h|h
  · exact Sweep.rotate (at_axis ι hv (by unfold klein at hp ⊢;linear_combination hp)
      (by rwa [mul_comm _ x,←mul_assoc]) (le_antisymm hy h) hz hx hq hm)
  · exact Sweep.rotate (Sweep.rotate (at_axis ι hv
      (by unfold klein at hp ⊢;linear_combination hp)
      (by rwa [mul_assoc,mul_comm z]) (le_antisymm hz h) hx hy hq hm))

private theorem raise_minor (v : Valuation F Γ) (r x y z : F) (a b c : k) :
    minor (v:=v) ι (x/r) (y/r) (z/r) a b c=minor (v:=v) ι x y z a b c/v r := by
  have hh (x y : F) (a b : k) :
      v (x/r*ι b-y/r*ι a)=v (x*ι b-y*ι a)/v r := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,v.map_div]
  have hm (p q : Γ) : max (p/v r) (q/v r)=max p q/v r := by
    rcases le_total p q with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h zero_le)]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h zero_le)]
  rw [minor,minor,hh,hh,hh,hm,hm]

theorem fibre [CharZero k] (v : Valuation F Γ) (ι : k →+* F)
    (hv : ∀ a:k, a≠0 → v (ι a)=1) (u : Fin 3 → F) (P : Fin 3 → k)
    (hp : klein (u 0) (u 1) (u 2)=0) (hn : u 0*u 1*u 2≠0)
    (hq : klein (P 0) (P 1) (P 2)=0) (hm : P≠0) :
    EDist v ι (X (u 0) (u 1) (u 2)) (Y (u 0) (u 1) (u 2)) (image _ _ _ hq)=
      KDist v ι u P*KDist v ι u ![P 1,P 2,P 0]*KDist v ι u ![P 2,P 0,P 1] := by
  have hq' : P 0≠0 ∨ P 1≠0 ∨ P 2≠0 := by
    by_contra! h
    apply hm
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let x := u 0
  let y := u 1
  let z := u 2
  obtain ⟨r,hr⟩ : ∃ r:F,v r=width v x y z := by
    unfold width
    rcases max_choice (v x) (max (v y) (v z)) with h|h
    · exact ⟨x,h.symm⟩
    · rcases max_choice (v y) (v z) with h'|h'
      · exact ⟨y,(h.trans h').symm⟩
      · exact ⟨z,(h.trans h').symm⟩
  have hnn : r≠0 := by
    apply v.pos_iff.mp
    rw [hr]
    exact (v.pos_iff.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hn))).trans_le
      (le_max_left _ _)
  have hp' : klein (x/r) (y/r) (z/r)=0 := by
    change klein x y z=0 at hp
    unfold klein at hp ⊢
    field_simp
    linear_combination hp
  have hn' : x/r*(y/r)*(z/r)≠0 := by
    rw [show x/r*(y/r)*(z/r)=x*y*z/r^3 by field_simp]
    exact div_ne_zero hn (pow_ne_zero _ hnn)
  have hw : width v (x/r) (y/r) (z/r)=1 := by
    have hl (p q : Γ) : max (p/v r) (q/v r)=max p q/v r := by
      rcases le_total p q with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h zero_le)]
      · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h zero_le)]
    rw [width,v.map_div,v.map_div,v.map_div,hl,hl,←show v r=max (v x) (max (v y) (v z)) from hr]
    exact div_self (v.ne_zero_iff.mpr hnn)
  have H := normalized ι hv hp' hn' hw hq hq'
  have he : X (x/r) (y/r) (z/r)=X x y z ∧ Y (x/r) (y/r) (z/r)=Y x y z := by
    change x*y*z≠0 at hn
    rw [(affine hn').1,(affine hn').2,(affine hn).1,(affine hn).2,
      div_div_div_cancel_right₀ hnn,div_div_div_cancel_right₀ hnn,div_div_div_cancel_right₀ hnn]
    exact ⟨rfl,rfl⟩
  rw [Sweep,he.1,he.2,raise_minor,raise_minor,raise_minor,hr,
    minor_cycle ι v x y z (P 2) (P 0) (P 1),←minor_cycle ι v z x y (P 0) (P 1) (P 2)] at H
  rw [mul_assoc,mul_comm (KDist v ι u ![P 1,P 2,P 0]),←mul_assoc]
  exact H

end FctCubeSeven.KleinDiv.Fibre

/-!
Principal line relations on the elliptic quotient. For integral
points we evaluate Mathlib's exact coordinate ideal identities.
They include tangency, vertical pairs and flexes without a choice
of uniformizer or a restriction on the order of contact.
-/

noncomputable section
namespace FctCubeSeven.KleinDiv.Fibre

open WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
open Polynomial
open Cyclic

variable {F k Γ : Type} [Field k] [Field F] [LinearOrderedCommGroupWithZero Γ]

section
variable {R : Type} [CommRing R] (v : Valuation F Γ) (e : R →+* F)

private def Reaches (I : Ideal R) (r : Γ) : Prop :=
  (∀ a ∈ I, v (e a) ≤ r) ∧ ∃ a ∈ I, v (e a)=r

variable {v e} {I J : Ideal R} {r u : Γ}

private theorem Reaches.mul (h : Reaches v e I r) (h' : Reaches v e J u) :
    Reaches v e (I*J) (r*u) := by
  constructor
  · intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [map_mul,v.map_mul]
      exact mul_le_mul' (h.1 _ ha) (h'.1 _ hb)
    · intro a b ha hb
      rw [map_add]
      exact v.map_add_le ha hb
  · obtain ⟨a,ha,ea⟩ := h.2
    obtain ⟨b,hb,eb⟩ := h'.2
    exact ⟨a*b,Ideal.mul_mem_mul ha hb,by rw [map_mul,v.map_mul,ea,eb]⟩

private theorem Reaches.unique (h : Reaches v e I r) (h' : Reaches v e J u)
    (he : I=J) : r=u := by
  subst J
  obtain ⟨a,ha,ea⟩ := h.2
  obtain ⟨b,hb,eb⟩ := h'.2
  exact le_antisymm (ea.ge.trans (h'.1 a ha)) (eb.ge.trans (h.1 b hb))

private theorem reaches_single (he : ∀ a, v (e a)≤1) (a : R) :
    Reaches v e (Ideal.span {a}) (v (e a)) := by
  refine ⟨?_,a,Ideal.subset_span rfl,rfl⟩
  intro z hz
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_mul,v.map_mul]
  exact mul_le_of_le_one_right zero_le (he b)

private theorem reaches_pair (he : ∀ a, v (e a)≤1) (a b : R) :
    Reaches v e (Ideal.span {a,b}) (max (v (e a)) (v (e b))) := by
  constructor
  · intro z hz
    obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [map_add,map_mul,map_mul]
    apply v.map_add_le
    · rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le (he c)).trans (le_max_left _ _)
    · rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le (he d)).trans (le_max_right _ _)
  · rcases max_choice (v (e a)) (v (e b)) with h|h
    · exact ⟨a,Ideal.subset_span (by simp),h.symm⟩
    · exact ⟨b,Ideal.subset_span (by simp),h.symm⟩

private theorem poly_small {x : F} (he : ∀ a, v (e a)≤1) (hx : v x≤1) (p : R[X]) :
    v (eval₂RingHom e x p)≤1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact v.map_add_le hp hq
  | monomial n a =>
    rw [coe_eval₂RingHom,eval₂_monomial,v.map_mul,v.map_pow]
    exact (mul_le_of_le_one_left zero_le (he a)).trans (pow_le_one₀ zero_le hx)
end

variable (ι : k →+* F) {x y : F}

private def evaluate (he : y^2=x^3-35*x-98) : (E k).CoordinateRing →+* F :=
  AdjoinRoot.lift (eval₂RingHom ι x) y (by
    simp only [polynomial,E,eval₂_add,eval₂_pow,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,
      coe_eval₂RingHom]
    simp only [map_neg,map_zero,map_ofNat]
    linear_combination he)

private theorem eval_X (he : y^2=x^3-35*x-98) (a : k) :
    evaluate ι he (XClass (E k) a)=x-ι a := by
  simp [evaluate,XClass,CoordinateRing.mk,coe_eval₂RingHom]

private theorem eval_Y (he : y^2=x^3-35*x-98) (b : k) :
    evaluate ι he (YClass (E k) (C b))=y-ι b := by
  simp [evaluate,YClass,CoordinateRing.mk,coe_eval₂RingHom]

private theorem eval_line (he : y^2=x^3-35*x-98) (a b m : k) :
    evaluate ι he (YClass (E k) (linePolynomial a b m))=
      y-(ι m*(x-ι a)+ι b) := by
  simp [evaluate,YClass,CoordinateRing.mk,coe_eval₂RingHom,linePolynomial]

variable (v : Valuation F Γ)

theorem low (hv : ∀ a : k, a≠0 → v (ι a)=1) (a : k) : v (ι a)≤1 := by
  by_cases h : a=0
  · simp [h]
  · exact (hv a h).le

private theorem evaluate_small (hv : ∀ a : k, a≠0 → v (ι a)=1)
    (he : y^2=x^3-35*x-98) (hx : v x≤1) (hy : v y≤1)
    (p : (E k).CoordinateRing) : v (evaluate ι he p)≤1 := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective p
  rw [evaluate,AdjoinRoot.lift_mk]
  exact poly_small (poly_small (low ι v hv) hx) hy p

private theorem vertical (hv : ∀ a : k, a≠0 → v (ι a)=1)
    (he : y^2=x^3-35*x-98) (hx : v x≤1) (hy : v y≤1)
    {a b : k} (ha : (E k).Nonsingular a b) :
    max (v (x-ι a)) (v (y-ι ((E k).negY a b))) * max (v (x-ι a)) (v (y-ι b)) =
      v (x-ι a) := by
  have h := evaluate_small ι v hv he hx hy
  have e := Reaches.unique ((reaches_pair h _ _).mul (reaches_pair h _ _))
    (reaches_single h _) (XYIdeal_neg_mul ha)
  simpa only [eval_X,eval_Y] using e

variable [DecidableEq k]

private theorem secant (hv : ∀ a : k, a≠0 → v (ι a)=1)
    (he : y^2=x^3-35*x-98) (hx : v x≤1) (hy : v y≤1)
    {a b c d : k} (ha : (E k).Nonsingular a b) (hc : (E k).Nonsingular c d)
    (hne : ¬(a=c ∧ b=(E k).negY c d)) :
    let m := (E k).slope a c b d
    let A := (E k).addX a c m
    let B := (E k).addY a c b m
    v (x-ι A) * (max (v (x-ι a)) (v (y-ι b)) * max (v (x-ι c)) (v (y-ι d))) =
      v (y-(ι m*(x-ι a)+ι b)) * max (v (x-ι A)) (v (y-ι B)) := by
  have h := evaluate_small ι v hv he hx hy
  have e := Reaches.unique ((reaches_single h _).mul
      ((reaches_pair h _ _).mul (reaches_pair h _ _)))
    ((reaches_single h _).mul (reaches_pair h _ _)) (XYIdeal_mul_XYIdeal ha.1 hc.1 hne)
  simpa only [eval_X,eval_Y,eval_line] using e

def chord (x y : F) : (E k).Point → (E k).Point → F
  | .some a b _, .some c d _ =>
    if a=c ∧ b=(E k).negY c d then x-ι a
    else
      let m := (E k).slope a c b d
      (y-(ι m*(x-ι a)+ι b)) / (x-ι ((E k).addX a c m))
  | _,_ => 1

omit [DecidableEq k] in
theorem sizes (he : y^2=x^3-35*x-98) :
    (v x≤1 → v y≤1) ∧ (1<v x → v y^2=v x^3 ∧ v x<v y) := by
  have h35 : v 35≤1 := by
    have h := v.map_one.le
    have h' : ∀ n:ℕ, v (n:F)≤1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih h
    simpa only [Nat.cast_ofNat] using h' 35
  have h98 : v 98≤1 := by
    have h' : ∀ n:ℕ, v (n:F)≤1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih v.map_one.le
    simpa only [Nat.cast_ofNat] using h' 98
  constructor
  · intro hx
    apply (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp
    rw [one_pow,←v.map_pow,he]
    exact v.map_sub_le (v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
      (by rw [v.map_mul];exact (mul_le_of_le_one_left zero_le h35).trans hx)) h98
  · intro hx
    have h3 : v x < v (x^3) := by
      rw [v.map_pow]
      exact by simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1<3 by decide)
    have hh : v (35*x) < v (x^3) := by
      rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le h35).trans_lt h3
    have hi : v (x^3-35*x)=v (x^3) := v.map_sub_eq_of_lt_left hh
    have hy : v y^2=v x^3 := by
      rw [←v.map_pow,he,v.map_sub_eq_of_lt_left
        (h98.trans_lt ((hx.trans h3).trans_eq hi.symm)),hi,v.map_pow]
    refine ⟨hy,?_⟩
    apply (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp
    rw [hy]
    exact pow_lt_pow_right₀ hx (by decide)

omit [DecidableEq k] in
theorem edist_ne (he : y^2=x^3-35*x-98) (hn : ∀ a:k, x≠ι a) (P : (E k).Point) :
    EDist v ι x y P≠0 := by
  cases P with
  | zero =>
    rw [EDist]
    split
    · exact one_ne_zero
    · rename_i h
      have h₀ := zero_lt_one.trans (lt_of_not_ge h)
      exact div_ne_zero h₀.ne' (h₀.trans ((sizes v he).2 (lt_of_not_ge h)).2).ne'
  | some a b h =>
    rw [EDist]
    split
    · exact (((v.pos_iff).mpr (sub_ne_zero.mpr (hn a))).trans_le (le_max_left _ _)).ne'
    · exact one_ne_zero

private theorem ordinary (hv : ∀ a : k, a≠0 → v (ι a)=1)
    (he : y^2=x^3-35*x-98) (hn : ∀ a:k, x≠ι a) (hx : v x≤1)
    {a b c d : k} (ha : (E k).Nonsingular a b) (hc : (E k).Nonsingular c d) :
    let P := Point.some _ _ ha
    let Q := Point.some _ _ hc
    v (chord ι x y P Q) = EDist v ι x y P * EDist v ι x y Q /
      (EDist v ι x y (P+Q) * EDist v ι x y 0) := by
  have hy := (sizes v he).1 hx
  dsimp only
  by_cases hj : a=c ∧ b=(E k).negY c d
  · rw [chord,ite_eq_left hj,Point.add_of_Y_eq hj.1 hj.2]
    simp only [EDist,ite_eq_left hx,one_mul,div_one]
    rw [hj.2,hj.1,vertical ι v hv he hx hy hc]
  · rw [chord,ite_eq_right hj,Point.add_some hj]
    simp only [EDist,ite_eq_left hx,mul_one,v.map_div]
    let m := (E k).slope a c b d
    let A := (E k).addX a c m
    let B := (E k).addY a c b m
    have h1 : v (x-ι A)≠0 := v.ne_zero_iff.mpr (sub_ne_zero.mpr (hn A))
    have h2 : max (v (x-ι A)) (v (y-ι B))≠0 :=
      ((lt_of_le_of_ne zero_le (Ne.symm h1)).trans_le (le_max_left _ _)).ne'
    rw [div_eq_div_iff h1 h2]
    exact (secant ι v hv he hx hy ha hc hj).symm.trans (mul_comm _ _)

private theorem pole (hv : ∀ a : k, a≠0 → v (ι a)=1)
    (he : y^2=x^3-35*x-98) (hx : 1<v x)
    {a b c d : k} (ha : (E k).Nonsingular a b) (hc : (E k).Nonsingular c d) :
    let P := Point.some _ _ ha
    let Q := Point.some _ _ hc
    v (chord ι x y P Q) = EDist v ι x y P * EDist v ι x y Q /
      (EDist v ι x y (P+Q) * EDist v ι x y 0) := by
  obtain ⟨hy,hxy⟩ := (sizes v he).2 hx
  have hx' (u:k) : v (x-ι u)=v x := v.map_sub_eq_of_lt_left ((low ι v hv u).trans_lt hx)
  have hn := (zero_lt_one.trans hx).ne'
  dsimp only
  by_cases hj : a=c ∧ b=(E k).negY c d
  · rw [chord,ite_eq_left hj,Point.add_of_Y_eq hj.1 hj.2]
    simp only [EDist,ite_eq_right hx.not_ge,hx',one_mul]
    rw [←sq,div_pow,one_div,inv_div,hy,pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  · rw [chord,ite_eq_right hj,Point.add_some hj]
    let m := (E k).slope a c b d
    have hh : v (ι m*(x-ι a)+ι b)<v y := by
      apply v.map_add_lt
      · rw [v.map_mul,hx']
        exact (mul_le_of_le_one_left zero_le (low ι v hv m)).trans_lt hxy
      · exact (low ι v hv b).trans_lt (hx.trans hxy)
    dsimp only [m] at hh
    simp only [EDist,ite_eq_right hx.not_ge,one_mul,v.map_div,hx',
      v.map_sub_eq_of_lt_left hh,one_div,inv_div]

theorem chord_div (v : Valuation F Γ) (ι : k →+* F)
    (hv : ∀ a : k, a≠0 → v (ι a)=1)
    {x y : F} (he : y^2=x^3-35*x-98) (hn : ∀ a:k, x≠ι a) (P Q : (E k).Point) :
    v (chord ι x y P Q) = EDist v ι x y P * EDist v ι x y Q /
      (EDist v ι x y (P+Q) * EDist v ι x y 0) := by
  cases P with
  | zero =>
    have h : chord ι x y 0 Q=1 := by cases Q <;> rfl
    rw [←Point.zero_def,h,v.map_one,zero_add,mul_comm,
      div_self (mul_ne_zero (edist_ne ι v he hn Q) (edist_ne ι v he hn 0))]
  | some a b ha =>
    cases Q with
    | zero =>
      rw [←Point.zero_def,add_zero,div_self (mul_ne_zero (edist_ne ι v he hn _)
        (edist_ne ι v he hn 0))]
      exact v.map_one
    | some c d hc =>
      rcases le_or_gt (v x) 1 with h|h
      · exact ordinary ι v hv he hn h ha hc
      · exact pole ι v hv he h ha hc

theorem chord_ne (ι : k →+* F) {x y : F} (he : y^2=x^3-35*x-98)
    (hn : ∀ a:k, x≠ι a) (P Q : (E k).Point) : chord ι x y P Q≠0 := by
  classical
  let w : Valuation F (WithZero (Multiplicative ℤ)) := 1
  have hw (a:k) (ha:a≠0) : w (ι a)=1 :=
    Valuation.one_apply_of_ne_zero ((map_ne_zero_iff ι ι.injective).mpr ha)
  apply w.ne_zero_iff.mp
  rw [chord_div w ι hw he hn]
  exact div_ne_zero (mul_ne_zero (edist_ne ι w he hn _) (edist_ne ι w he hn _))
    (mul_ne_zero (edist_ne ι w he hn _) (edist_ne ι w he hn _))

end FctCubeSeven.KleinDiv.Fibre

/-!
Transport of the homogeneous distance under constant invertible
matrices. This allows a cyclic orbit norm to be computed on the
target fibre, including repeated points at ramification.
-/
namespace FctCubeSeven.KleinDiv.Fibre

open Matrix
variable {F k Γ : Type} [Field F] [Field k] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ) (ι : k →+* F)

private def wd (u : Fin 3 → F) := width v (u 0) (u 1) (u 2)
private def area (u : Fin 3 → F) (P : Fin 3 → k) :=
  max (v (u 0*ι (P 1)-u 1*ι (P 0))) (max (v (u 1*ι (P 2)-u 2*ι (P 1)))
    (v (u 2*ι (P 0)-u 0*ι (P 2))))

private theorem wd_one (u : Fin 3 → F) (a : Fin 3) : v (u a) ≤ wd v u := by
  fin_cases a
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem minor_bound (u : Fin 3 → F) (P : Fin 3 → k) (a b : Fin 3) :
    v (u a * ι (P b) - u b * ι (P a)) ≤ area v ι u P := by
  have h01 : v (u 0*ι (P 1)-u 1*ι (P 0)) ≤ area v ι u P := le_max_left _ _
  have h12 : v (u 1*ι (P 2)-u 2*ι (P 1)) ≤ area v ι u P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h20 : v (u 2*ι (P 0)-u 0*ι (P 2)) ≤ area v ι u P :=
    (le_max_right _ _).trans (le_max_right _ _)
  fin_cases a <;> fin_cases b
  all_goals first | exact h01 | exact h12 | exact h20 |
    rw [sub_self,v.map_zero]; exact zero_le |
    rw [← neg_sub,v.map_neg]; first | exact h01 | exact h12 | exact h20

variable (hv : ∀ a : k, a ≠ 0 → v (ι a)=1)
include hv

private theorem low_scalar (c : k) : v (ι c) ≤ 1 := by
  rcases eq_or_ne c 0 with h|h
  · rw [h,map_zero,v.map_zero]; exact zero_le
  exact (hv _ h).le

private theorem width_le (A : Matrix (Fin 3) (Fin 3) k) (u : Fin 3 → F) :
    wd v (A.map ι *ᵥ u) ≤ wd v u := by
  have h (i : Fin 3) : v ((A.map ι *ᵥ u) i) ≤ wd v u := by
    unfold mulVec dotProduct
    apply v.map_sum_le
    intro j _
    change v (ι (A i j) * u j) ≤ wd v u
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le (low_scalar v ι hv _)).trans (wd_one v u j)
  exact max_le (h 0) (max_le (h 1) (h 2))

private theorem area_le (A : Matrix (Fin 3) (Fin 3) k) (u : Fin 3 → F) (P : Fin 3 → k) :
    area v ι (A.map ι *ᵥ u) (A *ᵥ P) ≤ area v ι u P := by
  have h (i j : Fin 3) : v ((A.map ι *ᵥ u) i * ι ((A *ᵥ P) j) -
      (A.map ι *ᵥ u) j * ι ((A *ᵥ P) i)) ≤ area v ι u P := by
    rw [mul_comm ((A.map ι *ᵥ u) j)]
    simp only [mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply v.map_sum_le
    intro a _
    apply v.map_sum_le
    intro b _
    rw [show ι (A i a) * u a * (ι (A j b) * ι (P b)) -
      ι (A i a) * ι (P a) * (ι (A j b) * u b) =
      ι (A i a * A j b) * (u a * ι (P b) - u b * ι (P a)) by rw [map_mul]; ring,
      v.map_mul]
    exact (mul_le_of_le_one_left zero_le (low_scalar v ι hv _)).trans (minor_bound v ι u P a b)
  exact max_le (h 0 1) (max_le (h 1 2) (h 2 0))

theorem distance_le (u : Fin 3 → F) (P : Fin 3 → k) : KDist v ι u P ≤ 1 := by
  have h (a b : Fin 3) : v (u a * ι (P b) - u b * ι (P a)) ≤ wd v u := by
    apply v.map_sub_le
    · rw [v.map_mul]
      exact (mul_le_of_le_one_right zero_le (low_scalar v ι hv _)).trans (wd_one v u a)
    rw [v.map_mul]
    exact (mul_le_of_le_one_right zero_le (low_scalar v ι hv _)).trans (wd_one v u b)
  change area v ι u P / wd v u ≤ 1
  rcases eq_or_ne (wd v u) 0 with he|he
  · rw [he,div_zero]; exact zero_le
  exact (div_le_one₀ (pos_of_ne_zero he)).mpr (max_le (h 0 1) (max_le (h 1 2) (h 2 0)))

theorem distance_move (A B : Matrix (Fin 3) (Fin 3) k) (h : B*A=1)
    (u : Fin 3 → F) (P : Fin 3 → k) :
    KDist v ι (A.map ι *ᵥ u) (A *ᵥ P) = KDist v ι u P := by
  have hu : B.map ι *ᵥ (A.map ι *ᵥ u) = u := by
    rw [mulVec_mulVec,← Matrix.map_mul,h,Matrix.map_one _ (map_zero ι) (map_one ι),one_mulVec]
  have hp : B *ᵥ (A *ᵥ P) = P := by rw [mulVec_mulVec,h,one_mulVec]
  have he := area_le v ι hv B (A.map ι *ᵥ u) (A *ᵥ P)
  have hw := width_le v ι hv B (A.map ι *ᵥ u)
  rw [hu,hp] at he
  rw [hu] at hw
  exact congrArg₂ (· / ·) (le_antisymm (area_le v ι hv A u P) he)
    (le_antisymm (width_le v ι hv A u) hw)

theorem distance_pull (A B : Matrix (Fin 3) (Fin 3) k) (h : B*A=1) (h' : A*B=1)
    (u : Fin 3 → F) (P : Fin 3 → k) :
    KDist v ι (A.map ι *ᵥ u) P = KDist v ι u (B *ᵥ P) := by
  have he := distance_move v ι hv A B h u (B *ᵥ P)
  rwa [mulVec_mulVec P,h',one_mulVec] at he

end FctCubeSeven.KleinDiv.Fibre

/-!
Transport a line relation through an arbitrary Klein automorphism
and the cyclic order three quotient. The unramified and ramified
cases use the same nine factors. All calculations are multiplicative.
-/

namespace FctCubeSeven.Cyclic.Norm

open Matrix Family KleinDiv KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {k L Γ : Type} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
  {ι : k →+* L} {A B : Mat k}

structure Transport (ι : k →+* L) (A B : Mat k) : Prop where
  ab : A * B = 1
  ba : B * A = 1
  target : ∀ P : Vec k, Clean P → Clean (A *ᵥ P)
  source : ∀ u : Vec L, Clean u → Clean (B.map ι *ᵥ u)

theorem rot_ne {P : Vec k} (h : P≠0) : rot P≠0 := by
  intro h'
  apply h
  rw [← rot3 P,h']
  exact funext (fun i => by fin_cases i <;> rfl)

theorem Transport.target_ne (h : Transport ι A B) {P : Vec k} (hn : P≠0) : A *ᵥ P ≠ 0 := by
  intro he
  apply hn
  rw [← one_mulVec P,← h.ba,← mulVec_mulVec,he,mulVec_zero]

theorem Transport.maps (h : Transport ι A B) {u : Vec L} (hn : Moves ι u) :
    Moves ι (B.map ι *ᵥ u) := hn.act h.ab

variable (v : Valuation L Γ)

theorem turn (ι : k →+* L) (u : Vec L) (P : Vec k) :
    KDist v ι (rot u) P = KDist v ι u (rot (rot P)) := by
  have he (Q : Vec k) : KDist v ι (rot u) (rot Q)=KDist v ι u Q := by
    simp [KDist,rot,width,max_comm,max_left_comm]
  have hx := he (rot (rot P))
  rwa [rot3] at hx

variable [CharZero k] [CharZero L]

def outputs (A : Mat k) (P : Vec k) : List (E k).Point :=
  [value (A *ᵥ P),value (A *ᵥ rot P),value (A *ᵥ rot (rot P))]

def nearE (v : Valuation L Γ) (ι : k →+* L) (u : Vec L) :=
  EDist v ι (xc u) (yc u)

def pulled (v : Valuation L Γ) (ι : k →+* L) (B : Mat k)
    (u : Vec L) (p : (E k).Point) := nearE v ι (B.map ι *ᵥ u) p

variable (hv : ∀ a : k, a ≠ 0 → v (ι a)=1)
include hv

theorem move_one (h : Transport ι A B) {u : Vec L} (hu : Clean u) (hn : Moves ι u)
    {P : Vec k} (hp : Clean P) (hP : P≠0) :
    orbitProd (fun w => KDist v ι (B.map ι *ᵥ w) P) u =
      nearE v ι u (value (A *ᵥ P)) := by
  rw [nearE,value_eq (h.target P hp)]
  have he := fibre v ι hv u (A *ᵥ P) hu (hn.finite hu) (h.target P hp) (h.target_ne hP)
  apply Eq.trans _ he.symm
  simp only [orbitProd,distance_pull v ι hv B A h.ab h.ba,turn,rot3]
  change _ * KDist v ι u (rot (rot (A *ᵥ P))) * KDist v ι u (rot (A *ᵥ P)) =
    _ * KDist v ι u (rot (A *ᵥ P)) * KDist v ι u (rot (rot (A *ᵥ P)))
  ac_rfl

theorem move_sum (h : Transport ι A B) {u : Vec L} (hu : Clean u) (hn : Moves ι u)
    {P : Vec k} (hp : Clean P) (hP : P≠0) :
    orbitProd (fun w => pulled v ι B w (value P)) u =
      ((outputs A P).map (nearE v ι u)).prod := by
  have he {w : Vec L} (hw : Clean w) (hm : Moves ι w) :
      pulled v ι B w (value P) =
        KDist v ι (B.map ι *ᵥ w) P * KDist v ι (B.map ι *ᵥ w) (rot P) *
          KDist v ι (B.map ι *ᵥ w) (rot (rot P)) := by
    rw [pulled,nearE,value_eq hp]
    exact fibre v ι hv _ P (h.source w hw) ((h.maps hm).finite (h.source w hw)) hp hP
  simp only [outputs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [← move_one v hv h hu hn hp hP,← move_one v hv h hu hn (clean_rot hp) (rot_ne hP),
    ← move_one v hv h hu hn (clean_rot (clean_rot hp)) (rot_ne (rot_ne hP))]
  simp only [orbitProd,he hu hn,he (clean_rot hu) hn.rotate,he (clean_rot (clean_rot hu)) hn.rotate.rotate]
  ac_rfl

def pullLine (ι : k →+* L) (B : Mat k) (p q : (E k).Point) (u : Vec L) :=
  chord ι (xc (B.map ι *ᵥ u)) (yc (B.map ι *ᵥ u)) p q

variable [IsAlgClosed k]

omit hv in
theorem norm_ne (h : Transport ι A B) {u : Vec L} (hu : Clean u) (hn : Moves ι u)
    (p q : (E k).Point) :
    orbitProd (pullLine ι B p q) u ≠ 0 := by
  have hx {w : Vec L} (hw : Clean w) (hm : Moves ι w) : pullLine ι B p q w ≠ 0 :=
    chord_ne ι (equation (h.source w hw) ((h.maps hm).finite (h.source w hw)))
      ((h.maps hm).outside (h.source w hw)) p q
  exact mul_ne_zero (mul_ne_zero (hx hu hn) (hx (clean_rot hu) hn.rotate))
    (hx (clean_rot (clean_rot hu)) hn.rotate.rotate)

theorem norm_line (h : Transport ι A B) {u : Vec L} (hu : Clean u) (hn : Moves ι u)
    (p q : (E k).Point) :
    v (orbitProd (pullLine ι B p q) u) *
      (orbitProd (fun w => pulled v ι B w (p+q)) u * orbitProd (fun w => pulled v ι B w 0) u) =
    orbitProd (fun w => pulled v ι B w p) u * orbitProd (fun w => pulled v ι B w q) u := by
  have he {w : Vec L} (hw : Clean w) (hm : Moves ι w) :
      v (pullLine ι B p q w) * (pulled v ι B w (p+q) * pulled v ι B w 0) =
        pulled v ι B w p * pulled v ι B w q := by
    have hj := h.source w hw
    have hE := equation hj ((h.maps hm).finite hj)
    have hN := (h.maps hm).outside hj
    exact (eq_div_iff (mul_ne_zero (edist_ne ι v hE hN (p+q))
      (edist_ne ι v hE hN 0))).mp (chord_div v ι hv hE hN p q)
  simp only [orbitProd,v.map_mul]
  apply Eq.trans _ (Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (he hu hn) (he (clean_rot hu) hn.rotate))
    (he (clean_rot (clean_rot hu)) hn.rotate.rotate)) _)
  · ac_rfl
  · ac_rfl

end
end FctCubeSeven.Cyclic.Norm

/-!
The degree zero principal divisors on the elliptic quotient have
zero group sum. We test on all valuation rings in an arbitrary
extension of its function field, with the affine coordinates bounded.
This form allows the cubic orbit norm without a general Picard scheme.
-/

namespace FctCubeSeven.Cyclic.AffineRing
open WeierstrassCurve WeierstrassCurve.Affine KleinDiv.Fibre
open scoped Classical
noncomputable section

section
variable {k F L : Type} [Field k] [Field F] [Field L]
  (i : k →+* F) (j : F →+* L)

theorem chord_map (x y : F) (P Q : (E k).Point) :
    j (chord i x y P Q) = chord (j.comp i) (j x) (j y) P Q := by
  cases P <;> cases Q <;> simp only [chord,map_one]
  split <;> simp only [map_sub,map_mul,map_add,map_div₀,RingHom.comp_apply]
end

section
variable (k L : Type) [Field k] [Field L] [Algebra (Fr k) L]

def scalar : k →+* L := (toL (Fr k) L).comp (algebraMap k (R k))
def gx : L := toL (Fr k) L (xx k)
def gy : L := toL (Fr k) L (yy k)

theorem generic_equation : gy k L ^ 2 = gx k L ^ 3 - 35 * gx k L - 98 := by
  simpa only [gx,gy,map_pow,map_sub,map_mul,map_ofNat] using
    congrArg (toL (Fr k) L) (coordinates (k := k))

theorem outside (a : k) : gx k L ≠ scalar k L a := by
  apply sub_ne_zero.mp
  change toL (Fr k) L (xx k) - toL (Fr k) L (algebraMap k (R k) a) ≠ 0
  rw [← map_sub,x_sub]
  have hi : Function.Injective (toL (Fr k) L : R k →+* L) := by
    intro x y h
    exact IsFractionRing.injective (R k) (Fr k) ((algebraMap (Fr k) L).injective h)
  exact (map_ne_zero_iff _ hi).mpr (CoordinateRing.XClass_ne_zero _)

abbrev Place := {V : ValuationSubring L // ∀ a : R k, V.valuation (toL (Fr k) L a) ≤ 1}
end

section
variable {k L : Type} [Field k] [Field L] [Algebra (Fr k) L]
  (V : Place k L)

theorem scalar_unit (a : k) (ha : a ≠ 0) : V.1.valuation (scalar k L a) = 1 := by
  have h (b : k) : V.1.valuation (scalar k L b) ≤ 1 := V.2 (algebraMap k (R k) b)
  refine le_antisymm (h a) ?_
  have ht := mul_le_of_le_one_right (a := V.1.valuation (scalar k L a)) zero_le (h a⁻¹)
  rwa [← map_mul,← map_mul,mul_inv_cancel₀ ha,map_one,map_one] at ht

def distE : (E k).Point → V.1.ValueGroup :=
  EDist V.1.valuation (scalar k L) (gx k L) (gy k L)

theorem dist_zero : distE V 0 = 1 := by
  change (if V.1.valuation (gx k L) ≤ 1 then 1 else _) = 1
  exact ite_eq_left (V.2 (xx k))

theorem dist_ne (P : (E k).Point) : distE V P ≠ 0 :=
  edist_ne _ _ (generic_equation k L) (outside k L) P

theorem dist_some {a b : k} (h : (E k).Nonsingular a b) :
    distE V (Point.some a b h) =
      max (V.1.valuation (toL (Fr k) L (CoordinateRing.XClass (E k) a)))
        (V.1.valuation (toL (Fr k) L (CoordinateRing.YClass (E k) (Polynomial.C b)))) := by
  have hX : V.1.valuation (gx k L) ≤ 1 := V.2 (xx k)
  rw [distE,KleinDiv.Fibre.EDist,ite_eq_left hX,← x_sub,← y_sub,map_sub (toL (Fr k) L),map_sub (toL (Fr k) L)]
  rfl

def lineE (P Q : (E k).Point) : Fr k :=
  chord ((algebraMap (R k) (Fr k)).comp (algebraMap k (R k)))
    (algebraMap (R k) (Fr k) (xx k)) (algebraMap (R k) (Fr k) (yy k)) P Q

theorem line_base (P Q : (E k).Point) :
    algebraMap (Fr k) L (lineE P Q) =
      chord (scalar k L) (gx k L) (gy k L) P Q := by
  rw [lineE,chord_map]
  rfl

theorem line_ne (P Q : (E k).Point) : lineE P Q ≠ 0 := by
  intro hn
  have h := line_base (L := Fr k) P Q
  rw [hn,map_zero] at h
  exact chord_ne _ (generic_equation k (Fr k)) (outside k (Fr k)) P Q h.symm

def measure (a : Fr k) := V.1.valuation (algebraMap (Fr k) L a)

theorem measure_mul (a b : Fr k) : measure V (a*b) = measure V a * measure V b := by
  rw [measure,map_mul,map_mul]
  rfl

theorem measure_div (a b : Fr k) : measure V (a/b) = measure V a / measure V b := by
  rw [measure,map_div₀,map_div₀]
  rfl

theorem measure_ne {a : Fr k} (ha : a ≠ 0) : measure V a ≠ 0 :=
  V.1.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr ha)

theorem line_relation (P Q : (E k).Point) :
    measure V (lineE P Q) * distE V (P+Q) = distE V P * distE V Q := by
  have h := chord_div V.1.valuation (scalar k L) (scalar_unit V)
    (generic_equation k L) (outside k L) P Q
  rw [← line_base] at h
  change measure V (lineE P Q) = distE V P * distE V Q /
      (distE V (P+Q) * distE V 0) at h
  rw [dist_zero,mul_one] at h
  exact (eq_div_iff (dist_ne V _)).mp h

def collect : List (E k).Point → Fr k
  | [] => 1
  | P::l => collect l * lineE P l.sum

theorem collect_ne (l : List (E k).Point) : collect l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons P l ih => exact mul_ne_zero ih (line_ne P l.sum)

theorem collect_spec (l : List (E k).Point) :
    measure V (collect l) * distE V l.sum = (l.map (distE V)).prod := by
  induction l with
  | nil => simp only [collect,List.sum_nil,dist_zero,measure,map_one,mul_one,
      List.map_nil,List.prod_nil]
  | cons P l ih =>
    rw [collect,List.sum_cons,List.map_cons,List.prod_cons,measure_mul,
      mul_assoc,line_relation,← ih]
    ac_rfl

variable [CharZero k] [IsAlgClosed k]

theorem principal {z : Fr k} (hz : z ≠ 0) (P : (E k).Point)
    (h : ∀ V : Place k L, measure V z = distE V P) : P = 0 := by
  cases P with
  | zero => rfl
  | some a b hn =>
    apply False.elim
    apply exclude_one (L := L) hn hz
    intro W hw
    exact (h ⟨W,hw⟩).trans (dist_some ⟨W,hw⟩ hn)

theorem sums {z : Fr k} (hz : z ≠ 0) (l m : List (E k).Point)
    (h : ∀ V : Place k L, measure V z * (m.map (distE V)).prod = (l.map (distE V)).prod) :
    l.sum = m.sum := by
  let r := z * collect m / collect l
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hz (collect_ne m)) (collect_ne l)
  have hr' (W : Place k L) : measure W r * distE W m.sum = distE W l.sum := by
    unfold r
    rw [measure_div,measure_mul,div_mul_eq_mul_div,
      div_eq_iff (measure_ne W (collect_ne _)),mul_assoc,collect_spec,h,
      ← collect_spec,mul_comm]
  apply sub_eq_zero.mp
  apply principal (L := L) (mul_ne_zero (line_ne (l.sum - m.sum) m.sum) hr)
  intro W
  rw [measure_mul]
  apply mul_right_cancel₀ (dist_ne W m.sum)
  rw [mul_assoc,hr']
  simpa only [sub_add_cancel] using line_relation W (l.sum - m.sum) m.sum

end
end
end FctCubeSeven.Cyclic.AffineRing

/-!
Coherent evaluation of a homogeneous rational function on the eight
flex triangles in the two descent of Poonen, Schaefer and Stoll.
A word encoding two labels differs from the preferred first
chart by a scalar, a cycle and a diagonal matrix. The product
of the three values is unchanged by each of these operations.
-/
namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k : Type} [Field k]

def axis (k : Type) [Field k] : Vec k := ![1,0,0]

def front : Idx → Word
  | none => []
  | some i => .s :: List.replicate i.val .d

def invariant (f : Vec k → k) := ∀ d : k, d≠0 → ∀ p : Vec k, f (d • p)=f p

def triangle (ζ : k) (f : Vec k → k) (w : Word) :=
  orbitProd (fun p => f ((mat ζ w)⁻¹ *ᵥ p)) (axis k)

def eAt (ζ : k) (f : Vec k → k) (i : Idx) := triangle ζ f (front i)

variable [CharZero k] {ζ j : k} {v : Vec k} {f : Vec k → k}

private theorem first_transport (hz : IsPrimitiveRoot ζ 7) (hf : invariant f)
    (a b : Word) (p q : Vec k) (h : ∃ d : k, d ≠ 0 ∧
      mat ζ a *ᵥ ((mat ζ b)⁻¹ *ᵥ q) = d • p) :
    f ((mat ζ a)⁻¹ *ᵥ p) = f ((mat ζ b)⁻¹ *ᵥ q) := by
  obtain ⟨d,hd,he⟩ := h
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (compatible hz a).unit
  have hv := congrArg (fun p => (mat ζ a)⁻¹ *ᵥ p) he
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,one_mulVec,mulVec_smul] at hv
  rw [hv,hf d hd]

private theorem diagonal_transport (hz : IsPrimitiveRoot ζ 7) (hf : invariant f)
    (b : Word) (p : Vec k) (d : k) (hd : d ≠ 0) (hp : gen ζ .d *ᵥ p=d • p) :
    f ((mat ζ (.d::b))⁻¹ *ᵥ p) = f ((mat ζ b)⁻¹ *ᵥ p) := by
  apply first_transport hz hf
  refine ⟨d,hd,?_⟩
  rw [mat,← mulVec_mulVec,mulVec_mulVec p,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (compatible hz b).unit),one_mulVec,hp]

theorem triangle_shift (hz : IsPrimitiveRoot ζ 7) (hf : invariant f) (b : Word) :
    triangle ζ f (.d::b) = triangle ζ f b := by
  let t := ζ^(1:ZMod 7).val
  have ht : t≠0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have h0 : gen ζ .d *ᵥ axis k=t • axis k := by
    rw [gen,diagonal_vec]
    funext i
    fin_cases i <;> simp [axis,t]
  have h1 : gen ζ .d *ᵥ rot (axis k)=t^2 • rot (axis k) := by
    rw [gen,diagonal_vec]
    funext i
    fin_cases i <;> simp [rot,axis,t]
  have h2 : gen ζ .d *ᵥ rot (rot (axis k))=t^4 • rot (rot (axis k)) := by
    rw [gen,diagonal_vec]
    funext i
    fin_cases i <;> simp [rot,axis,t]
  simp only [triangle,orbitProd]
  rw [diagonal_transport hz hf b _ _ ht h0,
    diagonal_transport hz hf b _ _ (pow_ne_zero _ ht) h1,
    diagonal_transport hz hf b _ _ (pow_ne_zero _ ht) h2]

private theorem triangle_cycle (hz : IsPrimitiveRoot ζ 7) (hf : invariant f) (b : Word) :
    triangle ζ f (.h::b) = triangle ζ f b := by
  have he (p : Vec k) :
      f ((mat ζ (.h::b))⁻¹ *ᵥ rot p) = f ((mat ζ b)⁻¹ *ᵥ p) := by
    apply first_transport hz hf
    refine ⟨1,one_ne_zero,?_⟩
    rw [mat,←mulVec_mulVec,mulVec_mulVec p,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (compatible hz b).unit),one_mulVec,
      gen,cycle_vec,one_smul]
    rfl
  have h0 := he (rot (rot (axis k)))
  rw [rot3] at h0
  simp only [triangle,orbitProd]
  rw [h0,he,he]
  ac_rfl

private theorem triangle_same (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hf : invariant f) (a b : Word) (h : serial a=serial b) :
    triangle ζ f a = triangle ζ f b := by
  obtain ⟨d,hd,he⟩ := mat_eq hz hv a b h
  have hm (p : Vec k) : f ((mat ζ a)⁻¹ *ᵥ p) = f ((mat ζ b)⁻¹ *ᵥ p) := by
    apply first_transport hz hf
    refine ⟨d,hd,?_⟩
    rw [he,smul_mulVec,mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (compatible hz b).unit),one_mulVec]
  simp only [triangle,orbitProd]
  rw [hm,hm,hm]

theorem triangle_align (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hf : invariant f) (a b : Word) (h0 : act a none=act b none)
    (h1 : act a (some 0)=act b (some 0)) : triangle ζ f a=triangle ζ f b := by
  rcases align a b h0 h1 with h|h|h
  · exact triangle_same hz hv hf a b h
  · rw [triangle_same hz hv hf _ _ h,triangle_cycle hz hf]
  have he : triangle ζ f (.k::b) = triangle ζ f (.h::.h::b) := by
    simp only [triangle,mat,gen,mul_assoc]
  rw [triangle_same hz hv hf _ _ h,he]
  rw [triangle_cycle hz hf,triangle_cycle hz hf]

private theorem triangle_code (hz : IsPrimitiveRoot ζ 7) (hf : invariant f)
    (i l : Idx) : triangle ζ f (code i l)=eAt ζ f i := by
  have hc (b : Word) (n : ℕ) :
      triangle ζ f (List.replicate n .d ++ b)=triangle ζ f b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,triangle_shift hz hf,ih]
  cases i <;> cases l
  · rfl
  · rename_i l
    simpa only [Family.code,front,eAt,List.append_nil] using hc [] l.val
  · rfl
  · exact hc _ _

theorem triangle_eq (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hf : invariant f) (a : Word) : triangle ζ f a=eAt ζ f (act a none) := by
  have h : act a none ≠ act a (some 0) := fun e =>
    (by decide : (none : Idx) ≠ some 0) (act_injective a e)
  obtain ⟨h0,h1⟩ := Family.index _ _ h
  rw [← triangle_code hz hf _ (act a (some 0))]
  exact triangle_align hz hv hf _ _ h0.symm h1.symm

end
end FctCubeSeven.Cyclic.Special

/-!
The ordered triangle quotient pairs a flex label with a second
label. The fourth power of the elliptic two-descent coordinate
is their quotient up to the cancelling constant.
-/
namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k]
  {ζ : k} {v : Vec k}

private theorem basic_ratio (ζ : k) (hv : Clean v) (hn : phi6 (v 0) (v 1) (v 2)≠0) :
    torsionX (value v)^4 = 12544 * atLabel ζ v (some 0) / atLabel ζ v none := by
  rw [value_eq hv,atLabel,atLabel,triangleValue,companionValue]
  rw [show (0:ZMod 7).val=0 from rfl,pow_zero,label_one]
  have hs : U (v 0) (v 1) (v 2) ^ 2 =
      v 0*v 1*v 2*Flex.cubic (v 0) (v 1) (v 2) := by
    simpa only [A,U,one_pow,one_mul,label_one] using
      half_label 1 (v 0) (v 1) (v 2) (one_pow _) hv
  by_cases h : v 0*v 1*v 2=0
  · rw [image_infty hv h,Point.zero_def,torsionX,h]
    simp
  rw [image_finite hv h,torsionX,X]
  rw [show (7-4*U (v 0) (v 1) (v 2)/(v 0*v 1*v 2)-7 : k) =
    -4*U (v 0) (v 1) (v 2)/(v 0*v 1*v 2) by ring]
  rw [div_pow,mul_pow,show (4:ℕ)=2*2 from rfl, pow_mul (U _ _ _),hs]
  obtain ⟨⟨h0,h1⟩,h2⟩ := (show (v 0≠0 ∧ v 1≠0) ∧ v 2≠0 by
    simpa only [mul_ne_zero_iff] using h)
  field_simp
  ring

theorem pair_ratio (hζ : IsPrimitiveRoot ζ 7) (hv : Clean v)
    (hn : phi6 (v 0) (v 1) (v 2)≠0) (i l : Idx) (hi : i≠l) :
    torsionX (projection ζ v i l)^4 = 12544 * atLabel ζ v l / atLabel ζ v i := by
  obtain ⟨h0,h1⟩ := Family.index i l hi
  have hm := compatible hζ (code i l)
  have he := basic_ratio ζ (word_ok hζ hv (code i l)) (by rw [hm.six];exact hn)
  rw [hm.perm,hm.perm,h0,h1] at he
  rw [projection,ite_eq_right hi]
  exact he

end
end FctCubeSeven.Cyclic.Special

/-!
Constant recognition and two specializations on a moving
elliptic quotient of a Klein curve. The valuation rings are taken in
the ambient field, so no choice of an extension of a place is needed.
-/
namespace FctCubeSeven.Cyclic.Special
open KleinDiv.Fibre WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] (ι : k →+* L)

def Base (V : ValuationSubring L) := ∀ a : k, a≠0 → V.valuation (ι a)=1

theorem low {V : ValuationSubring L} (hV : Base ι V) (a : k) :
    V.valuation (ι a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [map_zero,map_zero]; exact zero_le
  exact (hV a ha).le

theorem pole [IsAlgClosed k] {z : L} (hz : ∀ a, z ≠ ι a) :
    ∃ V : ValuationSubring L, Base ι V ∧ 1 < V.valuation z := by
  let : Algebra k L := ι.toAlgebra
  let A := (integralClosure k L).toSubring
  have hA : z ∉ A := by
    intro h
    obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
      (⟨z,h⟩ : integralClosure k L)
    exact hz a (congrArg Subtype.val ha).symm
  have : IsIntegrallyClosedIn A L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k L) L)
  obtain ⟨V,hV,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hA
  refine ⟨V,?_,lt_of_not_ge (fun h => hn ((V.valuation_le_one_iff _).mp h))⟩
  have hl (a : k) : V.valuation (ι a) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hV (isIntegral_algebraMap (x := a)))
  intro a ha
  refine le_antisymm (hl a) ?_
  have h := mul_le_of_le_one_right (a := V.valuation (ι a)) zero_le (hl a⁻¹)
  rwa [← map_mul,← map_mul,mul_inv_cancel₀ ha,map_one,map_one] at h

theorem constant [IsAlgClosed k] {z : L}
    (h : ∀ V : ValuationSubring L, Base ι V → V.valuation z ≤ 1) : ∃ a, z=ι a := by
  by_contra! hn
  obtain ⟨V,hV,he⟩ := pole ι hn
  exact he.not_ge (h V hV)

theorem proportional [IsAlgClosed k] {f g : L} (hg : g≠0)
    (h : ∀ V : ValuationSubring L, Base ι V → V.valuation f = V.valuation g) :
    ∃ a, f=ι a*g := by
  have he (V : ValuationSubring L) (hV : Base ι V) : V.valuation (f/g) ≤ 1 := by
    rw [V.valuation.map_div,h V hV,div_self (V.valuation.ne_zero_iff.mpr hg)]
  obtain ⟨a,ha⟩ := constant ι he
  exact ⟨a,(div_eq_iff hg).mp ha⟩

variable {x y : L}

theorem zero_place [IsAlgClosed k] (he : y^2=x^3-35*x-98) (hn : ∀ a, x≠ι a) :
    ∃ V : ValuationSubring L, Base ι V ∧ EDist V.valuation ι x y 0 < 1 := by
  obtain ⟨V,hV,hx⟩ := pole ι hn
  let v := V.valuation
  have h3 : v x < v x ^ 3 := by
    have hm := mul_lt_mul_of_pos_left (one_lt_pow₀ hx (by decide : (2:ℕ)≠0))
      (zero_lt_one.trans hx)
    rwa [mul_one,← pow_succ'] at hm
  have hv35 : v 35 ≤ 1 := by simpa only [map_ofNat] using low ι hV 35
  have hv98 : v 98 ≤ 1 := by simpa only [map_ofNat] using low ι hV 98
  have hsm : v (35*x+98)<v (x^3) := by
    rw [v.map_pow]
    apply v.map_add_lt
    · rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le hv35).trans_lt h3
    exact hv98.trans_lt (hx.trans h3)
  have hy : v y^2=v x^3 := by
    rw [← v.map_pow,he,sub_sub,v.map_sub_eq_of_lt_left hsm,v.map_pow]
  have hxy : v x < v y := by
    by_contra! hl
    have hle : v y^2 ≤ v x^2 := pow_le_pow_left₀ zero_le hl _
    rw [hy,pow_succ] at hle
    have he' := mul_lt_mul_of_pos_left hx (pow_pos (zero_lt_one.trans hx) 2)
    rw [mul_one] at he'
    exact he'.not_ge hle
  refine ⟨V,hV,?_⟩
  rw [Point.zero_def,KleinDiv.Fibre.EDist,ite_eq_right hx.not_ge]
  exact (div_lt_one₀ (zero_lt_one.trans (hx.trans hxy))).mpr hxy

theorem seven_place [CharZero k] [IsAlgClosed k] (he : y^2=x^3-35*x-98)
    (hn : ∀ a, x≠ι a) :
    ∃ V : ValuationSubring L, Base ι V ∧ EDist V.valuation ι x y (T₀ k) < 1 := by
  have hh (a : k) : (x-7)⁻¹ ≠ ι a := by
    intro he'
    apply hn (a⁻¹+7)
    rw [map_add,map_inv₀,map_ofNat,← he',inv_inv,sub_add_cancel]
  obtain ⟨V,hV,hx⟩ := pole ι hh
  let v := V.valuation
  have ht : v (x-7)<1 := by
    rw [V.valuation.map_inv] at hx
    exact (one_lt_inv_iff₀.mp hx).2
  have h7 : v 7 ≤ 1 := by simpa only [map_ofNat] using low ι hV 7
  have h14 : v 14 ≤ 1 := by simpa only [map_ofNat] using low ι hV 14
  have h1 : v x ≤ 1 := by simpa only [sub_add_cancel] using v.map_add_le ht.le h7
  have hy : v y<1 := by
    apply (pow_lt_one_iff_of_nonneg zero_le (by decide : (2:ℕ)≠0)).mp
    rw [← v.map_pow,he,show x^3-35*x-98=(x-7)*(x^2+7*x+14) by ring,v.map_mul]
    apply lt_of_le_of_lt _ ht
    apply mul_le_of_le_one_right zero_le
    apply v.map_add_le _ h14
    apply v.map_add_le
    · rw [v.map_pow]; exact pow_le_one₀ zero_le h1
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le h7).trans h1
  refine ⟨V,hV,?_⟩
  rw [T₀,KleinDiv.Fibre.EDist,ite_eq_left h1,map_ofNat,map_zero,sub_zero]
  exact max_lt ht hy

def ResidueAt (x y : L) (P : (E k).Point) (g : L) (c : k) : Prop :=
  ∀ V : ValuationSubring L, Base ι V → EDist V.valuation ι x y P < 1 →
    V.valuation (g - ι c)<1

variable {ι} {P : (E k).Point} {f g : L} {a b : k}

section
variable {V : ValuationSubring L}
def Near (ι : k →+* L) (V : ValuationSubring L) (x : L) (a : k) : Prop :=
  V.valuation (x-ι a)<1

theorem Near.le (h : Near ι V x a) (hV : Base ι V) : V.valuation x≤1 := by
  simpa only [sub_add_cancel] using
    V.valuation.map_add_le (show V.valuation (x-ι a)<1 from h).le (low ι hV a)

theorem Near.eq_one (h : Near ι V x a) (hV : Base ι V) (ha : a≠0) :
    V.valuation x=1 := by
  have he : V.valuation (x-ι a)<V.valuation (ι a) := by rw [hV a ha]; exact h
  simpa only [sub_add_cancel,hV a ha] using V.valuation.map_add_eq_of_lt_right he

theorem Near.mul (h : Near ι V x a) (g : Near ι V y b) (hV : Base ι V) :
    Near ι V (x*y) (a*b) := by
  unfold Near
  rw [map_mul,show x*y-ι a*ι b=(x-ι a)*y+ι a*(y-ι b) by ring]
  apply V.valuation.map_add_lt
  · rw [V.valuation.map_mul]
    exact (mul_le_of_le_one_right zero_le (g.le hV)).trans_lt h
  rw [V.valuation.map_mul]
  exact (mul_le_of_le_one_left zero_le (low ι hV a)).trans_lt g

theorem Near.inv (h : Near ι V x a) (hV : Base ι V) (ha : a≠0) :
    Near ι V x⁻¹ a⁻¹ := by
  have hx := h.eq_one hV ha
  have hn : x≠0 := V.valuation.ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hi : ι a ≠ 0 := (map_ne_zero ι).mpr ha
  unfold Near
  rw [map_inv₀,show x⁻¹-(ι a)⁻¹= -(x-ι a)/(x*ι a) by field_simp;ring,
    V.valuation.map_div,V.valuation.map_neg,V.valuation.map_mul,hV a ha,hx,one_mul,div_one]
  exact h

theorem Near.sub (h : Near ι V x a) (g : Near ι V y b) :
    Near ι V (x-y) (a-b) := by
  unfold Near
  rw [map_sub ι,show x-y-(ι a-ι b)=x-ι a-(y-ι b) by ring]
  exact V.valuation.map_sub_lt h g

theorem Near.add (h : Near ι V x a) (g : Near ι V y b) :
    Near ι V (x+y) (a+b) := by
  unfold Near
  rw [map_add ι,show x+y-(ι a+ι b)=x-ι a+(y-ι b) by ring]
  exact V.valuation.map_add_lt h g

theorem Near.fixed (ι : k →+* L) (V : ValuationSubring L) (a : k) :
    Near ι V (ι a) a := by
  unfold Near
  rw [sub_self,map_zero]
  exact zero_lt_one


end
theorem ResidueAt.mul (hf : ResidueAt ι x y P f a) (hg : ResidueAt ι x y P g b) :
    ResidueAt ι x y P (f*g) (a*b) := by
  intro V hV he
  exact Near.mul (hf V hV he) (hg V hV he) hV

theorem ResidueAt.inv (hf : ResidueAt ι x y P f a) (ha : a≠0) :
    ResidueAt ι x y P f⁻¹ a⁻¹ := by
  intro V hV he
  exact Near.inv (hf V hV he) hV ha

theorem ResidueAt.fixed (ι : k →+* L) (x y : L) (P : (E k).Point) (a : k) :
    ResidueAt ι x y P (ι a) a := by
  intro V _ _
  exact Near.fixed ι V a

theorem ResidueAt.scalar (h : ResidueAt ι x y P f a) (s : k) :
    ResidueAt ι x y P (ι s*f) (s*a) := by
  intro V hV he
  rw [map_mul,← mul_sub,V.valuation.map_mul]
  exact (mul_le_of_le_one_left zero_le (low ι hV s)).trans_lt (h V hV he)

theorem ResidueAt.unique (hf : ResidueAt ι x y P f a) (hg : ResidueAt ι x y P f b)
    (h : ∃ V : ValuationSubring L, Base ι V ∧ EDist V.valuation ι x y P < 1) : a=b := by
  obtain ⟨V,hV,he⟩ := h
  have hlt := V.valuation.map_sub_lt (hg V hV he) (hf V hV he)
  rw [show f-ι b-(f-ι a)=ι (a-b) by rw [map_sub];ring] at hlt
  by_contra hn
  exact hlt.ne (hV _ (sub_ne_zero.mpr hn))

theorem ratio [CharZero k] [IsAlgClosed k] (he : y^2=x^3-35*x-98)
    (hn : ∀ a, x≠ι a) (hg : g ≠ 0)
    (h : ∀ V : ValuationSubring L, Base ι V → V.valuation f = V.valuation g)
    {c d : k} (hf0 : ResidueAt ι x y 0 f a) (hfT : ResidueAt ι x y (T₀ k) f b)
    (hg0 : ResidueAt ι x y 0 g c) (hgT : ResidueAt ι x y (T₀ k) g d) :
    b*c=a*d := by
  obtain ⟨s,rfl⟩ := proportional ι hg h
  have h₀ := hf0.unique (hg0.scalar s) (zero_place ι he hn)
  have h₁ := hfT.unique (hgT.scalar s) (seven_place ι he hn)
  rw [h₀,h₁]
  ring

end
end FctCubeSeven.Cyclic.Special

/-!
Torsion specialization of the explicit chords. The tangent ratio
gives the character of the residual point with no translated
rational function on the elliptic curve. The use of the radical
comes from the cyclic cubic model of the Klein quartic.
-/

noncomputable section
namespace FctCubeSeven.KleinDiv.Fibre

open WeierstrassCurve WeierstrassCurve.Affine Cyclic Polynomial

variable {k F Γ : Type} [Field k] [DecidableEq k] [Field F]
  [LinearOrderedCommGroupWithZero Γ]

def signedSum {α : Type} [AddCommGroup α] (D : List (α × Bool)) : α :=
  (D.map (fun p => if p.2 then p.1 else -p.1)).sum

def weight {α : Type} (D : List (α × Bool)) : ℤ :=
  (D.map (fun p => if p.2 then (1:ℤ) else -1)).sum

def mulAt {α G : Type} [CommGroupWithZero G] (f : α → G) (D : List (α × Bool)) : G :=
  (D.map (fun p => if p.2 then f p.1 else (f p.1)⁻¹)).prod

def intercept (P Q : (E k).Point) := chord (RingHom.id k) 7 0 P Q

private theorem regular {a b c d : k} {ha : (E k).Nonsingular a b}
    {hc : (E k).Nonsingular c d}
    (h : Point.some _ _ ha + Point.some _ _ hc ≠ 0) :
    ¬(a=c ∧ b=(E k).negY c d) :=
  fun e => h (Point.add_of_Y_eq e.1 e.2)

variable [CharZero k]

omit [DecidableEq k] in
theorem torsionX_ne {P : (E k).Point} (hp : P≠0) (ht : P≠T₀ k) :
    torsionX P≠0 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    rw [torsionX]
    intro hh
    have he := (equation_iff _ _).mp h.1
    dsimp only [E] at he
    have hx := sub_eq_zero.mp hh
    rw [hx] at he
    have hy : y=0 := sq_eq_zero_iff.mp (by linear_combination he)
    exact ht (by rw [T₀,Point.some.injEq]; exact ⟨hx,hy⟩)

theorem intercept_sq {P Q : (E k).Point}
    (hp : P≠0) (hq : Q≠0) (ha : P+Q≠0) (hn : P+Q≠T₀ k) :
    (intercept P Q)^2 * torsionX (P+Q) = torsionX P * torsionX Q := by
  have hu := torsionX_ne ha hn
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h₁ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h₂ =>
      have hj := regular ha
      rw [Point.add_some hj,torsionX] at hu
      have hd := sub_ne_zero.mpr (sub_ne_zero.mp hu).symm
      have h := congrArg (Polynomial.eval 7) (addPolynomial_slope h₁.1 h₂.1 hj)
      simp only [addPolynomial,polynomial,linePolynomial,eval_sub,eval_add,eval_pow,eval_C,
        eval_mul,Polynomial.eval_X,eval_neg] at h
      rw [intercept,chord,ite_eq_right hj,Point.add_some hj,torsionX,torsionX,torsionX]
      dsimp only [RingHom.id_apply]
      apply mul_right_cancel₀ hu
      rw [div_pow,mul_assoc,←sq,show
        ((E k).addX a c ((E k).slope a c b d)-7)^2=
        (7-(E k).addX a c ((E k).slope a c b d))^2 by ring,
        div_mul_cancel₀ _ (pow_ne_zero _ hd)]
      dsimp only [E] at h ⊢
      linear_combination h

theorem intercept_ne {P Q : (E k).Point}
    (hp : P≠0) (hq : Q≠0) (ha : P+Q≠0)
    (hp' : P≠T₀ k) (hq' : Q≠T₀ k) (ha' : P+Q≠T₀ k) :
    intercept P Q≠0 := by
  have h := intercept_sq hp hq ha ha'
  intro e
  rw [e,zero_pow two_ne_zero,zero_mul] at h
  exact mul_ne_zero (torsionX_ne hp hp') (torsionX_ne hq hq') h.symm

theorem double_intercept {P : (E k).Point}
    (hd : (2:ℕ) • P≠0) (ht : (2:ℕ) • P≠T₀ k) :
    intercept P P * torsionX ((2:ℕ) • P) = -torsionX P*radical P := by
  have hu := torsionX_ne hd ht
  rw [two_smul] at hd hu ⊢
  cases P with
  | zero => exact (hd rfl).elim
  | some a b hp =>
    have hj := regular hd
    have hv : b≠(E k).negY a b := fun h => hj ⟨rfl,h⟩
    have hb : b≠0 := by
      intro h
      exact hv (by simp [E,negY,h])
    have he := (equation_iff _ _).mp hp.1
    rw [Point.add_some hj,torsionX] at hu
    rw [intercept,chord,ite_eq_right hj,Point.add_some hj,torsionX,radical,torsionX]
    dsimp only [RingHom.id_apply]
    rw [←neg_sub 7 ((E k).addX a a ((E k).slope a a b b)),mul_neg,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (sub_ne_zero.mp hu).symm),slope_of_Y_ne rfl hv]
    rw [show b-(E k).negY a b=2*b by simp [E,negY,two_mul]]
    dsimp only [E] at he ⊢
    simp only [zero_mul,sub_zero]
    field_simp
    linear_combination 2*he

theorem residual {R Q : (E k).Point} (hq : (2:ℕ) • Q=0)
    (hd : (2:ℕ) • R≠0) (ht : (2:ℕ) • R≠T₀ k) :
    intercept (R+Q) (R+Q) * torsionX R =
      character Q * torsionX (R+Q) * intercept R R := by
  have he : (2:ℕ) • (R+Q)=(2:ℕ) • R := by rw [smul_add,hq,add_zero]
  have h := double_intercept (P:=R+Q)
    (by rw [he];exact hd) (by rw [he];exact ht)
  rw [he,radical_action _ _ hq] at h
  apply mul_right_cancel₀ (torsionX_ne hd ht)
  linear_combination torsionX R*h-character Q*torsionX (R+Q)*double_intercept hd ht

omit [CharZero k] in
theorem at_zero (v : Valuation F Γ) (ι : k →+* F)
    (hv : ∀ a:k, a≠0 → v (ι a)=1)
    {x y:F} (he : y^2=x^3-35*x-98) {P Q : (E k).Point}
    (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0) (hz : EDist v ι x y 0 < 1) :
    v (chord ι x y P Q * (x/y) - 1)<1 := by
  have hx : 1<v x := by
    by_contra! h
    rw [Point.zero_def,EDist,ite_eq_left h] at hz
    exact lt_irrefl _ hz
  have hxy := ((sizes v he).2 hx).2
  have hx' (a:k) : v (x-ι a)=v x :=
    v.map_sub_eq_of_lt_left ((low ι v hv a).trans_lt hx)
  have hnx := zero_lt_one.trans hx
  have hny := hnx.trans hxy
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h₁ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h₂ =>
      have hj := regular ha
      let m := (E k).slope a c b d
      let A := (E k).addX a c m
      let L := ι m*(x-ι a)+ι b
      have hl : v L<v y := by
        apply v.map_add_lt
        · rw [v.map_mul,hx']
          exact (mul_le_of_le_one_left zero_le (low ι v hv _)).trans_lt hxy
        · exact (low ι v hv b).trans_lt (hx.trans hxy)
      have hd : 0<v ((x-ι A)*y) := by
        rw [v.map_mul,hx']
        exact mul_pos hnx hny
      rw [chord,ite_eq_right hj]
      change v ((y-L)/(x-ι A)*(x/y)-1)<1
      rw [div_mul_div_comm,div_sub_one (v.pos_iff.mp hd),
        show (y-L)*x-(x-ι A)*y=ι A*y-x*L by ring,v.map_div,div_lt_one₀ hd,v.map_mul,hx']
      apply v.map_sub_lt
      · rw [v.map_mul]
        exact mul_lt_mul_of_pos_right ((low ι v hv A).trans_lt hx) hny
      · rw [v.map_mul]
        exact mul_lt_mul_of_pos_left hl hnx

theorem at_seven (v : Valuation F Γ) (ι : k →+* F)
    (hv : ∀ a:k, a≠0 → v (ι a)=1)
    {x y:F} {P Q : (E k).Point} (hp:P≠0) (hq:Q≠0)
    (ha:P+Q≠0) (hn:P+Q≠T₀ k) (ht : EDist v ι x y (T₀ k) < 1) :
    v (chord ι x y P Q - ι (intercept P Q))<1 := by
  have hu := torsionX_ne ha hn
  rw [T₀,EDist,map_ofNat,map_zero,sub_zero] at ht
  split at ht
  case isFalse => exact (lt_irrefl _ ht).elim
  obtain ⟨hx,hy⟩ := max_lt_iff.mp ht
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h₁ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h₂ =>
      have hj := regular ha
      rw [Point.add_some hj,torsionX] at hu
      let m := (E k).slope a c b d
      let A := (E k).addX a c m
      let ell := intercept (Point.some _ _ h₁) (Point.some _ _ h₂)
      have hd : 7-A≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hu).symm
      have hh : ell*(7-A)=0-(m*(7-a)+b) := by
        unfold ell intercept
        rw [chord,ite_eq_right hj]
        exact div_mul_cancel₀ _ hd
      have hδ : v (7-ι A)=1 := by
        simpa only [map_sub,map_ofNat] using hv _ hd
      have hvd : v (x-ι A)=1 := by
        rw [show x-ι A=x-7+(7-ι A) by ring,
          v.map_add_eq_of_lt_right (hx.trans_eq hδ.symm),hδ]
      have hnz : x-ι A≠0 := v.ne_zero_iff.mp (by rw [hvd];exact one_ne_zero)
      have heq : (y-(ι m*(x-ι a)+ι b)) - ι ell*(x-ι A) = y-ι (m+ell)*(x-7) := by
        have hh' := congrArg ι hh
        simp only [map_mul,map_add,map_sub,map_ofNat,map_zero] at hh'
        rw [map_add]
        linear_combination -hh'
      rw [chord,ite_eq_right hj]
      change v ((y-(ι m*(x-ι a)+ι b))/(x-ι A) - ι ell)<1
      rw [div_sub' hnz,mul_comm (x-ι A) (ι ell),heq,v.map_div,hvd,div_one]
      apply v.map_sub_lt hy
      rw [v.map_mul]
      exact (mul_le_of_le_one_left zero_le (low ι v hv _)).trans_lt hx

end FctCubeSeven.KleinDiv.Fibre

/-!
Specialization of the cubic norm at any fibre of the elliptic
quotient. Only regularity at the three preimages is required.
Every specialization is a statement at arbitrary valuations,
so coincident points appear with the correct multiplicities.
-/
namespace FctCubeSeven.Cyclic.Special

open Matrix Family FctCubeSeven.Cyclic.Norm KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L]
  {ι : k →+* L} {V : ValuationSubring L} {x y : L} {a b : k}

def RegularAt (ι : k →+* L) (g : Vec L → L) (P : Vec k) (a : k) : Prop :=
  ∀ V : ValuationSubring L, Base ι V → ∀ u : Vec L, Clean u → Moves ι u →
    KDist V.valuation ι u P<1 → Near ι V (g u) a

variable {A B : Mat k} {u : Vec L} {P : Vec k} {g : Vec L → L}

theorem RegularAt.pull (h : Transport ι A B) (hr : RegularAt ι g (B *ᵥ P) a) :
    RegularAt ι (fun w => g (B.map ι *ᵥ w)) P a := by
  intro W hW w hw hn hk
  apply hr W hW _ (h.source w hw) (h.maps hn)
  rwa [distance_pull _ _ hW B A h.ab h.ba,mulVec_mulVec P,h.ab,one_mulVec]

private theorem matched {Q : Vec k} (h : KDist V.valuation ι u Q<1) :
    KDist V.valuation ι (rot u) (rot Q)<1 := by rwa [turn,rot3]

private theorem at_three {c : k} (hV : Base ι V) (hu : Clean u) (hn : Moves ι u)
    (h0 : RegularAt ι g P a) (h1 : RegularAt ι g (rot P) b)
    (h2 : RegularAt ι g (rot (rot P)) c) (hk : KDist V.valuation ι u P<1) :
    Near ι V (orbitProd g u) (a*b*c) := by
  have hA := h0 V hV u hu hn hk
  have hB := h1 V hV (rot u) (clean_rot hu) hn.rotate (matched hk)
  have hC := h2 V hV (rot (rot u)) (clean_rot (clean_rot hu)) hn.rotate.rotate (matched (matched hk))
  exact (hA.mul hB hV).mul hC hV

variable [CharZero k] [CharZero L]

theorem residue_norm {c : k} (hu : Clean u) (hn : Moves ι u)
    (hp : Clean P) (hP : P≠0) (h0 : RegularAt ι g P a)
    (h1 : RegularAt ι g (rot P) b) (h2 : RegularAt ι g (rot (rot P)) c) :
    ResidueAt ι (xc u) (yc u) (value P) (orbitProd g u) (a*b*c) := by
  intro W hW he
  rw [value_eq hp] at he
  have hf : KDist W.valuation ι u P * KDist W.valuation ι u (rot P) *
      KDist W.valuation ι u (rot (rot P)) < 1 :=
    (fibre W.valuation ι hW u P hu (hn.finite hu) hp hP).symm.trans_lt he
  by_cases ha : KDist W.valuation ι u P<1
  · exact at_three hW hu hn h0 h1 h2 ha
  have h3 : RegularAt ι g (rot (rot (rot P))) a := by rwa [rot3]
  by_cases hb : KDist W.valuation ι u (rot P)<1
  · rw [show a*b*c=b*c*a by ac_rfl]
    exact at_three hW hu hn h1 h2 h3 hb
  have h4 : RegularAt ι g (rot (rot (rot (rot P)))) b := by rw [rot3]; exact h1
  have hc : KDist W.valuation ι u (rot (rot P))<1 := by
    by_contra hc
    exact hf.not_ge (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_of_not_gt ha) (le_of_not_gt hb)) (le_of_not_gt hc))
  rw [show a*b*c=c*a*b by ac_rfl]
  exact at_three hW hu hn h2 h3 h4 hc

end
end FctCubeSeven.Cyclic.Special

/-!
Pullback and pushforward for the cyclic Klein quotient in the descent
of Poonen et al. A correspondence is evaluated by an honest group
homomorphism plus a fixed value. The proof uses a cubic orbit norm
of a line in the elliptic function field, not a rank assumption.
-/
namespace FctCubeSeven.Cyclic.Norm

open Matrix Family TripleTrace Octic Octic.Flex AffineRing KleinDiv.Fibre
open scoped Classical
noncomputable section

section
variable {k L : Type} [Field k] [Field L] (ι : k →+* L)

private theorem mapped_gen (ζ : k) (a : Step) : (gen ζ a).map ι = gen (ι ζ) a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gen,diagonalM,cycleM,reflectionM,rawM,Flex.d,map_ofNat,map_inv₀,
      Matrix.mul_apply,Fin.sum_univ_succ]

theorem mapped_word (ζ : k) (a : Word) : (mat ζ a).map ι = mat (ι ζ) a := by
  induction a with
  | nil => rw [mat,mat,Matrix.map_one _ (map_zero ι) (map_one ι)]
  | cons a w ih => rw [mat,mat,Matrix.map_mul,mapped_gen,ih]

variable [CharZero k] [CharZero L]

theorem word_transport {ζ : k} (hz : IsPrimitiveRoot ζ 7) (w : Word) :
    Transport ι (mat ζ w) (mat ζ w)⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (compatible hz w).unit
  have hab := Matrix.mul_nonsing_inv _ hd
  refine ⟨hab,Matrix.nonsing_inv_mul _ hd,fun _ h => word_ok hz h w,?_⟩
  intro u hu
  have hz' : IsPrimitiveRoot (ι ζ) 7 := hz.map_of_injective ι.injective
  have he := (compatible hz' w).quartic (((mat ζ w)⁻¹).map ι *ᵥ u)
  rw [← mapped_word,mulVec_mulVec,← Matrix.map_mul,hab,
    Matrix.map_one _ (map_zero ι) (map_one ι),one_mulVec] at he
  exact he.symm.trans hu

omit [CharZero k] [CharZero L] in
theorem pull_scale (B : Mat k) (p q : (E k).Point) (u : Vec L) (d : L) (hd : d ≠ 0) :
    pullLine ι B p q (d • u)=pullLine ι B p q u := by
  unfold pullLine
  rw [mulVec_smul,xc_smul _ _ hd,yc_smul _ _ hd]

omit [CharZero k] [CharZero L] in
theorem pull_map (B : Mat k) (p q : (E k).Point) (u : Vec L) (σ : L →+* L)
    (hσ : ∀ a, σ (ι a)=ι a) :
    σ (pullLine ι B p q u) = pullLine ι B p q (σ ∘ u) := by
  have hh : σ.comp ι=ι := RingHom.ext hσ
  unfold pullLine
  rw [chord_map,hh,← xc_map,← yc_map,matrix_map _ _ _ _ hσ]
end

section
variable {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra (Fr k) L] [IsGalois (Fr k) L]

theorem transfer {A B : Mat k} (h : Transport (scalar k L) A B)
    {P Q T O : Vec k} (hp : Clean P) (hnp : P≠0) (hq : Clean Q) (hnq : Q≠0)
    (ht : Clean T) (hnt : T≠0) (ho : Clean O) (hno : O≠0)
    (hadd : value P + value Q = value T) (hzero : value O = 0) :
    (outputs A P).sum + (outputs A Q).sum = (outputs A T).sum + (outputs A O).sum := by
  obtain ⟨u,hu,hn,hf,hx,hy⟩ := affine_lift (generic_equation k L)
  have hm : Moves (scalar k L) u :=
    Moves.of_x hn (fun a => by rw [hx]; exact outside k L a)
  let g := pullLine (scalar k L) B (value P) (value Q)
  have hg : ∀ σ : L ≃ₐ[Fr k] L, ∀ w : Vec L, σ (g w)=g (σ ∘ w) := by
    intro σ w
    exact pull_map _ B _ _ w σ.toRingEquiv.toRingHom (fun _ => σ.commutes _)
  obtain ⟨z,hz⟩ := orbit_invariant (F := Fr k) hu hf
    (x := algebraMap (R k) (Fr k) (xx k)) (y := algebraMap (R k) (Fr k) (yy k))
    hx hy g (pull_scale _ _ _ _) hg
  have hz' : z ≠ 0 := by
    rintro rfl
    exact norm_ne h hu hm _ _ (hz.symm.trans (map_zero _))
  rw [← List.sum_append,← List.sum_append]
  apply sums (L := L) hz'
  intro V
  have he := norm_line V.1.valuation (scalar_unit V) h hu hm (value P) (value Q)
  rw [hadd,← hzero,move_sum _ (scalar_unit V) h hu hm ht hnt,
    move_sum _ (scalar_unit V) h hu hm ho hno,move_sum _ (scalar_unit V) h hu hm hp hnp,
    move_sum _ (scalar_unit V) h hu hm hq hnq] at he
  rw [AffineRing.measure,hz,List.map_append,List.map_append,List.prod_append,List.prod_append]
  unfold nearE at he
  rw [hx,hy] at he
  exact he
end

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {ζ : k}

theorem trace_add (hz : IsPrimitiveRoot ζ 7) (w : Word)
    {P Q T O : Vec k} (hp : Clean P) (hnp : P≠0) (hq : Clean Q) (hnq : Q≠0)
    (ht : Clean T) (hnt : T≠0) (ho : Clean O) (hno : O≠0)
    (hadd : value P + value Q = value T) (hzero : value O = 0) :
    (outputs (mat ζ w) P).sum + (outputs (mat ζ w) Q).sum =
      (outputs (mat ζ w) T).sum + (outputs (mat ζ w) O).sum := by
  let : CharZero (Fr k) := charZero_of_injective_ringHom
    (((algebraMap (R k) (Fr k)).comp (algebraMap k (R k))).injective)
  let L := AlgebraicClosure (Fr k)
  let : IsGalois (Fr k) L := ⟨⟩
  exact transfer (word_transport (scalar k L) hz w) hp hnp hq hnq ht hnt ho hno hadd hzero

def rootOf (p : (E k).Point) := (lift p).choose
theorem root_spec (p : (E k).Point) :
    Clean (rootOf p) ∧ rootOf p ≠ 0 ∧ value (rootOf p)=p := (lift p).choose_spec

def traceAt (ζ : k) (w : Word) (p : (E k).Point) := (outputs (mat ζ w) (rootOf p)).sum

theorem trace_lift (hz : IsPrimitiveRoot ζ 7) (w : Word) {P : Vec k}
    (hp : Clean P) (hn : P ≠ 0) :
    traceAt ζ w (value P)=(outputs (mat ζ w) P).sum := by
  obtain ⟨h0,n0,z0⟩ := root_spec (0 : (E k).Point)
  obtain ⟨ha,na,ea⟩ := root_spec (value P)
  exact add_right_cancel (trace_add hz w ha na h0 n0 hp hn h0 n0
    (by rw [ea,z0,add_zero]) z0)

def traceHom (hz : IsPrimitiveRoot ζ 7) (w : Word) : (E k).Point →+ (E k).Point where
  toFun p := traceAt ζ w p - traceAt ζ w 0
  map_zero' := sub_self _
  map_add' p q := by
    obtain ⟨h0,n0,z0⟩ := root_spec (0 : (E k).Point)
    obtain ⟨ha,na,ea⟩ := root_spec p
    obtain ⟨hb,nb,eb⟩ := root_spec q
    obtain ⟨hc,nc,ec⟩ := root_spec (p+q)
    have he : traceAt ζ w p + traceAt ζ w q = traceAt ζ w (p+q) + traceAt ζ w 0 :=
      trace_add hz w ha na hb nb hc nc h0 n0 (by rw [ea,eb,ec]) z0
    have hc' : traceAt ζ w (p+q) = traceAt ζ w p + traceAt ζ w q - traceAt ζ w 0 :=
      eq_sub_iff_add_eq.mpr he.symm
    rw [hc']
    abel

theorem trace_diff (hz : IsPrimitiveRoot ζ 7) (w : Word) {P Q : Vec k}
    (hp : Clean P) (hnp : P ≠ 0) (hq : Clean Q) (hnq : Q ≠ 0) :
    traceHom hz w (value P - value Q) =
      (value (mat ζ w *ᵥ P) + value (mat ζ w *ᵥ rot P) + value (mat ζ w *ᵥ rot (rot P))) -
      (value (mat ζ w *ᵥ Q) + value (mat ζ w *ᵥ rot Q) + value (mat ζ w *ᵥ rot (rot Q))) := by
  rw [map_sub]
  change traceAt ζ w (value P)-traceAt ζ w 0-(traceAt ζ w (value Q)-traceAt ζ w 0)=_
  rw [trace_lift hz w hp hnp,trace_lift hz w hq hnq]
  simp only [outputs,List.sum_cons,List.sum_nil]
  abel

end
end FctCubeSeven.Cyclic.Norm

end
end
end

section

/-!
A finite Newton estimate over algebraically closed valued fields.
The root is found by comparing the derivative against the product
with each of its linear factors omitted in turn.
-/
noncomputable section
namespace FctCubeSeven.Cyclic.Local
open Polynomial

theorem close_root {k Γ : Type} [Field k] [IsAlgClosed k] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation k Γ) (f:k[X]) (hf:f.Monic) (a:k) (g:Γ)
    (hd:0<v (f.derivative.eval a)) (hm:v (f.eval a) ≤ g * v (f.derivative.eval a)) :
    ∃ x, f.eval x = 0 ∧ v (a-x) ≤ g := by
  classical
  have H := IsAlgClosed.splits f
  let q := fun x => ((f.roots.erase x).map (a - ·)).prod
  have eq : f.derivative.eval a = (f.roots.map q).sum := by
    rw [H.eval_derivative,hf.leadingCoeff,one_mul]
  by_contra! hn
  have hq (x:k) (hx:x ∈ f.roots) : v (q x) < v (f.derivative.eval a) := by
    have hp : f.eval a = (a-x) * q x := by
      rw [H.eval_eq_prod_roots_of_monic hf]
      unfold q
      rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hx]
    rw [hp,map_mul] at hm
    by_contra! he
    exact (not_lt_of_ge hm) <| (mul_lt_mul_of_pos_right
      (hn x ((mem_roots hf.ne_zero).mp hx)) hd).trans_le <| mul_le_mul_of_nonneg_left he zero_le
  have hu (s:Multiset k) (hs:∀ x ∈ s,v (q x) < v (f.derivative.eval a)) :
      v (s.map q).sum < v (f.derivative.eval a) := by
    induction s using Multiset.induction_on with
    | empty => simpa using hd
    | cons a s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons]
      rw [Multiset.forall_mem_cons] at hs
      exact v.map_add_lt hs.1 (ih hs.2)
  exact (ne_of_lt (hu f.roots hq)) (congrArg v eq.symm)

end FctCubeSeven.Cyclic.Local

end
end
