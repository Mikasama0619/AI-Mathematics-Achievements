import Conjectures.Goldbach.FctCube7.KleinPush
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Conjectures.Goldbach.FctCube7.KleinBridge
import Conjectures.Goldbach.FctCube7.ReductionGeometry
import Conjectures.Goldbach.FctCube7.KleinPaley
import Conjectures.Goldbach.FctCube7.KleinChartLimit

/-!
The affine chart of the Klein quartic and the valuations centered
at any prescribed constant point. Eisenstein at the first coordinate
suffices; smoothness and a choice of local parameter are not needed.
-/

namespace FctCubeSeven.Cyclic.Chart
open Polynomial Special
noncomputable section

def poly (k : Type) [Field k] : Polynomial (Polynomial k) :=
  Polynomial.X^3 + (C (Polynomial.X^3)*Polynomial.X + C Polynomial.X)

private theorem lower (k : Type) [Field k] :
    (C ((Polynomial.X : Polynomial k)^3)*Polynomial.X + C Polynomial.X).degree <
      ↑(3:ℕ) := by
  apply lt_of_le_of_lt (degree_add_le ..)
  apply max_lt
  · apply lt_of_le_of_lt (degree_mul_le ..)
    exact (add_le_add degree_C_le degree_X.le).trans_lt (by norm_num)
  exact degree_C_le.trans_lt (by norm_num)

theorem monic (k : Type) [Field k] : (poly k).Monic :=
  monic_X_pow_add (lower k)

theorem irr (k : Type) [Field k] : Irreducible (poly k) := by
  have hp : (Ideal.span {(Polynomial.X : Polynomial k)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hd : (poly k).degree=↑(3:ℕ) := by
    rw [poly,degree_add_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X_pow]
    exact lower k
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ (monic k).isPrimitive
  · rw [(monic k).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < 3 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n
    · simp [poly,coeff_X,coeff_X_pow,coeff_C]
    · have hc : (poly k).coeff 1=Polynomial.X^3 := by
        simp only [poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
        norm_num
      rw [hc]
      exact dvd_pow_self _ (by decide)
    · simp only [poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
      norm_num
  · rw [hd]
    norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    have h0 : (poly k).coeff 0=Polynomial.X := by
      simp [poly,coeff_X,coeff_X_pow,coeff_C]
    rw [h0]
    rintro ⟨q,hq⟩
    apply (prime_X (R:=k)).not_isUnit
    apply isUnit_of_dvd_one
    refine ⟨q,mul_left_cancel₀ X_ne_zero ?_⟩
    rwa [mul_one,←mul_assoc,←sq]

abbrev A (k : Type) [Field k] := AdjoinRoot (poly k)

variable {k L : Type} [Field k] [Field L] (ι : k →+* L) (x y : L)
    (he : y^3+x^3*y+x=0)

def eval (he : y^3+x^3*y+x=0) : A k →+* L :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom ι x) y (by
    simp only [poly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,coe_eval₂RingHom]
    rw [← add_assoc]
    exact he)

theorem eval_of (p : Polynomial k) :
    eval ι x y he (AdjoinRoot.of (poly k) p)=p.eval₂ ι x :=
  AdjoinRoot.lift_of ..

theorem eval_root : eval ι x y he (AdjoinRoot.root (poly k))=y :=
  AdjoinRoot.lift_root ..

theorem nonconstant [IsAlgClosed k] (hn : ∀ a:k, x≠ι a) :
    Function.Injective (Polynomial.eval₂RingHom ι x) := by
  let : Algebra k L := ι.toAlgebra
  change Function.Injective (Polynomial.aeval x : Polynomial k →ₐ[k] L)
  rw [←transcendental_iff_injective]
  intro ha
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k)).2
    (⟨x,ha.isIntegral⟩ : integralClosure k L)
  exact hn a (congrArg Subtype.val ha).symm

theorem eval_injective [IsAlgClosed k] (hn : ∀ a:k, x≠ι a) :
    Function.Injective (eval ι x y he) := by
  let : IsDomain (A k) := AdjoinRoot.isDomain_of_prime (irr k).prime
  let : Module.Finite (Polynomial k) (A k) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic k)).basis
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_under_eq_bot (R:=Polynomial k)
  ext p
  rw [Ideal.mem_under,RingHom.mem_ker,Ideal.mem_bot]
  change eval ι x y he (AdjoinRoot.of (poly k) p) = 0 ↔ _
  rw [eval_of]
  exact map_eq_zero_iff (Polynomial.eval₂RingHom ι x) (nonconstant ι x hn)

include he in
theorem place [IsAlgClosed k] (hn : ∀ a:k, x≠ι a) (a b:k) (ha:b^3+a^3*b+a=0) :
    ∃ V : ValuationSubring L, Base ι V ∧ Near ι V x a ∧ Near ι V y b := by
  let e := eval ι x y he
  let t : A k ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => eval_injective ι x y he hn (congrArg Subtype.val h),
      e.rangeRestrict_surjective⟩
  let ea := eval (RingHom.id k) a b ha
  let m := ea.comp t.symm.toRingHom
  obtain ⟨V,hV,hM⟩ := (RingHom.ker m).image_subset_nonunits_valuationSubring
    (RingHom.ker_ne_top m)
  have hsub (z : A k) (h : ea z=0) : V.valuation (e z)<1 := by
    apply V.mem_nonunits_iff.mp
    refine hM ⟨t z,?_,rfl⟩
    change ea (t.symm (t z))=0
    rwa [RingEquiv.symm_apply_apply]
  have hl (c : k) : V.valuation (ι c) ≤ 1 := by
    apply (V.valuation_le_one_iff _).mpr
    exact hV ⟨AdjoinRoot.of (poly k) (C c),by rw [show e=eval ι x y he from rfl,eval_of,eval₂_C]⟩
  refine ⟨V,?_,?_,?_⟩
  · intro c hc
    refine le_antisymm (hl c) ?_
    have h := mul_le_of_le_one_right (a := V.valuation (ι c)) zero_le (hl c⁻¹)
    rwa [←map_mul,←map_mul,mul_inv_cancel₀ hc,map_one,map_one] at h
  · have h := hsub (AdjoinRoot.of (poly k) Polynomial.X - AdjoinRoot.of (poly k) (C a))
      (by simp [ea,eval_of])
    simpa only [Near,e,map_sub,eval_of,eval₂_X,eval₂_C] using h
  · have h := hsub (AdjoinRoot.root (poly k) - AdjoinRoot.of (poly k) (C b))
      (by simp [ea,eval_of,eval_root])
    simpa only [Near,e,map_sub,eval_of,eval_root,eval₂_C] using h

end
end FctCubeSeven.Cyclic.Chart

/-!
All geometric points of the Klein quartic have a center in any
ambient field containing a moving point, at a valuation trivial
on constants. Consequently simultaneous specializations are unique
up to a single scalar whenever the valuation profiles agree.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm KleinDiv KleinDiv.Fibre Octic
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] {u : Vec L} {P : Vec k} {ι : k →+* L}

private theorem chart_eq (hu : Clean u) (h : u 0 ≠ 0) :
    (u 2/u 0)^3+(u 1/u 0)^3*(u 2/u 0)+u 1/u 0=0 := by
  unfold Clean klein at hu
  field_simp
  linear_combination hu

variable [IsAlgClosed k]

private theorem other_constant {x y : L} (h : y^3+x^3*y+x=0)
    {a : k} (he : x=ι a) : ∃ b : k, y=ι b := by
  let : Algebra k L := ι.toAlgebra
  let p : Polynomial k := Polynomial.X^3 +
    (Polynomial.C (a^3)*Polynomial.X+Polynomial.C a)
  have hm : p.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_add_le ..)
    apply max_lt
    · apply lt_of_le_of_lt (Polynomial.degree_mul_le ..)
      exact (add_le_add Polynomial.degree_C_le Polynomial.degree_X.le).trans_lt (by norm_num)
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  have hy : IsIntegral k y := by
    refine ⟨p,hm,?_⟩
    change p.eval₂ ι y=0
    simp only [p,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X,map_pow,←he,←add_assoc]
    exact h
  obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k)).2
    (⟨y,hy⟩ : integralClosure k L)
  exact ⟨b,(congrArg Subtype.val hb).symm⟩

private theorem ratio_outside (hu : Clean u) (hn : Moves ι u) (h : u 0 ≠ 0)
    (a : k) : u 1/u 0≠ι a := by
  intro he
  obtain ⟨b,hb⟩ := other_constant (chart_eq hu h) he
  apply hn ![1,a,b] (u 0)
  funext i
  fin_cases i
  · change u 0 = u 0 * ι 1
    rw [map_one,mul_one]
  · change u 1 = u 0 * ι a
    rw [mul_comm]
    exact (div_eq_iff h).mp he
  · change u 2 = u 0 * ι b
    rw [mul_comm]
    exact (div_eq_iff h).mp hb

variable [CharZero L]

private theorem center_first (hu : Clean u) (hn : Moves ι u) (hp : Clean P)
    (hP : P 0≠0) :
    ∃ V : ValuationSubring L, Base ι V ∧ KDist V.valuation ι u P<1 := by
  have h : u 0≠0 := fun h => hn.finite hu (by rw [h,zero_mul,zero_mul])
  obtain ⟨V,hV,hx,hy⟩ := Chart.place ι _ _ (chart_eq hu h) (ratio_outside hu hn h)
    _ _ (chart_eq hp hP)
  have near (i : Fin 3) : Near ι V (u i/u 0) (P i/P 0) := by
    fin_cases i
    · change Near ι V (u 0/u 0) (P 0/P 0)
      rw [div_self h,div_self hP]
      simpa only [map_one] using Near.fixed ι V 1
    · exact hx
    · exact hy
  have hpos : 0<V.valuation (u 0) := lt_of_le_of_ne zero_le (V.valuation.ne_zero_iff.mpr h).symm
  have minor (i j : Fin 3) : V.valuation (u i*ι (P j)-u j*ι (P i)) < V.valuation (u 0) := by
    have ht := ((near i).mul (Near.fixed ι V (P j)) hV).sub
      ((near j).mul (Near.fixed ι V (P i)) hV)
    rw [show P i/P 0*P j-P j/P 0*P i=0 by ring] at ht
    unfold Near at ht
    rw [map_zero,sub_zero] at ht
    have he : u i*ι (P j)-u j*ι (P i)=
        u 0*(u i/u 0*ι (P j)-u j/u 0*ι (P i)) := by field_simp
    rw [he,V.valuation.map_mul]
    exact (mul_lt_mul_of_pos_left ht hpos).trans_eq (mul_one _)
  have hw : V.valuation (u 0) ≤ width V.valuation (u 0) (u 1) (u 2) := le_max_left _ _
  refine ⟨V,hV,(div_lt_one₀ (hpos.trans_le hw)).mpr ?_⟩
  exact (max_lt (minor 0 1) (max_lt (minor 1 2) (minor 2 0))).trans_le hw

theorem center (hu : Clean u) (hn : Moves ι u) (hp : Clean P) (hP : P≠0) :
    ∃ V : ValuationSubring L, Base ι V ∧ KDist V.valuation ι u P<1 := by
  rcases components.mp hP with ha|hb|hc
  · exact center_first hu hn hp ha
  · obtain ⟨V,hV,he⟩ := center_first (clean_rot hu) hn.rotate (clean_rot hp) hb
    exact ⟨V,hV,by rwa [turn,rot3] at he⟩
  obtain ⟨V,hV,he⟩ := center_first (clean_rot (clean_rot hu)) hn.rotate.rotate
    (clean_rot (clean_rot hp)) hc
  exact ⟨V,hV,by rwa [turn,rot3,turn,rot3] at he⟩

theorem match_values (hu : Clean u) (hn : Moves ι u) (hp : Clean P) (hP : P≠0)
    {f g : Vec L → L} {a b s : k} (hf : RegularAt ι f P a) (hg : RegularAt ι g P b)
    (h : f u=ι s*g u) : a=s*b := by
  obtain ⟨V,hV,he⟩ := center hu hn hp hP
  have h₁ := hf V hV u hu hn he
  have h₂ := (Near.fixed ι V s).mul (hg V hV u hu hn he) hV
  rw [←h] at h₂
  have hlt := V.valuation.map_sub_lt h₂ h₁
  rw [show f u-ι (s*b)-(f u-ι a)=ι (a-s*b) by rw [map_sub];ring] at hlt
  by_contra ha
  exact hlt.ne (hV _ (sub_ne_zero.mpr ha))

end
end FctCubeSeven.Cyclic.Special

/-!
An elementary calculus of signed divisors and ordered elliptic
projections. For the multiplicative products the zero exceptional
values are explicitly excluded by the equation of the flex locus.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {T S A G : Type} [AddCommGroup A] [CommGroupWithZero G]

def push (f : T → S) (D : List (T × Bool)) := D.map fun p => (f p.1,p.2)
def oppose (D : List (T × Bool)) := D.map fun p => (p.1,!p.2)
def minus (D D' : List (T × Bool)) := D ++ oppose D'
def triple (D : List (T × Bool)) := D ++ D ++ D

def total (f : T → A) (D : List (T × Bool)) := signedSum (push f D)

theorem weight_push (f : T → S) (D : List (T × Bool)) :
    KleinDiv.Fibre.weight (push f D) = KleinDiv.Fibre.weight D := by
  simp only [KleinDiv.Fibre.weight,push,List.map_map,Function.comp_def]

theorem weight_oppose (D : List (T × Bool)) : KleinDiv.Fibre.weight (oppose D) = -KleinDiv.Fibre.weight D := by
  induction D with
  | nil => simp [KleinDiv.Fibre.weight,oppose]
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    cases b <;> simp [KleinDiv.Fibre.weight,oppose] at ih ⊢ <;> rw [ih] <;> abel

theorem weight_minus (D D' : List (T × Bool)) : KleinDiv.Fibre.weight (minus D D') = KleinDiv.Fibre.weight D-KleinDiv.Fibre.weight D' := by
  have ha (E : List (T × Bool)) : KleinDiv.Fibre.weight (D++E)=KleinDiv.Fibre.weight D+KleinDiv.Fibre.weight E := by
    simp only [KleinDiv.Fibre.weight,List.map_append,List.sum_append]
  rw [minus,ha,weight_oppose,sub_eq_add_neg]

theorem weight_triple (D : List (T × Bool)) : KleinDiv.Fibre.weight (triple D) = 3*KleinDiv.Fibre.weight D := by
  simp only [KleinDiv.Fibre.weight,triple,List.map_append,List.sum_append]
  ring

theorem total_push (f : T → S) (g : S → A) (D : List (T × Bool)) :
    total g (push f D) = total (fun P => g (f P)) D := by
  simp only [total,push,List.map_map,Function.comp_def]

theorem total_append (g : T → A) (D D' : List (T × Bool)) :
    total g (D ++ D')=total g D+total g D' := by
  simp only [total,signedSum,push,List.map_append,List.sum_append]

theorem total_oppose (g : T → A) (D : List (T × Bool)) :
    total g (oppose D) = -total g D := by
  induction D with
  | nil => simp [total,signedSum,push,oppose]
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    cases b <;> simp [total,signedSum,push,oppose] at ih ⊢ <;> rw [ih] <;> abel

theorem total_minus (g : T → A) (D D' : List (T × Bool)) :
    total g (minus D D') = total g D-total g D' := by
  rw [minus,total_append,total_oppose,sub_eq_add_neg]

theorem total_triple (g : T → A) (D : List (T × Bool)) :
    total g (triple D) = (3:ℕ) • total g D := by
  rw [triple,total_append,total_append]
  abel

theorem total_eq (D : List (T × Bool)) (g g' : T → A)
    (h : ∀ p∈D, g p.1=g' p.1) : total g D=total g' D := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [h _ hp]

theorem total_map {B : Type} [AddCommGroup B] (e : A →+ B) (g : T → A)
    (D : List (T × Bool)) : e (total g D)=total (fun P => e (g P)) D := by
  simp only [total,push,signedSum,List.map_map,Function.comp_def,map_list_sum,apply_ite e,map_neg]

theorem prod_push (f : T → S) (g : S → G) (D : List (T × Bool)) :
    mulAt g (push f D) = mulAt (fun P => g (f P)) D := by
  simp only [mulAt,push,List.map_map,Function.comp_def]

theorem prod_append (g : T → G) (D D' : List (T × Bool)) :
    mulAt g (D++D')=mulAt g D*mulAt g D' := by
  simp only [mulAt,List.map_append,List.prod_append]

theorem prod_oppose (g : T → G) (D : List (T × Bool)) :
    mulAt g (oppose D)=(mulAt g D)⁻¹ := by
  induction D with
  | nil => simp [mulAt,oppose]
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    cases b <;> simp only [mulAt,oppose,List.map_cons,List.prod_cons,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_true,ite_false,inv_inv,mul_inv] at ih ⊢ <;>
      rw [ih]

theorem prod_minus (g : T → G) (D D' : List (T × Bool)) :
    mulAt g (minus D D')=mulAt g D/mulAt g D' := by
  rw [minus,prod_append,prod_oppose,div_eq_mul_inv]

theorem prod_triple (g : T → G) (D : List (T × Bool)) :
    mulAt g (triple D)=(mulAt g D)^3 := by
  rw [triple,prod_append,prod_append,pow_succ,sq]

theorem prod_ne (g : T → G) (D : List (T × Bool))
    (he : ∀ p∈D, g p.1≠0) : mulAt g D≠0 := by
  induction D with
  | nil => simp [mulAt]
  | cons p D ih =>
    have hp := he p List.mem_cons_self
    have hr := ih (fun p h => he p (List.mem_cons_of_mem _ h))
    simp only [mulAt,List.map_cons,List.prod_cons]
    exact mul_ne_zero (by split; exact hp; exact inv_ne_zero hp) hr

theorem all_minus {F : T → Prop} {D D' : List (T × Bool)}
    (h : ∀ p∈D, F p.1) (h' : ∀ p∈D', F p.1) :
    ∀ p∈minus D D', F p.1 := by
  intro p hp
  rcases List.mem_append.mp hp with h₁|h₂
  · exact h _ h₁
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h₂
  exact h' q hq

theorem all_triple {F : T → Prop} {D : List (T × Bool)} (h : ∀ p∈D, F p.1) :
    ∀ p∈triple D, F p.1 := by
  intro p hp
  exact h p (by simpa only [triple,List.mem_append,or_self] using hp)

variable {k : Type} [Field k] {ζ j : k} {v : Vec k} {D D' : Divisor k}

theorem Away.minus (h : Away D) (h' : Away D') : Away (minus D D') :=
  all_minus (F:=fun P : Vec k => Clean P ∧ phi6 (P 0) (P 1) (P 2)≠0) h h'

theorem Away.triple (h : Away D) : Away (triple D) :=
  all_triple (F:=fun P : Vec k => Clean P ∧ phi6 (P 0) (P 1) (P 2)≠0) h

variable [CharZero k]

def periods (ζ : k) (D : Divisor k) (i l : Idx) :=
  total (fun P => projection ζ P i l) D

theorem periods_diag (i : Idx) : periods ζ D i i=0 := by
  induction D with
  | nil => simp [periods,total,signedSum,push]
  | cons p D ih =>
    simp only [periods,total,signedSum,push,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp [projection]

theorem periods_off {i l : Idx} (h : i≠l) :
    periods ζ D i l = signedSum (divImage (mat ζ (code i l)) D) := by
  simp only [periods,total,push,projection,ite_eq_right h,divImage]

theorem periods_word (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hd : valid D) (a : Word) :
    periods ζ D (act a none) (act a (some 0))=signedSum (divImage (mat ζ a) D) :=
  total_eq D _ (fun P => value (mat ζ a *ᵥ P)) (fun p hp => recorded hz hv (hd p hp).1 a)

theorem dpair_ne (hz : IsPrimitiveRoot ζ 7) (hd : Away D) (i l : Idx) :
    dpair ζ i l D≠0 :=
  prod_ne _ _ (fun p hp => torsionX_ne (hd.image hz _ p hp).finite (hd.image hz _ p hp).seven)

theorem dpair_minus (ζ : k) (i l : Idx) (D D' : Divisor k) :
    dpair ζ i l (minus D D') = dpair ζ i l D / dpair ζ i l D' := by
  simp only [dpair,mulAt_image,prod_minus]

theorem dpair_triple (ζ : k) (i l : Idx) (D : Divisor k) :
    dpair ζ i l (triple D) = dpair ζ i l D ^ 3 := by
  simp only [dpair,mulAt_image,prod_triple]

end
end FctCubeSeven.Cyclic.Special

/-!
Normalization of the function attached to a simultaneous relation.
It is the marked values that will be transported by Galois elements,
rather than a global choice of a function field automorphism.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] {Z : Vec k}
    {D D' : Divisor k} {f g : Vec k → k} {n m : ℕ} {ι : k →+* L}

theorem Realizes.combine (hf : Realizes L Z D 1 f) (hg : Realizes L Z D' 1 g) :
    Realizes L Z (D++D') 1 (fun P => f P*g P) := by
  refine ⟨?_,fun P hp => mul_ne_zero (hf.2.1 P hp) (hg.2.1 P hp),?_⟩
  · intro d hd P
    exact congrArg₂ (· * ·) (hf.1 d hd P) (hg.1 d hd P)
  intro ι
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι
  obtain ⟨G,hG,nG,dG⟩ := hg.2.2 ι
  refine ⟨fun u => F u*G u,?_,fun u hu hn => mul_ne_zero (nF u hu hn) (nG u hu hn),?_⟩
  · intro P hp V hv u hu hn hk
    exact (hF P hp V hv u hu hn hk).mul (hG P hp V hv u hu hn hk) hv
  intro V hv u hu hn
  rw [V.valuation.map_mul,dF _ hv _ hu hn,dG _ hv _ hu hn,prod_append,mul_pow]

theorem Realizes.negative (hf : Realizes L Z D 1 f) :
    Realizes L Z (oppose D) 1 (fun P => (f P)⁻¹) := by
  refine ⟨?_,fun P hp => inv_ne_zero (hf.2.1 P hp),?_⟩
  · intro d hd P
    exact congrArg Inv.inv (hf.1 d hd P)
  intro ι
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι
  refine ⟨fun u => (F u)⁻¹,?_,fun u hu hn => inv_ne_zero (nF u hu hn),?_⟩
  · intro P hp V hv u hu hn hk
    exact (hF P hp V hv u hu hn hk).inv hv (hf.2.1 P hp)
  intro V hv u hu hn
  rw [V.valuation.map_inv,dF _ hv _ hu hn,prod_oppose,inv_pow]

theorem Realizes.quot (hf : Realizes L Z D 1 f) (hg : Realizes L Z D' 1 g) :
    Realizes L Z (minus D D') 1 (fun P => f P/g P) := by
  simpa only [minus,div_eq_mul_inv] using hf.combine hg.negative

theorem Realizes.cubed (hf : Realizes L Z D 3 f) :
    Realizes L Z (triple D) 1 f := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro ι
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι
  refine ⟨F,hF,nF,?_⟩
  intro V hv u hu hn
  rw [dF _ hv _ hu hn,prod_triple,pow_one]

theorem Realizes.normalize (hf : Realizes L Z D n f) :
    Realizes L Z D n (fun P => f P/f Z) := by
  have hz := hf.2.1 Z (.inr rfl)
  refine ⟨?_,fun P hp => div_ne_zero (hf.2.1 P hp) hz,?_⟩
  · intro d hd P
    exact congrArg (· / f Z) (hf.1 d hd P)
  intro ι
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι
  refine ⟨fun u => F u/ι (f Z),?_,fun u hu hn =>
    div_ne_zero (nF u hu hn) ((map_ne_zero_iff _ ι.injective).mpr hz),?_⟩
  · intro P hp V hv u hu hn hk
    simp only [div_eq_mul_inv]
    exact (hF P hp V hv u hu hn hk).mul ((Near.fixed ι V _).inv hv hz) hv
  intro V hv u hu hn
  rw [V.valuation.map_div,hv _ hz,div_one,dF _ hv _ hu hn]

theorem Realizes.replace (hf : Realizes L Z D n f)
    (h : ∀ ι : k →+* L, ∀ V : ValuationSubring L, Base ι V → ∀ u, Clean u → Moves ι u →
      (mulAt (KDist V.valuation ι u) D)^n=(mulAt (KDist V.valuation ι u) D')^m) :
    Realizes L Z D' m f := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro ι
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι
  exact ⟨F,hF,nF,fun V hv u hu hn => (dF _ hv _ hu hn).trans (h ι _ hv _ hu hn)⟩

variable [CharZero k] {ζ j : k} {v : Vec k}

theorem off.minus (h : off ζ Z D) (h' : off ζ Z D') : off ζ Z (minus D D') :=
  ⟨h.1.minus h'.1,fun a b => all_minus
    (F:=fun P => value (mat ζ b *ᵥ P) ≠ value ((mat ζ a)⁻¹ *ᵥ Z)) (h.2 a b) (h'.2 a b)⟩

theorem off.append (h : off ζ Z D) (h' : off ζ Z D') : off ζ Z (D++D') := by
  constructor
  · intro p hp
    exact (List.mem_append.mp hp).elim (h.1 p) (h'.1 p)
  intro a b p hp
  exact (List.mem_append.mp hp).elim (h.2 a b p) (h'.2 a b p)

theorem eAt_origin (hz : IsPrimitiveRoot ζ 7)
    (h : ∀ P, Corner P → f P≠0) (i : Idx) : eAt ζ f i ≠ 0 := by
  have he (P : Vec k) (hp : Corner P) := h _ (hp.inverse (compatible hz (front i)))
  have ho : Corner (axis k) := axis_corner
  exact mul_ne_zero (mul_ne_zero (he _ ho) (he _ ho.cycle)) (he _ ho.cycle.cycle)

theorem eAt_agree (hz : IsPrimitiveRoot ζ 7)
    (h : ∀ P, Corner P → f P=g P) (i : Idx) : eAt ζ f i = eAt ζ g i := by
  have he (P : Vec k) (hp : Corner P) := h _ (hp.inverse (compatible hz (front i)))
  have ho : Corner (axis k) := axis_corner
  simp only [eAt,triangle,orbitProd,he _ ho,he _ ho.cycle,he _ ho.cycle.cycle]

omit [CharZero k] in
theorem eAt_prod (ζ : k) (f g : Vec k → k) (i : Idx) :
    eAt ζ (fun P => f P*g P) i=eAt ζ f i * eAt ζ g i := by
  simp only [eAt,triangle,orbitProd]
  ring

omit [CharZero k] in
theorem eAt_div (ζ : k) (f g : Vec k → k) (i : Idx) :
    eAt ζ (fun P => f P/g P) i=eAt ζ f i / eAt ζ g i := by
  simp only [eAt,triangle,orbitProd,div_eq_mul_inv,mul_inv]
  ring

variable [IsAlgClosed k] [CharZero L]

theorem prod_distance_ne {V : ValuationSubring L} {u : Vec L}
    (hV : Base ι V) (hu : Clean u) (hn : Moves ι u) (hd : valid D) :
    mulAt (KDist V.valuation ι u) D ≠ 0 := by
  apply prod_ne
  intro p hp
  obtain ⟨hc,hm⟩ := hd p hp
  have he := edist_ne ι V.valuation (equation hu (hn.finite hu)) (hn.outside hu) (value p.1)
  rw [value_eq hc,fibre V.valuation ι hV u p.1 hu (hn.finite hu) hc hm] at he
  intro h
  exact he (by rw [h,zero_mul,zero_mul])

theorem pin (L : Type) [Field L] [CharZero L]
    (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z) (hnZ : Z≠0)
    (hd : off ζ Z D) (hw : KleinDiv.Fibre.weight D=0) (he : ∀ i l, periods ζ D i l=0) :
    ∃ f, Realizes L Z (triple D) 1 f ∧ f Z=1 := by
  have hk : Kernel ζ D := fun a => (periods_word hz hv hd.1.valid a).symm.trans (he _ _)
  obtain ⟨f,hf⟩ := three_principal L hz hv hZ hnZ hd hw hk
  exact ⟨_,hf.cubed.normalize,div_self (hf.2.1 Z (.inr rfl))⟩

variable [Algebra (Fr k) L] [IsAlgClosed L]

omit [CharZero k] in
theorem Realizes.agree (hf : Realizes L Z D n f) (hg : Realizes L Z D n g)
    (hZ : Clean Z) (hnZ : Z≠0) (h : f Z=g Z) (P : Vec k) (hp : Corner P) : f P=g P := by
  obtain ⟨u,hu,hn,_,hx,_⟩ := affine_lift (generic_equation k L)
  have hm : Moves (scalar k L) u :=
    Moves.of_x hn (fun a => by rw [hx]; exact outside k L a)
  obtain ⟨F,hF,_,dF⟩ := hf.2.2 (scalar k L)
  obtain ⟨G,hG,nG,dG⟩ := hg.2.2 (scalar k L)
  obtain ⟨s,hs⟩ := proportional (scalar k L) (nG u hu hm)
    (fun V hV => (dF V hV u hu hm).trans (dG V hV u hu hm).symm)
  have hh := match_values hu hm hZ hnZ (hF Z (.inr rfl)) (hG Z (.inr rfl)) hs
  rw [h] at hh
  have he : s=1 := mul_right_cancel₀ (hg.2.1 Z (.inr rfl))
    (hh.symm.trans (one_mul _).symm)
  simpa only [he,one_mul] using
    match_values hu hm hp.1 hp.2.1 (hF _ (.inl hp)) (hG _ (.inl hp)) hs

theorem Realizes.character (hf : Realizes L Z D 2 f)
    (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hd : Away D) (hw : KleinDiv.Fibre.weight D=0)
    (i l : Idx) (hi : i≠l) (ht : (2:ℕ) • periods ζ D i l=0) :
    eAt ζ f l=eAt ζ f i * Cyclic.character (periods ζ D i l) * dpair ζ i l D := by
  obtain ⟨u,hu,hn,_,hx,_⟩ := affine_lift (generic_equation k L)
  have hm : Moves (scalar k L) u :=
    Moves.of_x hn (fun a => by rw [hx]; exact outside k L a)
  obtain ⟨F,hF,_,dF⟩ := hf.2.2 (scalar k L)
  rw [periods_off hi] at ht ⊢
  exact pair_character hz hv hu hm hf.1 (fun P hp => hF P (.inl hp)) _ _ hi
    D hd.valid hw (fun p hp => ⟨(hd.image hz _ p hp).finite,(hd.image hz _ p hp).seven⟩) ht dF

end
end FctCubeSeven.Cyclic.Special

/-!
An identification of one ordinary point of a Klein twist fixes
all three cotangent covariants there. Hence it fixes a projective
identification of the whole twist. We only require the equations
of the twist on rational inputs, so no definition over the
coefficient field is needed.
-/

namespace FctCubeSeven.KleinAlignment

open Matrix Octic Octic.Pull Octic.Flex

variable {k : Type} [Field k] [CharZero k]

private theorem polynomial {p q : Polynomial k}
    (h : ∀ a:ℚ, p.eval (a:k)=q.eval (a:k)) : p=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Rat.cast_injective (α:=k))).mono
  rintro _ ⟨a,rfl⟩
  exact h a

private theorem compare_rows (v u w : V k)
    (h4 : ∀ a:ℚ, F (v+(a:k) • u)=F (v+(a:k) • w))
    (h6 : ∀ a:ℚ, H (v+(a:k) • u)=H (v+(a:k) • w))
    (h14 : ∀ a:ℚ, J (v+(a:k) • u)=J (v+(a:k) • w)) :
    frame v *ᵥ u=frame v *ᵥ w := by
  obtain ⟨p,q,r,hp,hq,hr,ep,eq,er⟩ := directional_polys v u
  obtain ⟨p',q',r',hp',hq',hr',ep',eq',er'⟩ := directional_polys v w
  have he : p=p' := polynomial fun a => (hp _).trans ((h4 a).trans (hp' _).symm)
  have hf : q=q' := polynomial fun a => (hq _).trans ((h6 a).trans (hq' _).symm)
  have hg : r=r' := polynomial fun a => (hr _).trans ((h14 a).trans (hr' _).symm)
  subst p' q' r'
  have ha := ep.trans ep'.symm
  have hb := eq.trans eq'.symm
  have hc := er.trans er'.symm
  simp [mulVec,jacobian] at ha hb hc
  funext i
  fin_cases i <;> simp [frame,jacobian,mulVec]
  · linear_combination (Octic.Flex.weight (v 0) (v 1) (v 2))^5 * ha
  · linear_combination (Octic.Flex.weight (v 0) (v 1) (v 2))^4 * hb
  · exact hc

private theorem six {i : Fin 10} {N : M k} (h : Compatible i N 1) (x : V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi6 : k)=N.det^2 * H (N *ᵥ incl x) := by
  simpa only [one_pow,one_mul] using transform_six h x

private theorem fourteen {i : Fin 10} {N : M k} (h : Compatible i N 1) (x : V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi14 : k)=N.det^6 * J (N *ᵥ incl x) := by
  simpa only [one_pow,one_mul] using transform_fourteen h x

private theorem line (N : M k) (p x : V ℚ) (a : ℚ) :
    N *ᵥ incl p+(a:k) • (N *ᵥ incl x)=N *ᵥ incl (p+a • x) := by
  have he : (incl (a • x) : V k)=(a:k) • (incl x : V k) := by
    ext j
    simp [incl]
  rw [incl_add,he,mulVec_add,mulVec_smul]

theorem anchored {i : Fin 10} {N P : M k} {j : k}
    (hN : Compatible i N 1) (hP : Compatible i P 1) (hdet : N.det≠0)
    (p : V ℚ) (hv : Above (N *ᵥ incl p) j) (he : N *ᵥ incl p=P *ᵥ incl p) : N=P := by
  have hh := (six hN p).symm.trans (six hP p)
  rw [←he] at hh
  have hd : N.det^2=P.det^2 := mul_right_cancel₀ (show H (N *ᵥ incl p)≠0 from hv.six) hh
  have hd' : N.det^6=P.det^6 := by
    rw [show 6=2*3 by rfl,pow_mul,pow_mul,hd]
  have h0 := det_frame _ _ hv.quartic hv.six hv.ratio hv.nonzero hv.regular
  have ha (x : V ℚ) : N *ᵥ incl x=P *ᵥ incl x := by
    apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0))
    apply compare_rows
    · intro a
      rw [line,he,line]
      simpa only [one_mul] using (hN (p+a • x)).symm.trans (hP (p+a • x))
    · intro a
      rw [line,he,line]
      apply mul_left_cancel₀ (pow_ne_zero 2 hdet)
      rw [←six hN,hd,←six hP]
    · intro a
      rw [line,he,line]
      apply mul_left_cancel₀ (pow_ne_zero 6 hdet)
      rw [←fourteen hN,hd',←fourteen hP]
  ext a b
  have h := ha (Pi.single b 1)
  rw [incl_single,mulVec_single_one,mulVec_single_one] at h
  exact congrFun h a

omit [CharZero k] in
private theorem scale_compat {i : Fin 10} {N : M k} {ζ a : k}
    {A : M k} {τ : Idx → Idx} (hN : Compatible i N 1) (hA : CompanionCompatible ζ A τ)
    (ha : a^4=1) : Compatible i (a • (A*N)) 1 := by
  intro x
  rw [hN x,smul_mulVec,←mulVec_mulVec]
  simp only [F,Pi.smul_apply,smul_eq_mul,scale4,ha,one_mul,hA.quartic]

private theorem scale_four {i : Fin 10} {N P : M k} {ζ a j:k}
    {A : M k} {τ : Idx → Idx} (hN : Compatible i N 1) (hP : Compatible i P 1)
    (hd : P.det ≠ 0) (hA : CompanionCompatible ζ A τ)
    (p : V ℚ) (hv : Above (N *ᵥ incl p) j) (ha : a≠0)
    (he : P *ᵥ incl p = a • (A *ᵥ (N *ᵥ incl p))) : a^4=1 := by
  have hh : H (P *ᵥ incl p)=a^6 * H (N *ᵥ incl p) := by
    simp only [he,H,Pi.smul_apply,smul_eq_mul,scale6,hA.six]
  have hj : J (P *ᵥ incl p)=a^14 * J (N *ᵥ incl p) := by
    simp only [he,J,Pi.smul_apply,smul_eq_mul,scale14,hA.fourteen]
  have hs := (six hN p).symm.trans (six hP p)
  rw [hh,←mul_assoc] at hs
  have h6 := mul_right_cancel₀ (show H (N *ᵥ incl p)≠0 from hv.six) hs
  have ht := (fourteen hN p).symm.trans (fourteen hP p)
  rw [hj,←mul_assoc] at ht
  have hj0 : J (N *ᵥ incl p)≠0 := by
    intro h
    have h' : J (N *ᵥ incl p)^3=j*H (N *ᵥ incl p)^7 := hv.ratio
    rw [h,zero_pow (by decide : (3:ℕ)≠0)] at h'
    exact mul_ne_zero hv.nonzero (pow_ne_zero _ hv.six) h'.symm
  have h14 := mul_right_cancel₀ hj0 ht
  rw [show N.det^6=(N.det^2)^3 by ring,h6] at h14
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hd) (pow_ne_zero 14 ha))
  linear_combination h14

theorem transport {i : Fin 10} {N P : M k} {ζ j : k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1) (hP : Compatible i P 1)
    (hd : P.det ≠ 0) (p : V ℚ)
    (hv : Above (N *ᵥ incl p) j) (hw : Above (P *ᵥ incl p) j) :
    ∃ (A : M k) (τ : Idx → Idx) (a:k), TriangleAction τ ∧ CompanionCompatible ζ A τ ∧
      a≠0 ∧ P=a • (A*N) := by
  obtain ⟨A,τ,ht,hA,he⟩ := fiber_generated ζ hz _ _ _ hv.quartic hv.six hv.ratio
    hw.quartic hw.six hw.ratio hv.nonzero hv.regular
  obtain ⟨a,ha,hw'⟩ := (hv.compatible hA).rigid hw hz
    (fun i => (he i).trans (hA.perm _ _).symm)
  have h4 := scale_four hN hP hd hA p hv ha hw'
  refine ⟨A,τ,a,ht,hA,ha,anchored hP (scale_compat hN hA h4) hd p hw ?_⟩
  rw [smul_mulVec,←mulVec_mulVec,hw']

theorem align_labels {i : Fin 10} {N P : M k} {ζ j : k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1) (hP : Compatible i P 1)
    (hd : P.det ≠ 0) (p : V ℚ)
    (hv : Above (N *ᵥ incl p) j) (hw : Above (P *ᵥ incl p) j) :
    ∃ τ : Idx → Idx, TriangleAction τ ∧
      ∀ v : V k, ∀ i : Idx, atLabel ζ (P *ᵥ v) i=atLabel ζ (N *ᵥ v) (τ i) := by
  obtain ⟨A,τ,a,ht,hA,ha,rfl⟩ := transport hz hN hP hd p hv hw
  exact ⟨τ,ht,fun v i => by rw [smul_mulVec,←mulVec_mulVec,label_scale_all _ _ _ _ ha,hA.perm]⟩

end FctCubeSeven.KleinAlignment

/-!
A linear model of the absolute Galois action on points and words.
The regular comparison point fixes the projective frame by the
three cotangent covariants, even when a different rational point
is chosen as the origin of the descent computation.
-/

namespace FctCubeSeven.Cyclic.Passport
open Matrix Octic Octic.Pull Octic.Flex TripleTrace Family KleinAlignment
open scoped Classical
noncomputable section

theorem word_of {τ : Idx → Idx} (ht : TriangleAction τ) : ∃ w : Word, act w=τ := by
  induction ht with
  | trans a =>
    refine ⟨List.replicate a.val .d,?_⟩
    have hb : ∀ r : ZMod 7, ∀ i : Idx, act (List.replicate r.val .d) i=shift r i :=
      by decide +kernel
    exact funext (hb a)
  | cycle => exact ⟨[.h],funext (fun _ => rfl)⟩
  | invert => exact ⟨[.s],funext (fun _ => rfl)⟩
  | comp _ _ ia ib =>
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    exact ⟨b++a,funext (cat b a)⟩

variable {k : Type} [Field k] [CharZero k]
private theorem six {i : Fin 10} {N : M k} (h : Compatible i N 1) (x : Pull.V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi6 : k)=N.det^2 * H (N *ᵥ incl x) := by
  simpa only [one_pow,one_mul] using transform_six h x

private theorem fourteen {i : Fin 10} {N : M k} (h : Compatible i N 1) (x : Pull.V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi14 : k)=N.det^6 * J (N *ᵥ incl x) := by
  simpa only [one_pow,one_mul] using transform_fourteen h x


omit [CharZero k] in
private theorem scale_compat {i : Fin 10} {N : M k} {ζ a : k}
    {A : M k} {τ : Idx → Idx} (hN : Compatible i N 1) (hA : CompanionCompatible ζ A τ)
    (ha : a^4=1) : Compatible i (a • (A*N)) 1 := by
  intro x
  rw [hN x,smul_mulVec,←mulVec_mulVec]
  simp only [F,Pi.smul_apply,smul_eq_mul,scale4,ha,one_mul,hA.quartic]

private theorem scale_four {i : Fin 10} {N P : M k} {ζ a j:k}
    {A : M k} {τ : Idx → Idx} (hN : Compatible i N 1) (hP : Compatible i P 1)
    (hd : P.det ≠ 0) (hA : CompanionCompatible ζ A τ)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ incl p) j) (ha : a≠0)
    (he : P *ᵥ incl p = a • (A *ᵥ (N *ᵥ incl p))) : a^4=1 := by
  have hh : H (P *ᵥ incl p)=a^6 * H (N *ᵥ incl p) := by
    simp only [he,H,Pi.smul_apply,smul_eq_mul,scale6,hA.six]
  have hj : J (P *ᵥ incl p)=a^14 * J (N *ᵥ incl p) := by
    simp only [he,J,Pi.smul_apply,smul_eq_mul,scale14,hA.fourteen]
  have hs := (six hN p).symm.trans (six hP p)
  rw [hh,←mul_assoc] at hs
  have h6 := mul_right_cancel₀ (show H (N *ᵥ incl p)≠0 from hv.six) hs
  have ht := (fourteen hN p).symm.trans (fourteen hP p)
  rw [hj,←mul_assoc] at ht
  have hj0 : J (N *ᵥ incl p)≠0 := by
    intro h
    have h' : J (N *ᵥ incl p)^3=j*H (N *ᵥ incl p)^7 := hv.ratio
    rw [h,zero_pow (by decide : (3:ℕ)≠0)] at h'
    exact mul_ne_zero hv.nonzero (pow_ne_zero _ hv.six) h'.symm
  have h14 := mul_right_cancel₀ hj0 ht
  rw [show N.det^6=(N.det^2)^3 by ring,h6] at h14
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hd) (pow_ne_zero 14 ha))
  linear_combination h14


theorem transport_word {i : Fin 10} {N P : M k} {ζ j : k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1) (hP : Compatible i P 1)
    (hd : P.det ≠ 0) (p : Pull.V ℚ)
    (hv : Above (N *ᵥ incl p) j) (hw : Above (P *ᵥ incl p) j) :
    ∃ (w : Word) (a:k), a≠0 ∧ P=a • (TripleTrace.mat ζ w*N) := by
  obtain ⟨_,τ,ht,_,he⟩ := fiber_generated ζ hz _ _ _ hv.quartic hv.six hv.ratio
    hw.quartic hw.six hw.ratio hv.nonzero hv.regular
  obtain ⟨w,rfl⟩ := word_of ht
  have hA := TripleTrace.compatible hz w
  obtain ⟨a,ha,hw'⟩ := (hv.compatible hA).rigid hw hz
    (fun i => (he i).trans (hA.perm _ _).symm)
  have h4 := scale_four hN hP hd hA p hv ha hw'
  refine ⟨w,a,ha,anchored hP (scale_compat hN hA h4) hd p hw ?_⟩
  rw [smul_mulVec,←mulVec_mulVec,hw']

def move (N : M k) (σ : k ≃ₐ[ℚ] k) (P : Pull.V k) := N *ᵥ (σ ∘ (N⁻¹ *ᵥ P))

variable {N : M k} (σ τ : k ≃ₐ[ℚ] k)

theorem move_vec (hN : N.det≠0) (x : Pull.V k) : move N σ (N *ᵥ x)=N *ᵥ (σ ∘ x) := by
  rw [move,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN),one_mulVec]

theorem move_anchor (hN : N.det≠0) (x : Pull.V ℚ) :
    move N σ (N *ᵥ incl x)=N *ᵥ incl x := by
  rw [move_vec σ hN]
  exact congrArg (N *ᵥ ·) (funext (fun j => map_ratCast σ (x j)))

theorem move_mul (hN : N.det≠0) (P : Pull.V k) :
    move N σ (move N τ P)=move N (σ*τ) P := by
  exact move_vec σ hN _

theorem move_one (hN : N.det≠0) (P : Pull.V k) : move N 1 P=P := by
  change N *ᵥ (N⁻¹ *ᵥ P)=P
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN),one_mulVec]

theorem map_vec (N : M k) (x : Pull.V ℚ) :
    σ ∘ (N *ᵥ incl x) = N.map σ.toAlgHom.toRingHom *ᵥ incl x := by
  have h : σ.toAlgHom.toRingHom ∘ (incl x : Pull.V k)=incl x :=
    funext (fun j => map_ratCast σ (x j))
  exact (funext (σ.toAlgHom.toRingHom.map_mulVec N (incl x))).trans (congrArg (_ *ᵥ ·) h)

theorem compatible_map {i : Fin 10} (hN : Compatible i N 1) :
    Compatible i (N.map σ.toAlgHom.toRingHom) 1 := by
  intro x
  rw [← map_vec]
  simpa only [F,klein,Function.comp_apply,map_mul,map_add,map_pow,map_one,map_ratCast]
    using congrArg σ (hN x)

theorem word_exists {i : Fin 10} {ζ : k} {j : ℚ}
    (hz : IsPrimitiveRoot ζ 7) (hN : Compatible i N 1) (hd : N.det≠0)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ incl p) (j:k)) :
    ∃ (w : Word) (a : k), a≠0 ∧ ∀ P : Pull.V k,
      σ ∘ P=a • (TripleTrace.mat ζ w *ᵥ move N σ P) := by
  have hd' : (N.map σ.toAlgHom.toRingHom).det≠0 := by
    intro h
    exact (map_ne_zero σ.toAlgHom.toRingHom).mpr hd ((σ.toAlgHom.toRingHom.map_det N).trans h)
  have hp := hv.map σ
  rw [map_ratCast,map_vec] at hp
  obtain ⟨w,a,ha,hw⟩ := transport_word hz hN (compatible_map σ hN) hd' p hv hp
  refine ⟨w,a,ha,?_⟩
  intro P
  let x := N⁻¹ *ᵥ P
  have he : N *ᵥ x=P := by
    rw [show x=N⁻¹ *ᵥ P from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      one_mulVec]
  have hs : σ ∘ (N *ᵥ x)=N.map σ.toAlgHom.toRingHom *ᵥ (σ ∘ x) :=
    funext (σ.toAlgHom.toRingHom.map_mulVec N x)
  rw [he,hw,smul_mulVec,←mulVec_mulVec] at hs
  exact hs

end
end FctCubeSeven.Cyclic.Passport

/-!
The corrected Galois action on all fifty-six elliptic projections.
The actual triangle labels and the degree-zero sums transform together.
No choices of signs for square roots are involved in the comparison.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Seven Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k]

structure Motion (ζ : k) (σ : k ≃ₐ[ℚ] k) (e : Vec k → Vec k) where
  word : Word
  r : ZMod 7
  hr : r≠0
  power : σ ζ=ζ^r.val
  coeff : ∀ P, ∃ d : k, d≠0 ∧ σ ∘ P=d • (mat ζ word *ᵥ e P)

variable {ζ j : k} {v P : Vec k} {e : Vec k → Vec k} {σ : k ≃ₐ[ℚ] k}

def Motion.label (s : Motion ζ σ e) := act s.word ∘ Family.dilation s.r

theorem Motion.label_inj (s : Motion ζ σ e) : Function.Injective s.label := by
  have h : ∀ r : ZMod 7, r≠0 → ∀ i l : Idx, Family.dilation r i=Family.dilation r l → i=l :=
    by decide +kernel
  exact fun i l he => h s.r s.hr i l (act_injective s.word he)

theorem Motion.label_surj (s : Motion ζ σ e) : Function.Surjective s.label :=
  Finite.surjective_of_injective s.label_inj

theorem Motion.labels (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7) (P : Vec k) (i : Idx) :
    σ (atLabel ζ P i)=atLabel ζ (e P) (s.label i) := by
  obtain ⟨d,hd,he⟩ := s.coeff P
  have h : σ (atLabel ζ P i)=atLabel ζ (σ ∘ P) (Family.dilation s.r i) :=
    labels_map ζ hz σ.toRingEquiv P s.r s.power i
  rw [h,he,label_scale_all _ _ _ _ hd,(compatible hz s.word).perm]
  rfl

theorem Motion.clean (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7) (hp : Clean P) :
    Clean (e P) := by
  obtain ⟨d,hd,he⟩ := s.coeff P
  have ht : Clean (σ ∘ P) := clean_map σ.toAlgHom.toRingHom hp
  rw [he] at ht
  simp only [Clean,Pi.smul_apply,smul_eq_mul,scale4,(compatible hz s.word).quartic] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hd)

theorem Motion.away (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    {D : Divisor k} (hD : Away D) : Away (push e D) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hc,hn⟩ := hD _ ha
  refine ⟨s.clean hz hc,?_⟩
  change phi6 (e a.1 0) (e a.1 1) (e a.1 2) ≠ 0
  obtain ⟨d,hd,he⟩ := s.coeff a.1
  have hs : phi6 ((σ ∘ a.1) 0) ((σ ∘ a.1) 1) ((σ ∘ a.1) 2)≠0 := by
    simpa only [phi6,Function.comp_apply,map_mul,map_pow,map_add,map_sub,map_ofNat]
      using (map_ne_zero σ).mpr hn
  rw [he] at hs
  simp only [Pi.smul_apply,smul_eq_mul,scale6,(compatible hz s.word).six] at hs
  exact right_ne_zero_of_mul hs

theorem Motion.project (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hp : Clean P) (i l : Idx) :
    action σ (projection ζ P i l)=projection ζ (e P) (s.label i) (s.label l) := by
  by_cases hi : i=l
  · subst l
    simp [projection]
  let a := code i l
  have h₀ : act a none=i ∧ act a (some 0)=l := Family.index _ _ hi
  have ho := recorded hz hv (s.clean hz hp) (changeWord s.r a++s.word)
  have hm : act (changeWord s.r a) none=Family.dilation s.r i :=
    (change_all a s.r s.hr none).trans (congrArg (Family.dilation s.r) h₀.1)
  have hn : act (changeWord s.r a) (some 0)=Family.dilation s.r l := by
    simpa only [Family.dilation,Option.map_some,zero_mul,h₀.2] using change_all a s.r s.hr (some 0)
  rw [cat,cat,hm,hn] at ho
  obtain ⟨d,hd,he⟩ := s.coeff P
  rw [label,Function.comp_apply,Function.comp_apply,ho,projection,ite_eq_right hi,
    map_value σ (word_ok hz hp a),map_mat,s.power,←change_mat ζ hz s.r s.hr,he,
    mulVec_smul,mulVec_mulVec,←mat_append,rescale (word_ok hz (s.clean hz hp) _) hd]

theorem Motion.period (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) {D : Divisor k} (hD : valid D) (i l : Idx) :
    action σ (periods ζ D i l)=periods ζ (push e D) (s.label i) (s.label l) := by
  rw [periods,periods,total_map,total_push]
  exact total_eq _ _ _ (fun p hp => s.project hz hv (hD _ hp).1 i l)

private theorem map_torsion (σ : k ≃ₐ[ℚ] k) (P : (E k).Point) :
    σ (torsionX P)=torsionX (action σ P) := by
  cases P with
  | zero =>
    rw [←WeierstrassCurve.Affine.Point.zero_def,map_zero]
    exact map_zero σ
  | some x y p =>
    obtain ⟨q,hq⟩ := on_some σ p
    rw [hq,torsionX,torsionX,map_sub,map_ofNat]

theorem Motion.dpair (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) {D : Divisor k} (hD : valid D) (i l : Idx) (hi : i≠l) :
    σ (Special.dpair ζ i l D)=Special.dpair ζ (s.label i) (s.label l) (push e D) := by
  have h (f : Vec k → k) : σ (mulAt f D)=mulAt (fun P => σ (f P)) D := by
    simp only [mulAt,map_list_prod,List.map_map,Function.comp_def,apply_ite σ,map_inv₀]
  rw [Special.dpair,Special.dpair,mulAt_image,mulAt_image,prod_push,h]
  apply mulAt_equal
  intro p hp
  have hs := s.project hz hv (hD _ hp).1 i l
  rw [projection,projection,ite_eq_right hi,ite_eq_right (s.label_inj.ne hi)] at hs
  rw [map_torsion,hs]

theorem motions (hz : IsPrimitiveRoot ζ 7) {i : Fin 10} {N : Pull.M k} {q : ℚ}
    (hN : Pull.Compatible i N 1) (hd : N.det≠0) (p : Pull.V ℚ)
    (hv : Above (N *ᵥ Pull.incl p) (q:k)) (σ : k ≃ₐ[ℚ] k) :
    Nonempty (Motion ζ σ (Passport.move N σ)) := by
  obtain ⟨w,d,h,he⟩ := Passport.word_exists σ hz hN hd p hv
  obtain ⟨r,hr,hσ⟩ := cyclotomic_power ζ hz σ.toRingEquiv
  exact ⟨⟨w,r,hr,hσ,fun P => ⟨d,h,he P⟩⟩⟩

end
end FctCubeSeven.Cyclic.Special

/-!
Transport of the geometric specializations and of a marked rational
function under the corrected semilinear action. In the ambient field
only the constant-field embedding is changed.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Seven Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex KleinDiv.Fibre
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k] {e : Vec k → Vec k}
    {ζ j : k} {v P Q Z : Vec k} {f : Vec k → k} {σ : k ≃ₐ[ℚ] k}

def Motion.pullback (s : Motion ζ σ e) (P : Vec k) :=
  σ.symm ∘ (mat ζ s.word *ᵥ P)

def Motion.conjugate (s : Motion ζ σ e) (f : Vec k → k) (P : Vec k) := σ (f (s.pullback P))

theorem Motion.pull_spec (s : Motion ζ σ e) (P : Vec k) :
    σ ∘ s.pullback P = mat ζ s.word *ᵥ P := by
  funext i
  exact σ.apply_symm_apply _

theorem Motion.conjugate_spec (s : Motion ζ σ e) (hf : invariant f)
    {d : k} (hd : d≠0) (he : σ ∘ P=d • (mat ζ s.word *ᵥ Q)) :
    s.conjugate f Q=σ (f P) := by
  have h : P=σ.symm d • s.pullback Q := by
    funext i
    apply σ.injective
    rw [Pi.smul_apply,smul_eq_mul,map_mul,σ.apply_symm_apply]
    exact (congrFun he i).trans (congrArg (d*·) (congrFun (s.pull_spec Q) i).symm)
  rw [h,hf _ ((map_ne_zero σ.symm).mpr hd)]
  rfl

theorem Motion.on_mark (s : Motion ζ σ e) (hf : invariant f) (P : Vec k) :
    s.conjugate f (e P)=σ (f P) := by
  obtain ⟨d,hd,he⟩ := s.coeff P
  exact s.conjugate_spec hf hd he

theorem Motion.invariant (s : Motion ζ σ e) (hf : Special.invariant f) :
    Special.invariant (s.conjugate f) := by
  intro d hd P
  have he : s.pullback (d • P)=σ.symm d • s.pullback P := by
    simp only [pullback,mulVec_smul]
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  simp only [conjugate,he,hf _ ((map_ne_zero σ.symm).mpr hd)]

theorem Motion.corner (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7) (hp : Corner P) :
    Corner (s.pullback P) := by
  refine ⟨clean_map σ.symm.toAlgHom.toRingHom (word_ok hz hp.1 s.word),?_,?_⟩
  · intro h
    have hs := s.pull_spec P
    rw [h] at hs
    exact (word_transport (RingHom.id k) hz s.word).target_ne hp.2.1
      (hs.symm.trans (by funext i; exact map_zero σ))
  have he := (compatible hz s.word).six P
  have h0 := he.trans hp.2.2
  simpa only [pullback,phi6,Function.comp_apply,map_sub,map_add,map_pow,map_mul,
    map_ofNat,map_zero] using congrArg σ.symm h0

theorem Motion.evaluation (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hf : Special.invariant f) (i : Idx) :
    eAt ζ (s.conjugate f) (s.label i) = σ (eAt ζ f i) := by
  let w := changeWord s.r (front i) ++ s.word
  have hi : act (front i) none=i := (by decide +kernel : ∀ i : Idx, act (front i) none=i) i
  have ht : act w none = s.label i := by
    have hh : act (changeWord s.r (front i)) none = Family.dilation s.r i :=
      (change_all _ _ s.hr none).trans (congrArg (Family.dilation s.r) hi)
    rw [show w=changeWord s.r (front i) ++ s.word from rfl,cat,hh]
    rfl
  have he (T : Vec k) (hT : σ ∘ T=T) :
      s.conjugate f ((mat ζ w)⁻¹ *ᵥ T) = σ (f ((mat ζ (front i))⁻¹ *ᵥ T)) := by
    apply s.conjugate_spec hf (d:=1) one_ne_zero
    rw [one_smul]
    apply mulVec_injective_iff_isUnit.mpr (compatible hz (changeWord s.r (front i))).unit
    rw [mulVec_mulVec ((mat ζ w)⁻¹ *ᵥ T),←mat_append]
    have h1 := (word_transport (RingHom.id k) hz w).ab
    have h2 := (word_transport (RingHom.id k) hz (front i)).ab
    change mat ζ (changeWord s.r (front i)) *ᵥ _ =
      mat ζ w *ᵥ ((mat ζ w)⁻¹ *ᵥ T)
    rw [mulVec_mulVec T,h1,one_mulVec,change_mat ζ hz s.r s.hr,←s.power,←map_mat,
      mulVec_mulVec T,h2,one_mulVec,hT]
  have ha : σ ∘ axis k=axis k := by funext l; fin_cases l <;> simp [axis]
  have hb {P : Vec k} (h : σ ∘ P=P) : σ ∘ rot P=rot P := by
    change σ.toAlgHom.toRingHom ∘ rot P=rot P
    rw [←rot_map]
    exact congrArg rot h
  rw [←ht,←triangle_eq hz hv (s.invariant hf) w]
  simp only [eAt,triangle,orbitProd,he _ ha,he _ (hb ha),he _ (hb (hb ha)),map_mul]

variable {ι : k →+* L} {V : ValuationSubring L} {u : Vec L}

omit [CharZero k] in
private theorem scale_distance (hV : Base ι V) (d : k) (hd : d≠0) :
    KDist V.valuation ι u (d • P)=KDist V.valuation ι u P := by
  have he (i l : Fin 3) :
      V.valuation (u i*ι (d*P l)-u l*ι (d*P i)) = V.valuation (u i*ι (P l)-u l*ι (P i)) := by
    rw [map_mul ι,map_mul ι,show u i*(ι d*ι (P l))-u l*(ι d*ι (P i))=
      ι d*(u i*ι (P l)-u l*ι (P i)) by ring,V.valuation.map_mul,hV d hd,one_mul]
  simp only [KDist,Pi.smul_apply,smul_eq_mul,he]

variable [CharZero L]

theorem Motion.distance (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7) (hV : Base ι V)
    {d : k} (hd : d≠0) (he : σ ∘ P=d • (mat ζ s.word *ᵥ Q)) :
    KDist V.valuation (ι.comp σ.toAlgHom.toRingHom) ((mat ζ s.word).map ι *ᵥ u) P =
      KDist V.valuation ι u Q := by
  change KDist V.valuation ι ((mat ζ s.word).map ι *ᵥ u) (σ ∘ P) = _
  rw [he,scale_distance hV _ hd,distance_move _ _ hV _ _ (word_transport ι hz s.word).ba]

theorem Motion.realizes (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7) (hZ : e Z=Z ∨ Corner Z)
    {D : Divisor k} {n : ℕ} (hf : Realizes L Z D n f) :
    Realizes L Z (push e D) n (s.conjugate f) := by
  have dich (P : Vec k) (h : Corner P ∨ P=Z) : Corner P ∨ P=Z ∧ e Z=Z := by
    rcases h with h|rfl
    · exact .inl h
    exact hZ.elim (fun he => .inr ⟨rfl,he⟩) Or.inl
  have nz : ∀ P, Corner P ∨ P=Z → s.conjugate f P≠0 := by
    intro P hP
    rcases dich _ hP with hc|⟨rfl,hZ⟩
    · exact (map_ne_zero σ).mpr (hf.2.1 _ (.inl (s.corner hz hc)))
    rw [←hZ,s.on_mark hf.1]
    exact (map_ne_zero σ).mpr (hf.2.1 _ (.inr rfl))
  refine ⟨s.invariant hf.1,nz,?_⟩
  intro ι
  let ι' := ι.comp σ.toAlgHom.toRingHom
  let R := fun u : Vec L => (mat ζ s.word).map ι *ᵥ u
  have base' {V : ValuationSubring L} (hV : Base ι V) : Base ι' V :=
    fun a ha => hV (σ a) ((map_ne_zero σ).mpr ha)
  have clean' {u : Vec L} (hu : Clean u) : Clean (R u) := by
    simp only [R,mapped_word]
    exact word_ok (hz.map_of_injective ι.injective) hu _
  have moves' {u : Vec L} (hn : Moves ι u) : Moves ι' (R u) := by
    intro P d h
    exact hn.act (word_transport ι hz s.word).ba (σ ∘ P) d h
  obtain ⟨F,hF,nF,dF⟩ := hf.2.2 ι'
  refine ⟨fun u => F (R u),?_,fun u hu hn => nF _ (clean' hu) (moves' hn),?_⟩
  · intro P hp V hV u hu hn hk
    rcases dich _ hp with hc|⟨heq,hZ⟩
    · apply hF (s.pullback P) (.inl (s.corner hz hc)) V (base' hV) _ (clean' hu) (moves' hn)
      exact (s.distance (u:=u) (P:=s.pullback P) (Q:=P) hz hV one_ne_zero
        (by rw [one_smul,s.pull_spec])).trans_lt hk
    subst P
    obtain ⟨d,hd,he⟩ := s.coeff Z
    rw [hZ] at he
    rw [s.conjugate_spec hf.1 hd he]
    apply hF Z (.inr rfl) V (base' hV) _ (clean' hu) (moves' hn)
    exact (s.distance hz hV hd he).trans_lt hk
  intro V hV u hu hn
  have hd : KDist V.valuation ι' (R u) = fun P => KDist V.valuation ι u (e P) := by
    funext P
    obtain ⟨d,hd,he⟩ := s.coeff P
    exact s.distance hz hV hd he
  rw [prod_push,dF _ (base' hV) _ (clean' hu) (moves' hn),hd]

end
end FctCubeSeven.Cyclic.Special

/-!
Geometric two-divisibility of the elliptic quotient. The quartic
for the first coordinate is the square of the numerator of the
radical character minus four times the elliptic cubic times X-7.
-/
namespace FctCubeSeven.Cyclic.Special

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

private theorem quartic_half (a : k) :
    ∃ x y : k, (E k).Nonsingular x y ∧ y≠0 ∧
      (((x-7)^2-112)/(2*y))^2=a-7 := by
  let p : Polynomial k := ((Polynomial.X-7)^2-112)^2-
    4*(Polynomial.X^3-35*Polynomial.X-98)*C (a-7)
  have hd : p.natDegree=4 := by unfold p; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [hd];decide))
  have hq : ((x-7)^2-112)^2-4*(x^3-35*x-98)*(a-7)=0 := by
    simpa only [IsRoot,p,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_ofNat] using hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-35*x-98) (by decide : 0<(2:ℕ))
  have hn : y≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hy
    rw [←hy,mul_zero,zero_mul,sub_zero,sq_eq_zero_iff] at hq
    have hh : x= -7/2 := by linear_combination (-hy - (x+14)*hq)/224
    rw [hh] at hq
    norm_num at hq
  have hΔ : (E k).Δ ≠ 0 := by norm_num [E,Δ,b₂,b₄,b₆,b₈]
  refine ⟨x,y,?_,hn,?_⟩
  · apply (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    rw [equation_iff]
    dsimp only [E]
    linear_combination hy
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hn))]
  linear_combination hq - 4*(a-7)*hy

theorem two_surjective (P : (E k).Point) : ∃ Q : (E k).Point, (2:ℕ) • Q=P := by
  cases P with
  | zero => exact ⟨0,smul_zero _⟩
  | some a b p =>
    obtain ⟨x,y,q,hy,he⟩ := quartic_half a
    let Q := Point.some _ _ q
    have hn : y≠(E k).negY x y := by
      intro h
      dsimp only [E,negY] at h
      exact hy (by linear_combination h/2)
    have ht : torsionX ((2:ℕ)•Q)=a-7 := (radical_sq Q).symm.trans he
    have hsame : ((2:ℕ)•Q).xRep=(Point.some _ _ p).xRep := by
      dsimp only [Q] at ht ⊢
      rw [two_smul,Point.add_self_of_Y_ne hn] at ht ⊢
      rw [torsionX] at ht
      have h := congrArg (· + 7) ht
      simp only [sub_add_cancel] at h
      exact congrArg (fun t:k => ![t,1]) h
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hsame with h|h
    · exact ⟨Q,h⟩
    exact ⟨-Q,by rw [smul_neg,h,neg_neg]⟩

end FctCubeSeven.Cyclic.Special

/-!
Moving the support away from the complete finite orbit of the anchor.
Each elliptic fibre that can meet this orbit lies over one of the
fifty-six ordered projections of the anchor.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex KleinDiv.Fibre Filter
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k]
    {ζ j : k} {v Z P : Vec k} {D D' : Divisor k}

def Apart (ζ : k) (Z P : Vec k) : Prop :=
  ∀ i l h t : Idx, i≠l → h≠t → projection ζ P i l ≠ projection ζ Z h t

def separated (ζ : k) (Z : Vec k) (D : Divisor k) : Prop :=
  Away D ∧ ∀ p∈D, Apart ζ Z p.1

theorem separated.minus (hd : separated ζ Z D) (hd' : separated ζ Z D') :
    separated ζ Z (minus D D') :=
  ⟨hd.1.minus hd'.1,all_minus (F:=Apart ζ Z) hd.2 hd'.2⟩

theorem separated.append (hd : separated ζ Z D) (hd' : separated ζ Z D') :
    separated ζ Z (D++D') := by
  constructor
  · intro p hp
    exact (List.mem_append.mp hp).elim (hd.1 p) (hd'.1 p)
  intro p hp
  exact (List.mem_append.mp hp).elim (hd.2 p) (hd'.2 p)

private theorem apart_word (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hp : Clean P) (ha : Apart ζ Z P) (a b : Word) :
    value (mat ζ b *ᵥ P) ≠ value (mat ζ a *ᵥ Z) := by
  rw [←recorded hz hv hp b,←recorded hz hv hZ a]
  have hi : (none:Idx)≠some 0 := by decide
  exact ha _ _ _ _ ((act_injective b).ne hi) ((act_injective a).ne hi)

private theorem undo_mat (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (a : Word) :
    ∃ d : k, d≠0 ∧ mat ζ (undo a)=d • (mat ζ a)⁻¹ := by
  have hs : serial (undo a++a)=serial [] := by
    simp only [serial,cat,undo_right,act]
  obtain ⟨d,hd,h⟩ := mat_eq hz hv _ _ hs
  rw [mat_append,mat] at h
  have he := congrArg (fun B => B*(mat ζ a)⁻¹) h
  change mat ζ (undo a)*mat ζ a*(mat ζ a)⁻¹ = (d • (1:Mat k))*(mat ζ a)⁻¹ at he
  rw [Matrix.mul_assoc,(word_transport (RingHom.id k) hz a).ab,Matrix.mul_one,
    smul_mul_assoc,one_mul] at he
  exact ⟨d,hd,he⟩

theorem separated.off (hd : separated ζ Z D)
    (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z) : off ζ Z D := by
  refine ⟨hd.1,?_⟩
  intro a b p hp
  have hh := apart_word hz hv hZ (hd.1 _ hp).1 (hd.2 _ hp) (undo a) b
  obtain ⟨d,hd',he⟩ := undo_mat hz hv a
  rwa [he,smul_mulVec,value_invariant _ hd'] at hh

def Clear (ζ : k) (Z : Vec k) (Q : (E k).Point) : Prop :=
  Sharp Q ∧ ∀ i l, Q≠projection ζ Z i l

theorem cofinite_clear (ζ : k) (Z : Vec k) :
    ∀ᶠ Q : (E k).Point in cofinite, Clear ζ Z Q := by
  have he : ∀ᶠ Q : (E k).Point in cofinite, ∀ i l, Q≠projection ζ Z i l := by
    exact eventually_all.mpr (fun i => eventually_all.mpr
      (fun l => eventually_cofinite_ne (projection ζ Z i l)))
  exact cofinite_sharp.and he

private theorem orbit_bad (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hZ : Clean Z) (hP : Clean P) (ha : Clear ζ Z (value P)) (a b : Word) :
    value (mat ζ b *ᵥ P) ≠ value (mat ζ a *ᵥ Z) := by
  intro h
  have hp0 : P≠0 := by
    rintro rfl
    have h₀ := (sharp_iff hP).mp ha.1
    exact h₀ (by simp [phi6])
  have nz (w : Word) {Q : Vec k} (h : Q≠0) : mat ζ w *ᵥ Q ≠ 0 :=
    (word_transport (RingHom.id k) hz w).target_ne h
  by_cases hz0 : Z=0
  · rw [hz0,mulVec_zero] at h
    rw [value_eq (word_ok hz hP b),value_eq (show Clean (0:Vec k) by simp [Clean,klein]),
      image_infty _ (by simp)] at h
    have H := (sharp_iff (word_ok hz hP b)).mpr (by
      rw [(compatible hz b).six]
      exact (sharp_iff hP).mp ha.1)
    exact H.finite ((value_eq (word_ok hz hP b)).trans h)
  rw [value_eq (word_ok hz hP b),value_eq (word_ok hz hZ a)] at h
  obtain ⟨d,hd,he⟩ := orbit_cases (u:=mat ζ a *ᵥ Z) (w:=mat ζ b *ᵥ P)
    (fiber (word_ok hz hZ a) (word_ok hz hP b) (components.mp (nz a hz0))
      (components.mp (nz b hp0)) h.symm)
  obtain ⟨c,hc⟩ : ∃ c : Word, mat ζ b *ᵥ P=d • (mat ζ c *ᵥ Z) := by
    rcases he with he|he|he
    · exact ⟨a,he⟩
    · refine ⟨.h::a,?_⟩
      rw [mat,gen,←mulVec_mulVec,cycle_vec]
      exact he
    · refine ⟨.k::a,?_⟩
      rw [mat,gen,←mulVec_mulVec,←mulVec_mulVec,cycle_vec,cycle_vec]
      exact he
  let w := undo b++c
  apply ha.2 (act w none) (act w (some 0))
  rw [recorded hz hv hZ w]
  obtain ⟨r,hr,hr'⟩ := undo_mat hz hv b
  have hb := (word_transport (RingHom.id k) hz b).ba
  have he' := congrArg (fun Q => (mat ζ b)⁻¹ *ᵥ Q) hc
  change (mat ζ b)⁻¹ *ᵥ (mat ζ b *ᵥ P) = (mat ζ b)⁻¹ *ᵥ (d • (mat ζ c *ᵥ Z)) at he'
  rw [mulVec_mulVec P,hb,one_mulVec,mulVec_smul] at he'
  rw [show w=undo b++c from rfl,mat_append,←mulVec_mulVec,hr',smul_mulVec,
    value_invariant _ hr,he',value_invariant _ hd]

theorem Clear.move (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hZ : Clean Z) (hP : Clean P) (ha : Clear ζ Z (value P)) (a : Word) :
    Clean (mat ζ a *ᵥ P) ∧
    phi6 ((mat ζ a *ᵥ P) 0) ((mat ζ a *ᵥ P) 1) ((mat ζ a *ᵥ P) 2)≠0 ∧
    Apart ζ Z (mat ζ a *ᵥ P) := by
  refine ⟨word_ok hz hP a,?_,?_⟩
  · rw [(compatible hz a).six]
    exact (sharp_iff hP).mp ha.1
  intro i l h t hi ht
  rw [projection,projection,ite_eq_right hi,ite_eq_right ht,mulVec_mulVec,←mat_append]
  exact orbit_bad hz hv hZ hP ha _ _

end
end FctCubeSeven.Cyclic.Special

/-!
Moving and taking halves in the image of the fifty-six projections.
One does not assume that either the quartic or its Jacobian has a
group law in the library. The cubic correspondences are evaluated
as homomorphisms on the actual elliptic quotient, then assembled
with the Klein group-ring relation.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Family FctCubeSeven.Cyclic.Norm TripleTrace Octic Octic.Flex KleinDiv.Fibre Filter
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] {ζ j : k} {v P Q Z : Vec k}
    {D D' : Divisor k} {n : ℕ}

abbrev Period (k : Type) [Field k] := Idx → Idx → (E k).Point

theorem periods_append (ζ : k) (D D' : Divisor k) :
    periods ζ (D++D')=periods ζ D+periods ζ D' :=
  funext fun _ => funext fun _ => total_append _ _ _

theorem periods_minus (ζ : k) (D D' : Divisor k) :
    periods ζ (minus D D')=periods ζ D-periods ζ D' :=
  funext fun _ => funext fun _ => total_minus _ _ _

theorem periods_triple (ζ : k) (D : Divisor k) :
    periods ζ (triple D)=(3:ℕ) • periods ζ D :=
  funext fun _ => funext fun _ => total_triple _ _

theorem periods_nil (ζ : k) : periods ζ []=0 := by
  funext i l
  simp [periods,total,signedSum,push]

theorem periods_cons (ζ : k) (P : Vec k) (b : Bool) (D : Divisor k) :
    periods ζ ((P,b)::D)=(if b then projection ζ P else -projection ζ P)+periods ζ D := by
  funext i l
  cases b <;> simp [periods,total,push,signedSum]

def Captured (ζ : k) (Z : Vec k) (n : ℕ) (X : Period k) : Prop :=
  ∃ D : Divisor k, separated ζ Z D ∧ KleinDiv.Fibre.weight D=0 ∧ n • periods ζ D=X

variable {X Y : Period k}

theorem Captured.zero (ζ : k) (Z : Vec k) (n : ℕ) : Captured ζ Z n 0 := by
  refine ⟨[],⟨by simp [Away],by simp⟩,by simp [KleinDiv.Fibre.weight],?_⟩
  rw [periods_nil,smul_zero]

theorem Captured.add (hx : Captured ζ Z n X) (hy : Captured ζ Z n Y) :
    Captured ζ Z n (X+Y) := by
  obtain ⟨D,hD,hd,rfl⟩ := hx
  obtain ⟨F,hF,hf,rfl⟩ := hy
  refine ⟨D++F,hD.append hF,?_,?_⟩
  · simpa only [KleinDiv.Fibre.weight,List.map_append,List.sum_append]
      using (show KleinDiv.Fibre.weight D+KleinDiv.Fibre.weight F=0 by rw [hd,hf,zero_add])
  rw [periods_append,smul_add]

theorem Captured.sub (hx : Captured ζ Z n X) (hy : Captured ζ Z n Y) :
    Captured ζ Z n (X-Y) := by
  obtain ⟨D,hD,hd,rfl⟩ := hx
  obtain ⟨F,hF,hf,rfl⟩ := hy
  exact ⟨minus D F,hD.minus hF,by rw [weight_minus,hd,hf,sub_zero],
    by rw [periods_minus,smul_sub]⟩

def cloud (ζ : k) (a : Word) (P : Vec k) : Divisor k :=
  [(mat ζ a *ᵥ P,true),(mat ζ a *ᵥ rot P,true),(mat ζ a *ᵥ rot (rot P),true)]

omit [CharZero k] in
theorem cloud_weight (ζ : k) (a : Word) (P : Vec k) : KleinDiv.Fibre.weight (cloud ζ a P)=3 := by
  norm_num [KleinDiv.Fibre.weight,cloud]

theorem cloud_periods (ζ : k) (a : Word) (P : Vec k) :
    periods ζ (cloud ζ a P)=projection ζ (mat ζ a *ᵥ P)+
      projection ζ (mat ζ a *ᵥ rot P)+projection ζ (mat ζ a *ᵥ rot (rot P)) := by
  simp only [cloud,periods_cons,ite_true,periods_nil,add_zero,add_assoc]

private theorem cloud_clear (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hZ : Clean Z) (hP : Clean P) (ha : Clear ζ Z (value P)) (a : Word) :
    separated ζ Z (cloud ζ a P) := by
  have h₀ := ha.move hz hv hZ hP a
  have h₁ := ha.move hz hv hZ hP (a++[.h])
  have h₂ := ha.move hz hv hZ hP (a++[.k])
  simp only [mat_append,mat,gen,mul_one,←mulVec_mulVec,cycle_vec] at h₁ h₂
  constructor
  · intro p hp
    simp only [cloud,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨h₀.1,h₀.2.1⟩
    · exact ⟨h₁.1,h₁.2.1⟩
    · exact ⟨h₂.1,h₂.2.1⟩
  intro p hp
  simp only [cloud,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact h₀.2.2
  · exact h₁.2.2
  · exact h₂.2.2

variable [IsAlgClosed k]

private theorem cloud_diff (hz : IsPrimitiveRoot ζ 7)
    (hp : Clean P) (hn : P≠0) (hq : Clean Q) (hm : Q≠0)
    (a : Word) (i l : Idx) (hi : i≠l) :
    traceHom hz (code i l++a) (value P-value Q) =
    periods ζ (cloud ζ a P) i l-periods ζ (cloud ζ a Q) i l := by
  rw [trace_diff hz _ hp hn hq hm,cloud_periods,cloud_periods]
  simp only [mat_append,←mulVec_mulVec,Pi.add_apply,projection,ite_eq_right hi]

private theorem mobile_cloud (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hs : ∀ p : (E k).Point, ∃ q : (E k).Point, n • q=p)
    (hp : Clean P) (hn : P≠0) (hq : Clean Q) (hm : Q≠0) (a : Word) :
    Captured ζ Z n (periods ζ (cloud ζ a P)-periods ζ (cloud ζ a Q)) := by
  obtain ⟨p,he⟩ := hs (value P-value Q)
  have hh : Function.Injective (fun q : (E k).Point => q+p) := fun _ _ h => add_right_cancel h
  have : Infinite (E k).Point := infinite_points
  have hc := cofinite_clear ζ Z
  obtain ⟨q,hq',hr'⟩ := (hc.and (hh.tendsto_cofinite.eventually hc)).exists
  obtain ⟨r,hR,nR,eR⟩ := lift (q+p)
  obtain ⟨s,hS,nS,eS⟩ := lift q
  have r₁ := cloud_clear hz hv hZ hR (by rw [eR];exact hr') a
  have s₁ := cloud_clear hz hv hZ hS (by rw [eS];exact hq') a
  refine ⟨minus (cloud ζ a r) (cloud ζ a s),r₁.minus s₁,?_,?_⟩
  · rw [weight_minus,cloud_weight,cloud_weight,sub_self]
  rw [periods_minus]
  funext i l
  simp only [Pi.smul_apply,Pi.sub_apply]
  by_cases hi : i=l
  · subst l
    rw [periods_diag,periods_diag,periods_diag,periods_diag,sub_self,smul_zero]
  rw [←cloud_diff hz hR nR hS nS _ _ _ hi,←cloud_diff hz hp hn hq hm _ _ _ hi,
    ←map_nsmul,eR,eS,add_sub_cancel_left,he]

private theorem mobile_orbits (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hs : ∀ p : (E k).Point, ∃ q : (E k).Point, n • q=p)
    (hp : Clean P) (hn : P≠0) (hq : Clean Q) (hm : Q≠0) (a b : Word) :
    Captured ζ Z n (orbitSum ζ P (projection ζ) a b-orbitSum ζ Q (projection ζ) a b) := by
  have hw := word_transport (RingHom.id k) hz b
  have h := mobile_cloud hz hv hZ hs (hw.target _ hp) (hw.target_ne hn)
    (hw.target _ hq) (hw.target_ne hm) a
  simp only [orbitSum,cycle_vec,cloud_periods] at h ⊢
  exact h

private theorem stack_edges {A : Type} [AddCommGroup A] (C : A → Prop)
    (ha : ∀ {x y}, C x → C y → C (x+y))
    (hs : ∀ {x y}, C x → C y → C (x-y))
    (f g : Word → Word → A) (h : ∀ a b, C (f a b-g a b)) :
    C ((TripleTrace.pos f-TripleTrace.neg f)-(TripleTrace.pos g-TripleTrace.neg g)) := by
  have join {x y z t : A} (h1 : C (x-z)) (h2 : C (y-t)) : C ((x+y)-(z+t)) := by
    rw [←sub_add_sub_comm]
    exact ha h1 h2
  rw [sub_sub_sub_comm]
  apply hs
  · unfold TripleTrace.pos
    repeat' first | exact h _ _ | apply join
  unfold TripleTrace.neg
  repeat' first | exact h _ _ | apply join

set_option maxHeartbeats 600000 in
theorem mobile_edge (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hs : ∀ p : (E k).Point, ∃ q : (E k).Point, n • q=p)
    (hp : Clean P) (hn : P≠0) (hq : Clean Q) (hm : Q≠0) :
    Captured ζ Z n ((3:ℕ) • (projection ζ P-projection ζ Q)) := by
  have hscale (d : k) (hd : d≠0) (P : Vec k) :
      projection ζ (d • P)=projection ζ P := by
    funext i l
    simp only [projection,mulVec_smul,value_invariant d hd]
  have hab := mobile_orbits hz hv hZ hs hp hn hq hm
  rw [smul_sub,←universal hz hv _ _ hscale,←universal hz hv Q _ hscale]
  exact stack_edges (Captured ζ Z n) (fun a b => a.add b) (fun a b => a.sub b)
    (orbitSum ζ P (projection ζ)) (orbitSum ζ Q (projection ζ)) hab

private theorem mobile_sum (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hnZ : Z≠0) (hs : ∀ p : (E k).Point, ∃ q : (E k).Point, n • q=p)
    (hd : valid D) : Captured ζ Z n
      ((3:ℕ) • (periods ζ D-KleinDiv.Fibre.weight D • projection ζ Z)) := by
  induction D with
  | nil =>
    rw [periods_nil,show KleinDiv.Fibre.weight ([] : Divisor k)=0 by rfl,zero_smul,sub_self,smul_zero]
    exact Captured.zero _ _ _
  | cons p D ih =>
    obtain ⟨P,b⟩ := p
    obtain ⟨⟨hp,hn⟩,ht⟩ := valid_cons.mp hd
    have he := mobile_edge hz hv hZ hs hp hn hZ hnZ
    have hw : KleinDiv.Fibre.weight ((P,b)::D) = (if b then (1:ℤ) else -1)+KleinDiv.Fibre.weight D := by
      simp only [KleinDiv.Fibre.weight,List.map_cons,List.sum_cons]
    rw [periods_cons,hw,add_smul]
    cases b
    · simp only [Bool.false_eq_true,ite_false,neg_smul,one_smul]
      convert (ih ht).sub he using 1
      abel
    · simp only [ite_true,one_smul]
      convert he.add (ih ht) using 1
      abel

theorem mobile (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hnZ : Z≠0) (hd : valid D) (hw : KleinDiv.Fibre.weight D=0) :
    ∃ D' : Divisor k, separated ζ Z D' ∧ KleinDiv.Fibre.weight D'=0 ∧ periods ζ D'=(3:ℕ) • periods ζ D := by
  have hh := mobile_sum hz hv hZ hnZ (n:=1) (fun p => ⟨p,one_smul _ p⟩) hd
  rw [hw,zero_smul,sub_zero] at hh
  obtain ⟨D',ha,hb,hc⟩ := hh
  exact ⟨D',ha,hb,by rwa [one_smul] at hc⟩

theorem half_mobile (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hZ : Clean Z)
    (hnZ : Z≠0) (hd : valid D) (hw : KleinDiv.Fibre.weight D=0) :
    ∃ D' : Divisor k, separated ζ Z D' ∧ KleinDiv.Fibre.weight D'=0 ∧
      (2:ℕ) • periods ζ D'=(3:ℕ) • periods ζ D := by
  have hh := mobile_sum hz hv hZ hnZ two_surjective hd
  rwa [hw,zero_smul,sub_zero] at hh

end
end FctCubeSeven.Cyclic.Special

/-!
The subgroup of the ordered elliptic projections represented by
degree zero geometric divisors and the multiplicative lifting datum
for the Kummer construction on that subgroup.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] {ζ : k} {X Y : Idx → Idx → (E k).Point}

def effective (ζ : k) (X : Idx → Idx → (E k).Point) : Prop :=
  ∃ D : Divisor k, valid D ∧ KleinDiv.Fibre.weight D=0 ∧ periods ζ D=X

def SquareLift {Γ : Type} (ρ : Γ → k ≃ₐ[ℚ] k) (o : Γ → Idx → Idx)
    (X W : Idx → Idx → (E k).Point) (d : Idx → Idx → k) : Prop :=
  (2:ℕ) • W=X ∧ ∃ u : Idx → Idx → k,
    (∀ i, u i i=1) ∧ (∀ i l j, u i l*u l j=u i j) ∧
    (∀ i j, i≠j → u i j^2=d i j) ∧
    ∀ g i j, ρ g (u i j)=character (Seven.action (ρ g) (W i j)-W (o g i) (o g j))*
      u (o g i) (o g j)

theorem effective.zero (ζ : k) : effective ζ 0 := by
  refine ⟨[],by simp [valid],by simp [KleinDiv.Fibre.weight],?_⟩
  funext i l
  simp [periods,total,signedSum,push]

theorem effective.sub (hx : effective ζ X) (hy : effective ζ Y) : effective ζ (X-Y) := by
  obtain ⟨D,hD,hd,rfl⟩ := hx
  obtain ⟨B,hB,hb,rfl⟩ := hy
  exact ⟨minus D B,all_minus (F:=fun P : Vec k => Clean P ∧ P≠0) hD hB,
    by rw [weight_minus,hd,hb,sub_zero],funext fun _ => funext fun _ => total_minus _ _ _⟩

theorem effective.neg (hx : effective ζ X) : effective ζ (-X) := by
  simpa only [zero_sub] using (effective.zero ζ).sub hx

theorem effective.add (hx : effective ζ X) (hy : effective ζ Y) : effective ζ (X+Y) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

theorem effective.nsmul (hx : effective ζ X) (n : ℕ) : effective ζ (n • X) := by
  induction n with
  | zero => rw [zero_smul]; exact effective.zero ζ
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

end
end FctCubeSeven.Cyclic.Special

/-!
An exact identity for each row of the ordered elliptic projections.
This is an equality of group-valued coordinates on the geometric
divisors, before taking any tangent-space approximation.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Cyclic Cyclic.Family Cyclic.Special TripleTrace Octic Octic.Flex Matrix KleinDiv.Fibre
open FctCubeSeven.Cyclic.Norm (traceHom traceAt trace_lift outputs rot)
open scoped Classical

variable {A T : Type} [AddCommGroup A]

theorem total_additive (f g : T → A) (D : List (T × Bool)) :
    total f D + total g D = total (fun p => f p + g p) D := by
  induction D with
  | nil => simp [total,push,signedSum]
  | cons p D ih =>
    simp only [total,push,signedSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [←ih]
    rw [add_add_add_comm]
    split <;> simp [add_comm]

theorem total_const (a : A) (D : List (T × Bool)) :
    total (fun _ => a) D=KleinDiv.Fibre.weight D • a := by
  induction D with
  | nil => simp [total,push,signedSum,KleinDiv.Fibre.weight]
  | cons p D ih =>
    simp only [total,push,signedSum,List.map_cons,List.sum_cons,KleinDiv.Fibre.weight] at ih ⊢
    rw [ih,add_smul]
    split <;> simp

variable {k : Type} [Field k] [CharZero k] {ζ j : k} {x : Fin 3 → k}

theorem periods_flip (hz : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (D : Divisor k) (hd : valid D) (hw : KleinDiv.Fibre.weight D=0) (i l : Idx) :
    periods ζ D i l = -periods ζ D l i := by
  by_cases hi : l=i
  · subst l
    rw [periods_diag,neg_zero]
  rw [←add_eq_zero_iff_eq_neg,periods,periods,total_additive]
  calc
    _ = total (fun _ => T₀ k) D := total_eq _ _ _ fun p hp => by
      rw [Family.reverse hz hx (hd p hp).1 (hd p hp).2 l i hi,sub_add_cancel]
    _ = 0 := by rw [total_const,hw,zero_smul]

variable [IsAlgClosed k]

def takeWord (ζ : k) (D : Divisor k) (a : Word) :=
  periods ζ D (act a none) (act a (some 0))

private theorem chart_output (hz : IsPrimitiveRoot ζ 7) (hx : Above x j) (a b : Word)
    {P : Fin 3 → k} (hp : Clean P) (hn : P≠0) :
    projection ζ P (act (a++b) none) (act (a++b) (some 0))+
    projection ζ P (act (a++(.h::b)) none) (act (a++(.h::b)) (some 0))+
    projection ζ P (act (a++(.h::.h::b)) none) (act (a++(.h::.h::b)) (some 0))=
    traceHom hz a (projection ζ P (act b none) (act b (some 0)))+traceAt ζ a 0 := by
  have hb : mat ζ b *ᵥ P ≠ 0 := by
    intro h
    apply hn
    apply mulVec_injective_iff_isUnit.mpr (compatible hz b).unit
    rw [h,mulVec_zero]
  have hh (q:Fin 3 → k) : cycleM k *ᵥ q=rot q := by rw [cycle_vec];rfl
  simp only [recorded hz hx hp,mat_append,mat,gen,←mulVec_mulVec,hh]
  change _ = traceAt ζ a _ - traceAt ζ a 0 + traceAt ζ a 0
  rw [sub_add_cancel,trace_lift hz a (word_ok hz hp b) hb]
  simp only [outputs,List.sum_cons,List.sum_nil]
  abel

theorem periods_trace (hz : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (D : Divisor k) (hd : valid D) (hw : KleinDiv.Fibre.weight D=0) (a b : Word) :
    takeWord ζ D (a++b)+takeWord ζ D (a++(.h::b))+takeWord ζ D (a++(.h::.h::b))=
      traceHom hz a (takeWord ζ D b) := by
  simp only [takeWord,periods,total_additive,total_map]
  have hh : total (fun _ => traceAt ζ a 0) D=0 := by rw [total_const,hw,zero_smul]
  conv_rhs => rw [←add_zero (total _ D),←hh,total_additive]
  exact total_eq D _ _ fun p hp => chart_output hz hx a b (hd p hp).1 (hd p hp).2

set_option maxHeartbeats 14000000 in
private theorem finite_row :
    ∀ i : Idx, ∀ u : ZMod 7,
      let b := Family.code i (KleinTangent.index i u)
      act b none=i ∧ act b (some 0)=KleinTangent.index i u ∧
      ((act b (some 1)=KleinTangent.index i (u+1) ∧ act b (some 2)=KleinTangent.index i (u+2) ∧
          act b (some 4)=KleinTangent.index i (u+4)) ∨
       (act b (some 1)=KleinTangent.index i (u+4) ∧ act b (some 2)=KleinTangent.index i (u+1) ∧
          act b (some 4)=KleinTangent.index i (u+2))) := by
  decide +kernel

theorem row_trace (hz : IsPrimitiveRoot ζ 7) (hx : Above x j)
    (D : Divisor k) (hd : valid D) (hw : KleinDiv.Fibre.weight D=0) (i : Idx) (u : ZMod 7) :
    periods ζ D i (KleinTangent.index i (u+1))+periods ζ D i (KleinTangent.index i (u+2))+
    periods ζ D i (KleinTangent.index i (u+4))=traceHom hz [.d] (periods ζ D i (KleinTangent.index i u)) := by
  let b := Family.code i (KleinTangent.index i u)
  have ht := periods_trace hz hx D hd hw [.d] b
  change periods ζ D (act b none) (act b (some 1))+
    periods ζ D (act b none) (act b (some 2))+
    periods ζ D (act b none) (act b (some 4))=
    traceHom hz [.d] (periods ζ D (act b none) (act b (some 0))) at ht
  obtain ⟨h0,h1,he⟩ := finite_row i u
  dsimp only [b] at ht
  rcases he with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> rw [h0,h1,ha,hb,hc] at ht
  · exact ht
  · rw [←ht];abel

end FctCubeSeven.KleinTangent

/-!
Continuity of the trace correspondence at zero.  Work over a
normed algebraic closure without compactness or completeness.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.ChartLimit
open Cyclic Cyclic.Family Octic Octic.Flex Matrix Filter Topology TripleTrace
open FctCubeSeven.Cyclic.Norm (rot clean_rot rootOf root_spec traceHom trace_diff)
open C5.Formal (Near)

variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
  [dec : DecidableEq L] {X : ℕ → Fin 3 → L} {v : Fin 3 → L} {r : ℝ}

def CanLift (r : ℝ) (P : (E L).Point) : Prop :=
  ∃ q, Clean q ∧ value q=P ∧ q 0=1 ∧ ‖q 1‖≤r ∧ ‖q 2‖≤r

omit [DecidableEq L] in
private theorem close_chart (h : ‖(2:L)‖=1/2) (hr' : r ≤ 1/4)
    (hf : Clean v) (hp : Near r (value v))
    (hn : v 0*v 1*v 2≠0)
    (hac : ‖v 0/v 2‖ ≤ ‖v 2/v 1‖) (hbc : ‖v 1/v 0‖ ≤ ‖v 2/v 1‖) :
    CanLift r (value v) := by
  rw [value_eq hf] at hp
  obtain ⟨_,ha,_,he,hr⟩ := Axis.choose_chart h hr' hn hf hp hac hbc
  simp only [mul_ne_zero_iff] at hn
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  have hz' : ‖v 2/v 0‖≤r := by
    rw [←inv_div,norm_inv,←one_div]
    exact (div_le_div_of_nonneg_right (by norm_num) (norm_nonneg _)).trans hr
  have hy' : ‖v 1/v 0‖≤r := by
    have h₁ : 1≤‖v 2/v 1‖ := by rw [he];nlinarith
    rw [show v 1/v 0=(v 2/v 0)/(v 2/v 1) by field_simp,norm_div]
    exact (div_le_self (norm_nonneg _) h₁).trans hz'
  have hi := inv_ne_zero hx
  refine ⟨_,scale hf (v 0)⁻¹,rescale hf hi,inv_mul_cancel₀ hx,?_,?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div] using! hy'
  · simpa only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div] using! hz'

variable [IsAlgClosed L]

omit [DecidableEq L] in
theorem canonical (h : ‖(2:L)‖=1/2) (hr : 0<r) (hr' : r≤1/4)
    {P : (E L).Point} (hp : Near r P) : CanLift r P := by
  let v := rootOf P
  obtain ⟨hf,_,he⟩ := root_spec P
  change Clean v at hf
  change value v=P at he
  rw [←he] at hp ⊢
  by_cases hn : v 0 * v 1 * v 2 = 0
  · let q : Fin 3 → L := ![1,0,0]
    have hq : Clean q := by simp [Clean,klein,q]
    refine ⟨q,hq,?_,rfl,by simpa [q] using hr.le,by simpa [q] using hr.le⟩
    rw [value_eq hf,image_infty hf hn,value_eq hq,image_infty hq (by simp [q])]
  by_cases hac : ‖v 0/v 2‖ ≤ ‖v 2/v 1‖
  · by_cases hbc : ‖v 1/v 0‖ ≤ ‖v 2/v 1‖
    · exact close_chart h hr' hf hp hn hac hbc
    have hb := le_of_not_ge hbc
    rw [←rotated hf,←rotated (clean_rot hf)] at hp ⊢
    refine close_chart h hr' (clean_rot (clean_rot hf)) hp ?_ hb (hac.trans hb)
    change v 2*v 0*v 1≠0
    rwa [mul_assoc,mul_comm]
  have hca := le_of_not_ge hac
  by_cases hba : ‖v 1/v 0‖ ≤ ‖v 0/v 2‖
  · rw [←rotated hf] at hp ⊢
    refine close_chart h hr' (clean_rot hf) hp ?_ hba hca
    change v 1*v 2*v 0≠0
    rwa [mul_comm,←mul_assoc]
  have hab := le_of_not_ge hba
  rw [←rotated hf,←rotated (clean_rot hf)] at hp ⊢
  refine close_chart h hr' (clean_rot (clean_rot hf)) hp ?_ (hca.trans hab) hab
  change v 2*v 0*v 1≠0
  rwa [mul_assoc,mul_comm]

variable {ζ : L}

omit [IsAlgClosed L] in
theorem word_limit (hz : IsPrimitiveRoot ζ 7) (a : Word)
    (hf : ∀ n, Clean (X n)) (hx : Tendsto X atTop (𝓝 v))
    (hq : Clean v) (hne : v≠0) (hr : 0<r) (hr' : r≤1/4) :
    ∀ᶠ n in atTop, Near r (value (mat ζ a *ᵥ X n)-value (mat ζ a *ᵥ v)) := by
  refine value_limit (fun n => word_ok hz (hf n) a) ?_ (word_ok hz hq a) ?_ hr hr'
  · apply tendsto_pi_nhds.mpr
    intro i
    simp only [mulVec,dotProduct]
    exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hx j).const_mul _
  · intro h
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (compatible hz a).unit
    have h' := congrArg ((mat ζ a)⁻¹ *ᵥ ·) h
    rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,mulVec_zero] at h'
    exact hne h'

omit [IsAlgClosed L] [DecidableEq L] [IsUltrametricDist L] [CharZero L] in
private theorem rot_ne (hv : v ≠ 0) : rot v≠0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · exact congrFun h 2
  · exact congrFun h 0
  · exact congrFun h 1

theorem trace_limit (hz : IsPrimitiveRoot ζ 7) (a : Word)
    (hf : ∀ n, Clean (X n)) (hn : ∀ n, X n≠0) (hx : Tendsto X atTop (𝓝 v))
    (hq : Clean v) (hne : v≠0) (hr : 0<r) (hr' : r≤1/4) :
    ∀ᶠ n in atTop, Near r (traceHom hz a (value (X n)-value v)) := by
  have hdec : dec = Classical.typeDecidableEq L := Subsingleton.elim _ _
  subst dec
  classical
  filter_upwards [word_limit hz a hf hx hq hne hr hr',
    word_limit hz a (fun n => clean_rot (hf n)) (rotate_limit hx)
      (clean_rot hq) (rot_ne hne) hr hr',
    word_limit hz a (fun n => clean_rot (clean_rot (hf n)))
      (rotate_limit (rotate_limit hx)) (clean_rot (clean_rot hq))
      (rot_ne (rot_ne hne)) hr hr'] with n h0 h1 h2
  erw [trace_diff hz a (hf n) (hn n) hq hne,add_sub_add_comm,add_sub_add_comm]
  exact (Near.plus hr hr' (Near.plus hr hr' h0 h1).1 h2).1

theorem trace_small (h : ‖(2:L)‖=1/2) (hz : IsPrimitiveRoot ζ 7) (a : Word)
    (hr : 0<r) (hr' : r≤1/4) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ P, Near δ P → Near r (traceHom hz a P) := by
  by_contra! hh
  let δ (n : ℕ) := ((1:ℝ)/2)^n*(1/4)
  have hd n : 0<δ n := by unfold δ;positivity
  have hb n : δ n≤1/4 := mul_le_of_le_one_left (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1:ℝ)/2<1)).mul_const (1/4)
  choose P hp hbad using fun n => hh (δ n) (hd n) (hb n)
  choose u hf he h0 h1 h2 using fun n => canonical h (hd n) (hb n) (hp n)
  let q : Fin 3 → L := ![1,0,0]
  have hq : Clean q := by simp [Clean,klein,q]
  have hn : q≠0 := by intro hz';exact one_ne_zero (congrFun hz' 0)
  have hu n : u n≠0 := by intro he';exact one_ne_zero ((h0 n).symm.trans (congrFun he' 0))
  have hv : Tendsto u atTop (𝓝 q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · change Tendsto (fun n => u n 0) _ (𝓝 1)
      simp only [h0]; exact tendsto_const_nhds
    · exact squeeze_zero_norm h1 ht
    · exact squeeze_zero_norm h2 ht
  obtain ⟨n,hs⟩ := (trace_limit hz a hf hu hv hq hn hr hr').exists
  erw [he n,value_eq hq,image_infty hq (by simp [q]),sub_zero] at hs
  exact hbad n hs

end FctCubeSeven.KleinTangent.ChartLimit

/-!
The compactness estimate bounds the actual finite quotient.  The
two-torsion bound on a single elliptic factor follows by separating
the rational root and the residual quadratic, without extension of
the coefficient field.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open WeierstrassCurve WeierstrassCurve.Affine C5.Formal Octic.Flex

variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L] [DecidableEq L]
    {G : Type} [AddCommGroup G] {A : Type} [AddCommGroup A]

theorem finite_image [ProperSpace L]
    (F : G →+ (Idx → Idx → (E L).Point))
    (f : G →+ A) (hs : Function.Surjective f) (hk : SmallKernel F f) : Finite A := by
  obtain ⟨η,hη,hker⟩ := hk
  let r := min (1/4) η
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1/4 := min_le_left _ _
  let V := Chart F hr hr'
  have fin : Finite (G ⧸ V) := finite_mod hr hr' (flatten F) V
    (fun x => ⟨fun hv p => hv p.1 p.2,fun hv i j => hv (i,j)⟩)
  have hv : V ≤ f.ker := fun x hx => hker x (fun i j =>
    (hx i j).increase (min_le_right _ _))
  apply Finite.of_surjective (QuotientAddGroup.lift V f hv)
  intro a
  obtain ⟨x,rfl⟩ := hs a
  exact ⟨QuotientAddGroup.mk' V x,rfl⟩

section
variable {k : Type} [Field k]

open scoped Classical

def splitRoot (k : Type) [Field k] : k :=
  if h : ∃ a:k, a^2+7*a+14=0 then h.choose else 0

def digit (a x : k) : Fin 4 :=
  if x=7 then 1 else if x=a then 2 else 3

def twoCode : (E k).Point → Fin 4
  | .zero => 0
  | .some x _ _ => digit (splitRoot k) x

private theorem digit_inj {x u : k}
    (hx : (x-7)*(x^2+7*x+14)=0) (hu : (u-7)*(u^2+7*u+14)=0)
    (he : digit (splitRoot k) x=digit (splitRoot k) u) : x=u := by
  by_cases h : x=7
  · by_cases g : u=7
    · exact h.trans g.symm
    simp only [digit,h,g,ite_true,ite_false] at he
    split at he <;> contradiction
  by_cases g : u=7
  · simp only [digit,h,g,ite_true,ite_false] at he
    split at he <;> contradiction
  have hx' := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
  have hu' := (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr g)
  have ha : (splitRoot k)^2+7*splitRoot k+14=0 := by
    have hy : ∃ a:k,a^2+7*a+14=0 := ⟨x,hx'⟩
    rw [splitRoot,dite_eq_left hy]
    exact hy.choose_spec
  have alt (y:k) (hy:y^2+7*y+14=0) (hn:y≠splitRoot k) :
      y+splitRoot k+7=0 := by
    apply (mul_eq_zero.mp (show (y-splitRoot k)*(y+splitRoot k+7)=0 by
      linear_combination hy-ha)).resolve_left
    exact sub_ne_zero.mpr hn
  simp only [digit,h,g,ite_false] at he
  split at he <;> rename_i h₁ <;> split at he <;> rename_i h₂
  · exact h₁.trans h₂.symm
  · contradiction
  · contradiction
  · linear_combination alt x hx' h₁ - alt u hu' h₂

variable [CharZero k] [DecidableEq k]

private theorem two_zero {x y:k} {p : (E k).Nonsingular x y}
    (h : (2:ℕ) • Point.some _ _ p=0) :
    y=0 ∧ (x-7)*(x^2+7*x+14)=0 := by
  rw [two_smul] at h
  have hq : y=(E k).negY x y := by
    by_contra hh
    rw [Point.add_self_of_Y_ne hh] at h
    exact Point.some_ne_zero _ h
  have hy : y=0 := by
    dsimp only [E,W,negY] at hq
    linear_combination hq/2
  refine ⟨hy,?_⟩
  have he := eqn p.1
  rw [hy] at he
  linear_combination -he

theorem twoCode_inj {P Q : (E k).Point}
    (hp : (2:ℕ) • P=0) (hq : (2:ℕ) • Q=0) (he : twoCode P=twoCode Q) : P=Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some u v q =>
      simp only [twoCode,digit] at he
      split at he
      · contradiction
      split at he <;> contradiction
  | some x y p =>
    cases Q with
    | zero =>
      simp only [twoCode,digit] at he
      split at he
      · contradiction
      split at he <;> contradiction
    | some u v q =>
      obtain ⟨rfl,hx⟩ := two_zero hp
      obtain ⟨rfl,hu⟩ := two_zero hq
      obtain rfl := digit_inj hx hu he
      rfl
end

end FctCubeSeven.KleinTangent

/-!
The geometric image of the simultaneous elliptic quotients is
divisible by two. The construction moves the relevant divisors
away from a prescribed finite orbit and produces principal functions
marked on all the flex triangles.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k] {ζ j : k} {Z v : Vec k}
    {D D' B : Divisor k} {σ : k ≃ₐ[ℚ] k} {e : Vec k → Vec k} {X : Period k}

omit [Field k] [CharZero k] in
theorem push_minus (e : Vec k → Vec k) (D D' : Divisor k) :
    push e (minus D D')=minus (push e D) (push e D') := by
  simp only [minus,oppose,push,List.map_append,List.map_map,Function.comp_def]

omit [Field k] [CharZero k] in
theorem push_triple (e : Vec k → Vec k) (D : Divisor k) :
    push e (triple D)=triple (push e D) := by
  simp only [triple,push,List.map_append]

theorem weight_pair {T : Type} (D B : List (T × Bool)) :
    KleinDiv.Fibre.weight (D++B)=KleinDiv.Fibre.weight D+KleinDiv.Fibre.weight B := by
  unfold KleinDiv.Fibre.weight
  rw [List.map_append,List.sum_append]

omit [CharZero k] in
theorem Away.append (hd : Away D) (hb : Away B) : Away (D++B) :=
  fun p hp => (List.mem_append.mp hp).elim (hd p) (hb p)

theorem Away.off_axis (hd : Away D) (hz : IsPrimitiveRoot ζ 7) : off ζ (axis k) D := by
  refine ⟨hd,?_⟩
  intro a b p hp h
  have hc := axis_corner.inverse (compatible hz a)
  have hs : Sharp (value (mat ζ b *ᵥ p.1)) := by
    apply (sharp_iff (word_ok hz (hd p hp).1 b)).mpr
    rw [(compatible hz b).six]
    exact (hd p hp).2
  rw [h] at hs
  exact (sharp_iff hc.1).mp hs hc.2.2

theorem Motion.separated (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hc : Clean Z) (he : e Z=Z) (hd : Special.separated ζ Z D) :
    Special.separated ζ Z (push e D) := by
  refine ⟨s.away hz hd.1,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  intro i l t r
  obtain ⟨i,rfl⟩ := s.label_surj i
  obtain ⟨l,rfl⟩ := s.label_surj l
  obtain ⟨t,rfl⟩ := s.label_surj t
  obtain ⟨r,rfl⟩ := s.label_surj r
  intro hi ht h
  apply hd.2 q hq i l t r (fun a => hi (congrArg s.label a)) (fun a => ht (congrArg s.label a))
  apply Seven.injective σ
  rw [s.project hz hv (hd.1 q hq).1,s.project hz hv hc,he]
  exact h

theorem Motion.fixes (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hd : valid D)
    (h : ∀ i l, action σ (periods ζ D i l)=periods ζ D (s.label i) (s.label l)) :
    periods ζ (push e D)=periods ζ D := by
  funext i l
  obtain ⟨i,rfl⟩ := s.label_surj i
  obtain ⟨l,rfl⟩ := s.label_surj l
  exact (s.period hz hv hd i l).symm.trans (h _ _)

variable [IsAlgClosed k]

theorem effective.two_surj (hx : effective ζ X) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) : ∃ Y, effective ζ Y ∧ (2:ℕ) • Y=X := by
  obtain ⟨D,hD,hw,rfl⟩ := hx
  obtain ⟨F,hF,hf,he⟩ := half_mobile hz hv (Z:=axis k) axis_corner.1 axis_corner.2.1 hD hw
  have a : effective ζ (periods ζ F) := ⟨F,hF.1.valid,hf,rfl⟩
  have b : effective ζ (periods ζ D) := ⟨D,hD,hw,rfl⟩
  refine ⟨_,a.sub b,?_⟩
  rw [smul_sub,he]
  abel

theorem pin_diff (L : Type) [Field L] [CharZero L] (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hc : Clean Z) (hn : Z≠0) (hd : off ζ Z D) (hb : off ζ Z B)
    (hw : KleinDiv.Fibre.weight D=KleinDiv.Fibre.weight B) (he : periods ζ D=periods ζ B) :
    ∃ f, Realizes L Z (minus (triple D) (triple B)) 1 f ∧ f Z=1 := by
  have hw' : KleinDiv.Fibre.weight (minus D B)=0 := by rw [weight_minus,hw,sub_self]
  have he' : periods ζ (minus D B)=0 := by rw [periods_minus,he,sub_self]
  obtain ⟨f,hf,hm⟩ := pin L hz hv hc hn (hd.minus hb) hw'
    (fun i l => congrFun (congrFun he' i) l)
  refine ⟨f,hf.replace ?_,hm⟩
  intros
  rw [prod_triple,prod_minus,prod_minus,prod_triple,prod_triple,div_pow]

theorem pin_half (L : Type) [Field L] [CharZero L] (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hc : Clean Z) (hn : Z≠0) (hd : off ζ Z D) (hb : off ζ Z B)
    (hw : KleinDiv.Fibre.weight D=0) (hr : KleinDiv.Fibre.weight B=0) (he : (2:ℕ) • periods ζ D=periods ζ B) :
    ∃ f, Realizes L Z (minus (triple D++triple D) (triple B)) 1 f ∧ f Z=1 := by
  obtain ⟨f,hf,hm⟩ := pin_diff L hz hv hc hn (hd.append hd) hb
    (by rw [weight_pair,hw,hr,zero_add]) (by rw [periods_append,←two_nsmul,he])
  refine ⟨f,hf.replace ?_,hm⟩
  intros
  simp only [prod_minus,prod_triple,prod_append,mul_pow]

variable [CharZero L]

theorem unit_mark (L : Type) [Field L] [CharZero L] (Z : Vec k) (hd : valid D) :
    Realizes L Z (minus D D) 1 (fun _ => 1) := by
  refine ⟨fun _ _ _ => rfl,fun _ _ => one_ne_zero,?_⟩
  intro ι
  refine ⟨fun _ => 1,?_,fun _ _ _ => one_ne_zero,?_⟩
  · intro P _ V _ u _ _ _
    simpa only [map_one] using Near.fixed ι V 1
  intro V hV u hu hn
  rw [prod_minus,div_self (prod_distance_ne hV hu hn hd),one_pow,V.valuation.map_one]

end
end FctCubeSeven.Cyclic.Special

/-!
An elementary control on the two-torsion limits.  A single coordinate
determines the whole tuple: the triangle relation propagates equality
along the dihedral subgroup of the label action.  No point of a compact
closure has to be lifted back to a divisor.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open C5.Formal Filter Octic.Flex Wheel

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
  {G : Type} [AddCommGroup G]

def wheelSum (u : Idx → Idx → (E L).Point) (c : Fin 8 ≃ Idx) (i j : Fin 8) :=
  u (c i) (c j) + u (c (H i)) (c (H j)) + u (c (H (H i))) (c (H (H j)))

structure WheelLaw (F : G →+ (Idx → Idx → (E L).Point)) (c : Fin 8 ≃ Idx) : Prop where
  diagonal : ∀ x i, F x i i=0
  skew : ∀ x i j, F x i j= -F x j i
  permute : ∀ a i j x r, Near r (F x (c i) (c j)) →
    Near r (F x (c (D a i)) (c (D a j)))
  tiny : ∀ i j r, 0<r → r≤1/4 → ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧
    ∀ x, Near δ (F x (c 0) (c 4)) → Near r (wheelSum (F x) c i j)

variable {F : G →+ (Idx → Idx → (E L).Point)} {c : Fin 8 ≃ Idx}

theorem WheelLaw.rigid (h : WheelLaw F c) {p q : Idx × Idx → (E L).Point}
    (hp : Limit (flatten F) p) (hq : Limit (flatten F) q)
    (he : p (c 0,c 4)=q (c 0,c 4)) : p=q := by
  obtain ⟨X,hX⟩ := hp
  obtain ⟨Y,hY⟩ := hq
  let f n := F (X n-Y n)
  let R (i j : Fin 8) := ∀ r : ℝ, 0<r → r≤1/4 →
    ∀ᶠ n in atTop, Near r (f n (c i) (c j))
  have hz : R 0 4 := by
    intro r hr hr'
    filter_upwards [hX r hr hr',hY r hr hr'] with n hn hm
    change Near r (F (X n-Y n) _ _)
    rw [map_sub,Pi.sub_apply,Pi.sub_apply,←sub_sub_sub_cancel_right _ _ (p (c 0,c 4))]
    exact (hn (c 0,c 4)).sub hr hr' (by rw [he];exact hm (c 0,c 4))
  have hd (i : Fin 8) : R i i := by
    intro r hr _
    exact Eventually.of_forall fun n => by dsimp [f]; rw [h.diagonal]; exact origin hr.le
  have hs (i j : Fin 8) (hij : R i j) : R j i := by
    intro r hr ht
    filter_upwards [hij r hr ht] with n hn
    change Near r (F (X n-Y n) _ _)
    rw [h.skew];exact hn.neg
  have hg (a i j : Fin 8) (hij : R i j) : R (D a i) (D a j) := by
    intro r hr ht
    exact (hij r hr ht).mono fun n hn => h.permute _ _ _ _ _ hn
  have ht (i j : Fin 8) (h₁ : R (H i) (H j)) (h₂ : R (H (H i)) (H (H j))) :
      R i j := by
    intro r hr hr'
    obtain ⟨δ,hδ,hδ',ha⟩ := h.tiny i j r hr hr'
    filter_upwards [hz δ hδ hδ',h₁ r hr hr',h₂ r hr hr'] with n hn hn' hn''
    have hu := ((ha _ hn).sub hr hr' hn'').sub hr hr' hn'
    rwa [wheelSum,add_sub_cancel_right,add_sub_cancel_right] at hu
  have hh := propagate R hd hs hg ht hz
  funext a
  obtain ⟨u,v⟩ := a
  obtain ⟨i,rfl⟩ := c.surjective u
  obtain ⟨j,rfl⟩ := c.surjective v
  apply sub_eq_zero.mp
  apply C5.Formal.separated
  intro r hr hr'
  obtain ⟨n,hn,hn',hn''⟩ := ((hh i j r hr hr').and
    ((hX r hr hr').and (hY r hr hr'))).exists
  let z := (c i,c j)
  have ha := hn.sub hr hr' ((hn' z).sub hr hr' (hn'' z))
  change Near r (F (X n-Y n) _ _ - ((F (X n) (c i) (c j)-p z)-
    (F (Y n) (c i) (c j)-q z))) at ha
  rwa [map_sub,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm (F (X n) _ _) (p z),
    sub_sub_cancel] at ha

def CodeAt (p : Idx × Idx → (E L).Point) (c : Fin 8 ≃ Idx) := twoCode (p (c 0,c 4))

open scoped Classical

def coverAt (F : G →+ (Idx → Idx → (E L).Point)) (c : Fin 8 ≃ Idx) (b : Fin 4) :
    Idx × Idx → (E L).Point :=
  if h : ∃ p, Limit (flatten F) p ∧ (2:ℕ) • p=0 ∧ CodeAt p c=b then h.choose else 0

theorem WheelLaw.cover [CharZero L] (h : WheelLaw F c) (p : Idx × Idx → (E L).Point)
    (hp : Limit (flatten F) p) (hz : (2:ℕ) • p=0) :
    ∃ b : Fin 4, coverAt F c b=p := by
  let b := CodeAt p c
  have hh : ∃ q, Limit (flatten F) q ∧ (2:ℕ) • q=0 ∧ CodeAt q c=b := ⟨p,hp,hz,rfl⟩
  refine ⟨b,?_⟩
  rw [coverAt,dite_eq_left hh]
  obtain ⟨hq,hq',he⟩ := hh.choose_spec
  apply h.rigid hq hp
  apply twoCode_inj _ _ he
  · exact congrFun hq' (c 0,c 4)
  · exact congrFun hz (c 0,c 4)

variable [CharZero L] [NormedAlgebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
    [IsGalois ℚ_[2] L] [ProperSpace L]
    {M : Type} [NormedField M] [CharZero M] [IsUltrametricDist M] [DecidableEq M]
    {e : L} {z : M} {φ : L →+* M}

theorem dyadic_image {A : Type} [AddCommGroup A]
    (hw : WheelLaw F c) (hl : GeometricLaw F φ z) (hn : ∀ x, ‖φ x‖=‖x‖)
    (hz : z^7=1) (hne : z≠1) (he : φ e=z+z^2+z^4)
    (f : G →+ A) (hs : Function.Surjective f) (h₂ : ∀ x : A, x+x=0)
    (hk : SmallKernel F f) : Finite A ∧ Nat.card A ≤ 32 := by
  refine ⟨finite_image F f hs hk,?_⟩
  simpa using geometric_bound F hl hn hz hne he (coverAt F c) hw.cover f hs h₂ hk

end FctCubeSeven.KleinTangent
