import Conjectures.Goldbach.FctCube7.ReductionDescent
import Conjectures.Goldbach.FctCube7.ReductionArithmetic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Filter.Cofinite
import Conjectures.Goldbach.FctCube7.Pack0013
import Conjectures.Goldbach.FctCube7.Pack0015
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Ideal.Int
import Conjectures.Goldbach.FctCube7.C5Global
import Mathlib.FieldTheory.Galois.Infinite
import Conjectures.Goldbach.FctCube7.Pack0014
import Conjectures.Goldbach.FctCube7.KleinChartLimit

section

/-!
A simultaneous choice of the square roots of all ordered descent
coordinates. The sign in the conjugation law comes from the value
of the two-torsion character on an actual elliptic period.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k] {ζ j : k} {Z v : Vec k}
    {D P Q : Divisor k} {σ : k ≃ₐ[ℚ] k} {e : Vec k → Vec k}
    {f g : Vec k → k}

def slope (ζ : k) (D : Divisor k) (i l : Idx) : k :=
  if i=l then 1 else dpair ζ i l D

def orient (ζ : k) (P : Divisor k) (f : Vec k → k) (i l : Idx) : k :=
  slope ζ P i l * (eAt ζ f i/eAt ζ f l)

theorem slope_diag (ζ : k) (D : Divisor k) (i : Idx) : slope ζ D i i=1 :=
  ite_eq_left rfl

theorem slope_ne (hz : IsPrimitiveRoot ζ 7) (hd : Away D) (i l : Idx) :
    slope ζ D i l≠0 := by
  unfold slope
  split
  · exact one_ne_zero
  exact dpair_ne hz hd _ _

theorem slope_triple (ζ : k) (D : Divisor k) (i l : Idx) :
    slope ζ (triple D) i l=slope ζ D i l ^ 3 := by
  by_cases he : i=l
  · subst l;rw [slope_diag,slope_diag,one_pow]
  rw [slope,slope,ite_eq_right he,ite_eq_right he,dpair_triple]

theorem Motion.slope (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hd : valid D) (i l : Idx) :
    σ (Special.slope ζ D i l)=Special.slope ζ (push e D) (s.label i) (s.label l) := by
  by_cases he : i=l
  · subst l;rw [slope_diag,slope_diag,map_one]
  rw [Special.slope,Special.slope,ite_eq_right he,ite_eq_right (s.label_inj.ne he)]
  exact s.dpair hz hv hd i l he

omit [CharZero k] in
theorem char_square (T : (E k).Point) : character T ^ 2 = (1:k) := by
  cases T with
  | zero => simp [character]
  | some x y p => rw [character];split <;> ring

omit [CharZero k] in
theorem char_zero : character (0:(E k).Point)=(1:k) := rfl

theorem Realizes.nonzero {n : ℕ} (hf : Realizes L Z D n f) (hz : IsPrimitiveRoot ζ 7)
    (i : Idx) : eAt ζ f i≠0 :=
  eAt_origin hz (fun _ hp => hf.2.1 _ (.inl hp)) i

theorem dpair_append (ζ : k) (i l : Idx) (P Q : Divisor k) :
    dpair ζ i l (P++Q)=dpair ζ i l P * dpair ζ i l Q := by
  simp only [dpair,mulAt_image,prod_append]

variable [IsAlgClosed k]

theorem slope_chain (hz : IsPrimitiveRoot ζ 7) (hd : Away D) (hw : weight D=0)
    (i l r : Idx) : slope ζ D i l*slope ζ D l r=slope ζ D i r := by
  by_cases ha : i=l
  · subst l;rw [slope_diag,one_mul]
  by_cases hb : l=r
  · subst r;rw [slope_diag,mul_one]
  by_cases hc : i=r
  · subst r
    simp only [slope,ite_eq_right ha,ite_eq_right hb,ite_true]
    exact dpair_reverse hz hd hw i l ha
  simp only [slope,ite_eq_right ha,ite_eq_right hb,ite_eq_right hc]
  exact dpair_triangle hz hd hw i l r ha hb hc

theorem orient_chain (hz : IsPrimitiveRoot ζ 7) (hp : Away P) (hw : weight P=0)
    {n : ℕ} (hf : Realizes L Z D n f) (i l r : Idx) :
    orient ζ P f i l*orient ζ P f l r=orient ζ P f i r := by
  rw [orient,orient,orient,mul_mul_mul_comm,slope_chain hz hp hw,
    div_mul_div_cancel₀ (hf.nonzero hz l)]

variable [CharZero L] [Algebra (Fr k) L] [IsAlgClosed L]

theorem Realizes.ratio (hf : Realizes L Z D 1 f) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hd : Away D) (hw : weight D=0) (he : periods ζ D=0)
    (i l : Idx) (hi : i≠l) :
    eAt ζ f l ^ 2 = eAt ζ f i ^ 2 * dpair ζ i l D := by
  have h2 : Realizes L Z D 2 (fun P => f P*f P) :=
    (hf.combine hf).replace (by intros;rw [prod_append,pow_one,sq])
  have he' : periods ζ D i l=0 := congrFun (congrFun he i) l
  have ht := h2.character hz hv hd hw i l hi (by rw [he',smul_zero])
  rwa [eAt_prod,eAt_prod,he',char_zero,mul_one,←sq,←sq] at ht

omit [CharZero k] [IsAlgClosed k] in
private theorem simplify_root {p q a b : k} (hb : b≠0) (hq : q≠0)
    (h : b^2=a^2*(p*p/q)) : (p*(a/b))^2=q := by
  rw [mul_pow,div_pow,←mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero 2 hb)).mpr
  rw [h]
  rw [mul_left_comm q, mul_div_cancel₀ _ hq]
  ring

theorem orient_square (hz : IsPrimitiveRoot ζ 7) (hv : Above v j)
    (hp : Away P) (hq : Away Q) (hw : weight P=0) (hr : weight Q=0)
    (he : (2:ℕ) • periods ζ P=periods ζ Q) (hf : Realizes L Z (minus (P++P) Q) 1 f)
    (i l : Idx) : orient ζ P f i l ^ 2=slope ζ Q i l := by
  by_cases hi : i=l
  · subst l
    rw [orient,slope_diag,slope_diag,div_self (hf.nonzero hz i),one_mul,one_pow]
  have h := hf.ratio hz hv ((hp.append hp).minus hq)
    (by rw [weight_minus,weight_pair,hw,hr,zero_add,sub_zero])
    (by rw [periods_minus,periods_append,←two_nsmul,he,sub_self]) i l hi
  rw [dpair_minus,dpair_append] at h
  rw [orient,slope,slope,ite_eq_right hi,ite_eq_right hi]
  exact simplify_root (hf.nonzero hz l) (dpair_ne hz hq i l) h

end
end FctCubeSeven.Cyclic.Special

/-!
Conjugating a marked divisor giving a square root produces an elliptic
two-torsion character and an explicit correction from the conjugate
of its double. At no point is the double required to be represented
by a pointwise fixed divisor.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

private theorem rational_cancel {G : Type} [CommGroupWithZero G] {a b c d : G}
    (hb : b≠0) (hc : c≠0) (hd : d≠0) :
    (a*a/b)/(c*c/d)*(b/d)=(a/c)^2 := by
  rw [sq]
  field_simp

private theorem transfer_cancel {K : Type} [Field K] {a b c d x y g h r : K}
    (hb : b≠0) (hc : c≠0) (hd : d≠0) (hy : y≠0) (hg : g≠0)
    (hr : r^2=1) (he : b/d*h=a/c*g*r*(x/y)) :
    x*(a/b)=r*(y*(c/d))*(h/g) := by
  field_simp at he ⊢
  linear_combination -r*he - (a*g*x*d)*hr

variable {k L : Type} [Field k] [Field L] [CharZero k] {ζ j : k} {Z v : Vec k}
    {D P Q : Divisor k} {σ : k ≃ₐ[ℚ] k} {e : Vec k → Vec k}
    {f g : Vec k → k} [IsAlgClosed k] [CharZero L]

theorem Motion.displacement (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hZ : e Z=Z ∨ Corner Z) (hp : Away P) (hq : Away Q)
    (hf : Realizes L Z (minus (P++P) Q) 1 f)
    (hg : Realizes L Z (minus (push e Q) Q) 1 g) :
    Realizes L Z (minus (push e P) P) 2 (fun T => s.conjugate f T/f T*g T) := by
  have hf' := s.realizes hz hZ hf
  have he : push e (P++P)=push e P++push e P := by rw [push,List.map_append];rfl
  rw [push_minus,he] at hf'
  apply ((hf'.quot hf).combine hg).replace
  intro ι V hV u hu hn
  simp only [prod_minus,prod_append,pow_one]
  exact rational_cancel (prod_distance_ne hV hu hn (s.away hz hq).valid)
    (prod_distance_ne hV hu hn hp.valid) (prod_distance_ne hV hu hn hq.valid)

omit [IsAlgClosed k] in
theorem Motion.displacement_two (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hp : valid P) (hq : valid Q)
    (he : (2:ℕ) • periods ζ P=periods ζ Q) (hm : periods ζ (push e Q)=periods ζ Q)
    (i l : Idx) :
    (2:ℕ) • periods ζ (minus (push e P) P) (s.label i) (s.label l)=0 := by
  have h (a b) : (2:ℕ) • periods ζ P a b=periods ζ Q a b :=
    congrFun (congrFun he a) b
  rw [periods_minus,Pi.sub_apply,Pi.sub_apply,smul_sub,←s.period hz hv hp,
    ←map_nsmul,h,h,s.period hz hv hq,hm,sub_self]

variable [Algebra (Fr k) L] [IsAlgClosed L]

set_option maxHeartbeats 700000 in
theorem Motion.mark_transfer (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hZ : e Z=Z ∨ Corner Z) (hp : Away P) (hq : Away Q)
    (he : (2:ℕ) • periods ζ P=periods ζ Q) (hm : periods ζ (push e Q)=periods ζ Q)
    (hf : Realizes L Z (minus (P++P) Q) 1 f)
    (hg : Realizes L Z (minus (push e Q) Q) 1 g) (i l : Idx) :
    σ (orient ζ P f i l)=
      character (action σ (periods ζ P i l)-periods ζ P (s.label i) (s.label l))*
      orient ζ P f (s.label i) (s.label l)*
      (eAt ζ g (s.label l)/eAt ζ g (s.label i)) := by
  by_cases hi : i=l
  · subst l
    simp only [orient,slope_diag,periods_diag,map_zero,sub_self,char_zero,
      div_self (hf.nonzero hz i),div_self (hf.nonzero hz (s.label i)),
      div_self (hg.nonzero hz (s.label i)),one_mul,map_one]
  have hi' := s.label_inj.ne hi
  have ht := s.displacement hz hZ hp hq hf hg
  have h := ht.character hz hv ((s.away hz hp).minus hp)
    (by rw [weight_minus,weight_push,sub_self]) _ _ hi'
    (s.displacement_two hz hv hp.valid hq.valid he hm i l)
  rw [eAt_prod,eAt_prod,eAt_div,eAt_div,s.evaluation hz hv hf.1,s.evaluation hz hv hf.1,
    periods_minus,Pi.sub_apply,Pi.sub_apply,←s.period hz hv hp.valid,dpair_minus] at h
  rw [orient,orient,map_mul,map_div₀,s.slope hz hv hp.valid]
  simp only [Special.slope,ite_eq_right hi']
  exact transfer_cancel ((map_ne_zero σ).mpr (hf.nonzero hz l))
    (hf.nonzero hz _) (hf.nonzero hz _) (dpair_ne hz hp _ _) (hg.nonzero hz _)
    (char_square _) h

end
end FctCubeSeven.Cyclic.Special

/-!
Specialization over a field of definition of the divisor, including
a completion at two. The square roots are taken on a moved half of
its ninth multiple and then divided by the fourth powers of the
original coordinates. This retains the actual local square classes.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k Γ : Type} [Field k] [CharZero k] {ζ j : k} {v : Vec k}
    {D P Q : Divisor k} {X Y : Period k} {ρ : Γ → k ≃ₐ[ℚ] k}
    {e : Γ → Vec k → Vec k} {o : Γ → Idx → Idx}

theorem shifted_lift (hx : effective ζ X) (hy : effective ζ Y)
    (he : (2:ℕ) • Y=(9:ℕ) • X)
    (h : ∀ g i l, action (ρ g) (X i l)=X (o g i) (o g l))
    {d u : Idx → Idx → k} (hu : ∀ i, u i i=1)
    (ha : ∀ i l r, u i l*u l r=u i r)
    (hs : ∀ i l, i≠l → u i l ^ 2=d i l)
    (ht : ∀ g i l, ρ g (u i l)=
      character (action (ρ g) (Y i l)-Y (o g i) (o g l))*u (o g i) (o g l)) :
    ∃ W, effective ζ W ∧ SquareLift ρ o X W d := by
  refine ⟨_,hy.sub (hx.nsmul 4),?_,u,hu,ha,hs,?_⟩
  · rw [smul_sub,he];abel
  intro g i l
  have hh :
      action (ρ g) ((Y-(4:ℕ) • X) i l)-(Y-(4:ℕ) • X) (o g i) (o g l)=
        action (ρ g) (Y i l)-Y (o g i) (o g l) := by
    simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul,h]
    abel
  rw [hh,ht]

private theorem remove_four {K : Type} [Field K] {x y : K} (hy : y≠0) (he : x^2=(y^3)^3) :
    (x/y^4)^2=y := by
  rw [div_pow,he]
  apply (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hy))).mpr
  ring

theorem effective.periods (hd : valid D) (hw : weight D=0) (ζ : k) :
    effective ζ (Special.periods ζ D) := ⟨D,hd,hw,rfl⟩

variable [IsAlgClosed k]

set_option maxHeartbeats 850000 in
theorem local_lift (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hd : Away D)
    (hw : weight D=0) (s : ∀ g, Motion ζ (ρ g) (e g)) (hi : ∀ g, push (e g) D=D) :
    ∃ W, effective ζ W ∧
      SquareLift ρ (fun g => (s g).label) (periods ζ D) W (fun i l => dpair ζ i l D) := by
  let : CharZero (Fr k) := charZero_of_injective_ringHom
    (((algebraMap (R k) (Fr k)).comp (algebraMap k (R k))).injective)
  let L := AlgebraicClosure (Fr k)
  have hc : Corner (axis k) := axis_corner
  obtain ⟨B,hb,hr,he⟩ := half_mobile hz hv hc.1 hc.2.1 hd.valid hw
  have hd3 := hd.triple
  have hw3 : weight (triple D)=0 := by rw [weight_triple,hw,mul_zero]
  have h1 : (2:ℕ) • periods ζ B=periods ζ (triple D) := he.trans (periods_triple _ _).symm
  obtain ⟨f,hf,_⟩ := pin_half L hz hv hc.1 hc.2.1 (hb.off hz hv hc.1)
    (hd3.off_axis hz) hr hw3 h1
  let P := triple B
  let Q := triple (triple D)
  have hp : Away P := hb.1.triple
  have hq : Away Q := hd3.triple
  have wp : weight P=0 := by rw [show P=triple B from rfl,weight_triple,hr,mul_zero]
  have wq : weight Q=0 := by
    rw [show Q=triple (triple D) from rfl,weight_triple,hw3,mul_zero]
  have h2 : (2:ℕ) • periods ζ P=periods ζ Q := by
    dsimp only [P,Q]
    rw [periods_triple,periods_triple,←h1]
    abel
  have h9 : (2:ℕ) • periods ζ P=(9:ℕ) • periods ζ D := by
    rw [h2,show Q=triple (triple D) from rfl,periods_triple,periods_triple]
    abel
  have hfix (g : Γ) (i l : Idx) :
      action (ρ g) (periods ζ D i l)=periods ζ D ((s g).label i) ((s g).label l) := by
    rw [(s g).period hz hv hd.valid,hi]
  let u := fun i l => orient ζ P f i l/(slope ζ D i l)^4
  refine shifted_lift (effective.periods hd.valid hw ζ) (effective.periods hp.valid wp ζ)
    h9 (o:=fun g => (s g).label) hfix (u:=u) ?_ ?_ ?_ ?_
  · intro i
    simp only [u,orient,slope_diag,div_self (hf.nonzero hz i),one_pow,one_mul,div_one]
  · intro i l r
    dsimp only [u]
    rw [div_mul_div_comm,orient_chain hz hp wp hf,←mul_pow,slope_chain hz hd hw]
  · intro i l hil
    have h := orient_square hz hv hp hq wp wq h2 hf i l
    rw [show Q=triple (triple D) from rfl,slope_triple,slope_triple] at h
    exact (remove_four (slope_ne hz hd i l) h).trans (ite_eq_right hil)
  intro g i l
  have hq' : push (e g) Q=Q := by simp only [Q,push_triple,hi]
  have hu : Realizes L (axis k) (minus (push (e g) Q) Q) 1 (fun _ => 1) := by
    rw [hq']
    exact unit_mark L _ hq.valid
  have ht := (s g).mark_transfer hz hv (.inr hc) hp hq h2 (by rw [hq']) hf hu i l
  have ee (a : Idx) : eAt ζ (fun _ => (1:k)) a=1 := by simp [eAt,triangle,orbitProd]
  rw [ee,ee,div_one,mul_one] at ht
  dsimp only [u]
  rw [map_div₀,map_pow,(s g).slope hz hv hd.valid,hi,ht,←mul_div_assoc]

end
end FctCubeSeven.Cyclic.Special

/-!
A simultaneous form of the multiplicative Hilbert 90 averaging proof.
The absolute group need not be finite. Only restrictions to one
finite subextension are used, and linear independence of characters
allows one averaging vector to work on every label.
-/

namespace FctCubeSeven.Cyclic.Special
open Filter
open scoped Classical
noncomputable section

variable {I W M k : Type} [Finite I] [Field k] [CharZero k]

private theorem avoid_all [AddCommGroup M]
    (F : I → M → k) (h : ∀ i, ∃ x, F i x≠0)
    (he : ∀ i a b (n : ℕ), F i (a+n • b)=F i a+n*F i b)
    (s : Finset I) : ∃ x, ∀ i∈s, F i x≠0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun i hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h i
    have hn : ∀ᶠ n : ℕ in cofinite, ∀ j, j∈insert i s → F j (a+n • b)≠0 := by
      apply eventually_all.mpr
      intro j
      by_cases hz : F j b=0
      · apply Eventually.of_forall
        intro n hj
        rw [he,hz,mul_zero,add_zero]
        exact ha _ ((Finset.mem_insert.mp hj).resolve_left (by rintro rfl;exact hb hz))
      have hm : Function.Injective (fun n : ℕ => F j a+(n:k)*F j b) :=
        fun _ _ h' => Nat.cast_injective (mul_right_cancel₀ hz (add_left_cancel h'))
      exact (hm.tendsto_cofinite.eventually (eventually_cofinite_ne 0)).mono
        (fun n hn _ => by rw [he];exact hn)
    obtain ⟨n,hn⟩ := hn.exists
    exact ⟨a+n • b,hn⟩

private theorem transfer_vector [Fintype W] [Nonempty W] [Field M] [Algebra ℚ M]
    (f : W → M →ₐ[ℚ] k) (hf : Function.Injective f) (c : W → I → k)
    (hc : ∀ w i, c w i≠0) : ∃ x : M, ∀ i, ∑ w, c w i*f w x ≠ 0 := by
  have hind : LinearIndependent k (fun w => (f w : M → k)) :=
    (linearIndependent_monoidHom M k).comp (fun w => (f w : M →* k))
      (fun a b h => hf (AlgHom.ext fun x => DFunLike.ext_iff.mp h x))
  let F := fun i x => ∑ w, c w i*f w x
  have hn (i) : ∃ x, F i x≠0 := by
    by_contra! he
    let w := Classical.arbitrary W
    apply hc w i
    apply Fintype.linearIndependent_iff.mp hind (fun w => c w i) _ w
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact he x
  have ha (i a b) (n : ℕ) : F i (a+n • b)=F i a+n*F i b := by
    simp only [F,map_add,map_mul,map_natCast,nsmul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm (c _ i) (n:k)]
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨x,hx⟩ := avoid_all F hn ha Finset.univ
  exact ⟨x,fun i => hx i (Finset.mem_univ _)⟩

set_option maxHeartbeats 600000 in
theorem simultaneous_average [Algebra.IsAlgebraic ℚ k]
    (o : (k ≃ₐ[ℚ] k) → I → I) (c : (k ≃ₐ[ℚ] k) → I → k)
    (hc : ∀ σ i, c σ i≠0)
    (hm : ∀ σ τ i, c (σ*τ) (o σ i)=σ (c τ i)*c σ (o σ i))
    (S : Set k) (hs : S.Finite)
    (ht : ∀ σ τ : k ≃ₐ[ℚ] k, Set.EqOn σ τ S → c σ=c τ) :
    ∃ a : I → k, (∀ i, a i≠0) ∧ ∀ σ i, σ (a i)*c σ (o σ i)=a (o σ i) := by
  let M := IntermediateField.adjoin ℚ S
  let : Finite S := hs
  let : FiniteDimensional ℚ M :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  let r := fun σ : k ≃ₐ[ℚ] k => σ.toAlgHom.comp M.val
  let W := Set.range r
  let : Fintype W := Fintype.ofFinite _
  let : Nonempty W := ⟨⟨r 1,1,rfl⟩⟩
  choose rep hrep using fun w : W => w.property
  let act := fun (σ : k ≃ₐ[ℚ] k) (w : W) => (⟨r (σ*rep w),σ*rep w,rfl⟩ : W)
  have hact (σ) (w : W) (x : M) : (act σ w).val x=σ (w.val x) := by
    rw [←hrep w]
    rfl
  have bij (σ) : Function.Bijective (act σ) := by
    have hi : Function.Injective (act σ) := by
      intro v w h
      apply Subtype.ext
      apply AlgHom.ext
      intro x
      apply σ.injective
      rw [←hact,←hact,h]
    exact ⟨hi,Finite.surjective_of_injective hi⟩
  have he (σ) (w : W) : c (rep (act σ w))=c (σ*rep w) := by
    apply ht
    intro x hx
    have hr : r (rep (act σ w))=r (σ*rep w) := hrep (act σ w)
    exact DFunLike.congr_fun hr (⟨x,IntermediateField.subset_adjoin ℚ S hx⟩ : M)
  obtain ⟨x,hx⟩ := transfer_vector (fun w : W => w.val) Subtype.val_injective
    (fun w => c (rep w)) (fun w => hc _)
  refine ⟨fun i => ∑ w : W, c (rep w) i*w.val x,hx,?_⟩
  intro σ i
  rw [map_sum,Finset.sum_mul]
  refine Fintype.sum_bijective (act σ) (bij σ) _ _ ?_
  intro w
  rw [map_mul,hact,he,hm,mul_right_comm]

end
end FctCubeSeven.Cyclic.Special

/-!
The normalized values of principal functions on flex triangles give
a multiplicative cocycle for a permutation action on eight labels.
The finite set of coordinates of one divisor controls this cocycle.
A second averaging removes the scalar ambiguity from the squares.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace
open Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k] {ζ j : k} {Z v : Vec k}
    {Q : Divisor k}
    {o : (k ≃ₐ[ℚ] k) → Idx → Idx}

theorem descend_row [Algebra.IsAlgebraic ℚ k]
    (t : Idx → k) (ht : Function.Injective t)
    (ho : ∀ (σ : k ≃ₐ[ℚ] k) i, σ (t i)=t (o σ i))
    (u : Idx → Idx → k) (hu : ∀ i, u i i=1)
    (hc : ∀ i l r, u i l*u l r=u i r)
    (hg : ∀ (σ : k ≃ₐ[ℚ] k) i l, σ (u i l ^ 2)=u (o σ i) (o σ l) ^ 2) :
    ∃ d : Idx → k, (∀ i, d i≠0) ∧ (∀ (σ : k ≃ₐ[ℚ] k) i, σ (d i)=d (o σ i)) ∧
      ∀ i l, u i l ^ 2=d l/d i := by
  have hm (σ τ) (i : Idx) : o (σ*τ) i=o σ (o τ i) := by
    apply ht
    rw [←ho,←ho,←ho]
    rfl
  have hn (i l) : u i l≠0 :=
    left_ne_zero_of_mul (show u i l*u l i≠0 by rw [hc,hu];exact one_ne_zero)
  let c := fun σ (_ : Unit) => u (o σ none) none ^ 2
  have he (σ τ : k ≃ₐ[ℚ] k) (i : Unit) : c (σ*τ) i=σ (c τ i)*c σ i := by
    dsimp only [c]
    rw [hm,hg,←mul_pow,hc]
  have hs (σ τ : k ≃ₐ[ℚ] k) (h : Set.EqOn σ τ {t none}) : c σ=c τ := by
    have h0 : o σ none=o τ none :=
      ht ((ho σ none).symm.trans ((h (Set.mem_singleton _)).trans (ho τ none)))
    simp only [c,h0]
  obtain ⟨a,ha,hb⟩ := simultaneous_average (fun _ => id) c
    (fun _ _ => pow_ne_zero _ (hn _ _)) he _ (Set.finite_singleton _) hs
  refine ⟨fun i => a ()*u none i ^ 2,fun i => mul_ne_zero (ha _) (pow_ne_zero _ (hn _ _)),?_,?_⟩
  · intro σ i
    have h : σ (a ())*u (o σ none) none ^ 2=a () := hb σ ()
    rw [map_mul,hg,←hc (o σ none) none (o σ i),mul_pow,←mul_assoc,h]
  intro i l
  apply (eq_div_iff (mul_ne_zero (ha _) (pow_ne_zero _ (hn _ _)))).mpr
  rw [mul_left_comm,mul_comm (u i l ^ 2),←mul_pow,hc]

private theorem finite_support (N : Mat k) (Q : Divisor k) :
    ∃ S : Set k, S.Finite ∧ ∀ σ τ : k ≃ₐ[ℚ] k, Set.EqOn σ τ S →
      push (Passport.move N σ) Q=push (Passport.move N τ) Q := by
  let S := ⋃ p ∈ Q.toFinset, Set.range (N⁻¹ *ᵥ p.1)
  refine ⟨S,Q.toFinset.finite_toSet.biUnion (fun _ _ => Set.finite_range _),?_⟩
  intro σ τ h
  apply List.map_congr_left
  intro p hp
  have he : σ ∘ (N⁻¹ *ᵥ p.1)=τ ∘ (N⁻¹ *ᵥ p.1) := by
    funext i
    apply h
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hp,i,rfl⟩⟩
  simp only [Passport.move,he]

variable {N : Mat k} [IsAlgClosed k] [CharZero L] [Algebra (Fr k) L] [IsAlgClosed L]
    {g : (k ≃ₐ[ℚ] k) → Vec k → k}

theorem pin_law (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hc : Clean Z) (hn : Z≠0)
    (hN : N.det≠0) (he : ∀ σ, Passport.move N σ Z=Z)
    (m : ∀ σ, Motion ζ σ (Passport.move N σ)) (hq : Away Q)
    (hg : ∀ σ, Realizes L Z (minus (push (Passport.move N σ) Q) Q) 1 (g σ))
    (hj : ∀ σ, g σ Z=1) (σ τ : k ≃ₐ[ℚ] k) (i : Idx) :
    eAt ζ (g (σ*τ)) ((m σ).label i)=σ (eAt ζ (g τ) i)*eAt ζ (g σ) ((m σ).label i) := by
  have h := (m σ).realizes hz (.inl (he σ)) (hg τ)
  have hp : push (Passport.move N σ) (push (Passport.move N τ) Q) =
      push (Passport.move N (σ*τ)) Q := by
    simp only [push,List.map_map,Function.comp_def,Passport.move_mul σ τ hN]
  rw [push_minus,hp] at h
  have ht : Realizes L Z (minus (push (Passport.move N (σ*τ)) Q) Q) 1
      (fun P => (m σ).conjugate (g τ) P*g σ P) := by
    apply (h.combine (hg σ)).replace
    intro ι V hV u hu hn
    rw [prod_append,prod_minus,prod_minus,prod_minus,div_mul_div_cancel₀
      (prod_distance_ne hV hu hn ((m σ).away hz hq).valid)]
  have hZ : g (σ*τ) Z=(m σ).conjugate (g τ) Z*g σ Z := by
    have h0 := (m σ).on_mark (hg τ).1 Z
    rw [he,hj,map_one] at h0
    rw [hj,hj,h0,one_mul]
  rw [eAt_agree hz ((hg (σ*τ)).agree ht hc hn hZ),eAt_prod,(m σ).evaluation hz hv (hg τ).1]

theorem average_pins [Algebra.IsAlgebraic ℚ k]
    (hz : IsPrimitiveRoot ζ 7) (hv : Above v j) (hc : Clean Z) (hn : Z≠0)
    (hN : N.det≠0) (he : ∀ σ, Passport.move N σ Z=Z)
    (m : ∀ σ, Motion ζ σ (Passport.move N σ)) (hq : Away Q)
    (hg : ∀ σ, Realizes L Z (minus (push (Passport.move N σ) Q) Q) 1 (g σ))
    (hj : ∀ σ, g σ Z=1) :
    ∃ a : Idx → k, (∀ i, a i≠0) ∧
      ∀ (σ : k ≃ₐ[ℚ] k) i, σ (a i)*eAt ζ (g σ) ((m σ).label i)=a ((m σ).label i) := by
  obtain ⟨S,hs,ht⟩ := finite_support N Q
  refine simultaneous_average (fun σ => (m σ).label) (fun σ => eAt ζ (g σ))
    (fun σ => (hg σ).nonzero hz) (pin_law hz hv hc hn hN he m hq hg hj) S hs ?_
  intro σ τ h
  have hh := hg σ
  rw [ht σ τ h] at hh
  exact funext (eAt_agree hz (hh.agree (hg τ) hc hn ((hj σ).trans (hj τ).symm)))

end
end FctCubeSeven.Cyclic.Special

/-!
Geometric Kummer lift over an algebraic closure of the rationals.
A fixed elliptic period need not have a fixed divisor representative.
The common rational anchor normalizes all comparison functions before
averaging; the resulting eight coordinates themselves are equivariant.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm AffineRing Matrix KleinDiv.Fibre TripleTrace
open Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k L : Type} [Field k] [Field L] [CharZero k] {ζ j : k} {Z : Vec k}
    {Q P : Divisor k} {X : Period k} {N : Mat k} [IsAlgClosed k]

private theorem normalized_pins (L : Type) [Field L] [CharZero L]
    (hz : IsPrimitiveRoot ζ 7) (hv : Above Z j)
    (s : ∀ σ, Motion ζ σ (Passport.move N σ)) (he : ∀ σ, Passport.move N σ Z=Z)
    (hq : separated ζ Z Q) (hm : ∀ σ, periods ζ (push (Passport.move N σ) Q)=periods ζ Q) :
    ∃ g : (k ≃ₐ[ℚ] k) → Vec k → k, (∀ σ, Realizes L Z
      (minus (push (Passport.move N σ) (triple Q)) (triple Q)) 1 (g σ)) ∧ ∀ σ, g σ Z=1 := by
  have hc : Clean Z := hv.quartic
  have h (σ : k ≃ₐ[ℚ] k) := pin_diff L hz hv hc hv.ne_zero
    (((s σ).separated hz hv hc (he σ) hq).off hz hv hc) (hq.off hz hv hc)
    (weight_push _ Q) (hm σ)
  choose g hg hg' using h
  exact ⟨g,fun σ => by rw [push_triple];exact hg σ,hg'⟩

private theorem adjust {K : Type} [Field K] {x y a b r u v : K}
    (ha : a≠0) (hu : u≠0) (h : x=r*y*(v/u)) :
    x*(b/a)=r*(y*(b*v/(a*u))) := by
  rw [h]
  field_simp

variable [Algebra.IsAlgebraic ℚ k] [CharZero L] [Algebra (Fr k) L] [IsAlgClosed L]

set_option maxHeartbeats 700000 in
private theorem marked_lift
    (hz : IsPrimitiveRoot ζ 7) (hv : Above Z j) (hN : N.det≠0)
    (s : ∀ σ, Motion ζ σ (Passport.move N σ)) (he : ∀ σ, Passport.move N σ Z=Z)
    (hx : effective ζ X) (hfix : ∀ σ i l,
      action σ (X i l)=X ((s σ).label i) ((s σ).label l))
    (hp : Away P) (hq : Away Q) (wp : weight P=0)
    (h2 : (2:ℕ) • periods ζ P=periods ζ Q) (h9 : periods ζ Q=(9:ℕ) • X)
    (hm : ∀ σ, periods ζ (push (Passport.move N σ) Q)=periods ζ Q)
    {f : Vec k → k} (hf : Realizes L Z (minus (P++P) Q) 1 f)
    {g : (k ≃ₐ[ℚ] k) → Vec k → k}
    (hg : ∀ σ, Realizes L Z (minus (push (Passport.move N σ) Q) Q) 1 (g σ))
    (hj : ∀ σ, g σ Z=1) :
    ∃ (W : Period k) (d : Idx → k), effective ζ W ∧
      (∀ i, d i≠0) ∧ (∀ (σ:k ≃ₐ[ℚ] k) i, σ (d i)=d ((s σ).label i)) ∧
      SquareLift (fun σ : k ≃ₐ[ℚ] k => σ) (fun σ => (s σ).label) X W (fun i l => d l/d i) := by
  obtain ⟨a,ha,ha'⟩ := average_pins hz hv hv.quartic hv.ne_zero hN he s hq hg hj
  let u := fun i l => orient ζ P f i l*(a l/a i)
  have hu (i) : u i i=1 := by
    simp only [u,orient,slope_diag,div_self (ha i),div_self (hf.nonzero hz i),one_mul]
  have hc (i l r) : u i l*u l r=u i r := by
    dsimp only [u]
    rw [mul_mul_mul_comm,orient_chain hz hp wp hf,mul_comm (a l/a i),div_mul_div_cancel₀ (ha l)]
  have ht (σ : k ≃ₐ[ℚ] k) (i l : Idx) : σ (u i l)=
      character (action σ (periods ζ P i l)-periods ζ P ((s σ).label i) ((s σ).label l))*
      u ((s σ).label i) ((s σ).label l) := by
    dsimp only [u]
    rw [map_mul,map_div₀,←ha' σ l,←ha' σ i]
    exact adjust ((map_ne_zero σ).mpr (ha i))
      ((hg σ).nonzero hz _)
      ((s σ).mark_transfer hz hv (.inl (he σ)) hp hq h2 (hm σ) hf (hg σ) i l)
  have hs (σ : k ≃ₐ[ℚ] k) (i l) : σ (u i l ^ 2)=u ((s σ).label i) ((s σ).label l) ^ 2 := by
    rw [map_pow,ht,mul_pow,char_square,one_mul]
  have ho (σ : k ≃ₐ[ℚ] k) (i) : σ (atLabel ζ Z i)=atLabel ζ Z ((s σ).label i) := by
    rw [(s σ).labels hz,he]
  obtain ⟨d,hd,hd',hd''⟩ := descend_row (o:=fun σ => (s σ).label)
    (atLabel ζ Z) (hv.label_inj hz) ho u hu hc hs
  obtain ⟨W,hW,hr⟩ := shifted_lift (ρ:=fun σ : k ≃ₐ[ℚ] k => σ) (o:=fun σ => (s σ).label)
    (d:=fun i l => d l/d i) hx (effective.periods hp.valid wp ζ) (h2.trans h9)
    hfix hu hc (fun i l _ => hd'' i l) ht
  exact ⟨W,d,hW,hd,hd',hr⟩

set_option maxHeartbeats 750000 in
theorem global_lift (hz : IsPrimitiveRoot ζ 7) (hN : N.det ≠ 0)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : ∀ σ, Motion ζ σ (Passport.move N σ)) (hx : effective ζ X)
    (hfix : ∀ σ i l, action σ (X i l)=X ((s σ).label i) ((s σ).label l)) :
    ∃ (W : Period k) (d : Idx → k), effective ζ W ∧
      (∀ i, d i≠0) ∧ (∀ (σ:k ≃ₐ[ℚ] k) i, σ (d i)=d ((s σ).label i)) ∧
      SquareLift (fun σ : k ≃ₐ[ℚ] k => σ) (fun σ => (s σ).label) X W (fun i l => d l/d i) := by
  let : CharZero (Fr k) := charZero_of_injective_ringHom
    (((algebraMap (R k) (Fr k)).comp (algebraMap k (R k))).injective)
  let L := AlgebraicClosure (Fr k)
  let Z := N *ᵥ Pull.incl p
  have he (σ) : Passport.move N σ Z=Z := Passport.move_anchor σ hN p
  have hc : Clean Z := hv.quartic
  obtain ⟨D,hd,hw,hd'⟩ := (show effective ζ X from hx)
  obtain ⟨B,hb,wb,eb⟩ := mobile hz hv hc hv.ne_zero hd hw
  obtain ⟨A,ha,wa,ea⟩ := half_mobile hz hv hc hv.ne_zero hd hw
  have em (σ) : periods ζ (push (Passport.move N σ) B)=periods ζ B := by
    apply (s σ).fixes hz hv hb.1.valid
    intro i l
    rw [eb,hd']
    simp only [Pi.smul_apply,map_nsmul,hfix]
  obtain ⟨g,hg,hj⟩ := normalized_pins L hz hv s he hb em
  have e2 : (2:ℕ) • periods ζ A=periods ζ B := ea.trans eb.symm
  obtain ⟨f,hf,_⟩ := pin_half L hz hv hc hv.ne_zero (ha.off hz hv hc)
    (hb.off hz hv hc) wa wb e2
  refine marked_lift hz hv hN s he hx hfix ha.1.triple hb.1.triple
    (by rw [weight_triple,wa,mul_zero]) ?_ ?_ ?_ hf hg hj
  · rw [periods_triple,periods_triple,←e2]
    abel
  · rw [periods_triple,eb,hd']
    abel
  intro σ
  rw [push_triple,periods_triple,em,periods_triple]

end
end FctCubeSeven.Cyclic.Special

/-!
Every geometric two-torsion tuple has a sign on each of the
eight labels. To prove this, move its representing divisor, use
the marked function of twice that divisor, and cancel the signed
elliptic products around a triangle. The opposite Paley rows give
the parity of the eight signs without a separate Jacobian order.
-/
namespace FctCubeSeven.Cyclic.Special

open Octic Octic.Flex KleinDiv.Fibre AffineRing KleinTangent
open FctCubeSeven.Cyclic.Norm (Vec traceHom)
open scoped Classical
noncomputable section

variable {k : Type} [Field k] {ζ j:k} {v:Vec k} {X:Period k}

theorem char_unit (P:(E k).Point) : character P≠0 := by
  intro he
  have hs := char_square P
  rw [he,zero_pow (by decide : (2:ℕ)≠0)] at hs
  exact zero_ne_one hs

variable [CharZero k]

omit [CharZero k] in
theorem point_two (ht : (2:ℕ) • X=0) (i l:Idx) : (2:ℕ) • X i l=0 :=
  congrFun (congrFun ht i) l

theorem effective.diag (h:effective ζ X) (i:Idx) : X i i=0 := by
  obtain ⟨D,_,_,rfl⟩ := h
  exact periods_diag i

theorem effective.flip (h:effective ζ X) (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (i l:Idx) : X i l= -X l i := by
  obtain ⟨D,hD,hw,rfl⟩ := h
  exact periods_flip hz hv D hD hw i l

variable [IsAlgClosed k]

theorem triple_two {A:Type} [AddCommGroup A] {x:A} (h:(2:ℕ) • x=0) : (3:ℕ) • x=x := by
  rw [show (3:ℕ)=2+1 from rfl,add_smul,h,one_smul,zero_add]

private theorem marks (h:effective ζ X) (ht:(2:ℕ) • X=0) (hz:IsPrimitiveRoot ζ 7)
    (hv:Above v j) :
    ∃ (D:Divisor k) (e:Idx→k), Away D ∧ weight D=0 ∧ (∀ i,e i≠0) ∧
      ∀ i l,e l=e i*character (X i l)*slope ζ D i l := by
  obtain ⟨A,hA,ha,he⟩ := h
  obtain ⟨D,hD,hd,hm⟩ := mobile hz hv (Z:=axis k) axis_corner.1 axis_corner.2.1 hA ha
  rw [he,triple_two ht] at hm
  have ho := hD.1.off_axis hz
  have hk : periods ζ (D++D)=0 := by rw [periods_append,hm,←two_nsmul,ht]
  let : CharZero (Fr k) := charZero_of_injective_ringHom
    (((algebraMap (R k) (Fr k)).comp (algebraMap k (R k))).injective)
  let L := AlgebraicClosure (Fr k)
  obtain ⟨f,hf,_⟩ := pin L hz hv axis_corner.1 axis_corner.2.1 (ho.append ho)
    (by rw [weight_pair,hd,zero_add]) (fun i l => congrFun (congrFun hk i) l)
  have hf' : Realizes L (axis k) (triple D) 2 f := by
    apply hf.replace
    intros
    rw [prod_triple,prod_append,prod_triple,pow_one]
    rw [mul_pow,sq]
  have hw : weight (triple D)=0 := by rw [weight_triple,hd,mul_zero]
  have hx : periods ζ (triple D)=X := by rw [periods_triple,hm,triple_two ht]
  refine ⟨triple D,eAt ζ f,hD.1.triple,hw,eAt_origin hz (fun p hp => hf.2.1 p (.inl hp)),?_⟩
  intro i l
  by_cases hi:i=l
  · subst l
    rw [slope_diag,←hx,periods_diag,char_zero,mul_one,mul_one]
  rw [slope,ite_eq_right hi]
  have H := hf'.character hz hv hD.1.triple hw i l hi (by rw [hx];exact point_two ht i l)
  rwa [hx] at H

theorem effective.character_triangle (h:effective ζ X) (ht:(2:ℕ) • X=0)
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) (i l r:Idx) :
    character (X i l)*character (X l r)=character (X i r) := by
  obtain ⟨D,e,hD,hd,hn,he⟩ := marks h ht hz hv
  have ha := he i r
  rw [he l r,he i l,←slope_chain hz hD hd i l r] at ha
  apply mul_left_cancel₀ (hn i)
  apply mul_right_cancel₀ (mul_ne_zero (slope_ne hz hD i l) (slope_ne hz hD l r))
  linear_combination ha


theorem effective.row_sign (h:effective ζ X) (ht:(2:ℕ) • X=0)
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) (i:Idx) (u:ZMod 7) :
    character (traceHom hz [.d] (X i (index i u)))=
      character (X i (index i (u+1)))*character (X i (index i (u+2)))*
      character (X i (index i (u+4))) := by
  obtain ⟨D,hD,hw,rfl⟩ := h
  rw [←row_trace hz hv D hD hw i u,
    character_add _ _ (by rw [smul_add,point_two ht,point_two ht,zero_add]) (point_two ht _ _),
    character_add _ _ (point_two ht _ _) (point_two ht _ _)]

omit [IsAlgClosed k] in
theorem effective.symmetric (h:effective ζ X) (ht:(2:ℕ) • X=0)
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) (i l:Idx) : X i l=X l i := by
  have hh := point_two ht l i
  rw [two_nsmul,add_eq_zero_iff_eq_neg] at hh
  exact (h.flip hz hv i l).trans hh.symm

omit [IsAlgClosed k] [CharZero k] in
private theorem sign_product (m:Idx→k) (hm:∀ i,m i^2=1)
    (he:m none*m (some 1)*m (some 2)*m (some 4)=
      m (some 0)*m (some 6)*m (some 3)*m (some 5)) : (∏ i,m i)=1 := by
  let w : List Idx := [none,some 1,some 2,some 4,some 0,some 6,some 3,some 5]
  have hw : w.Nodup := by decide +kernel
  have hs : w.toFinset=Finset.univ := by decide +kernel
  rw [←hs,List.prod_toFinset m hw]
  simp only [w,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  calc
    _ = m none*m (some 1)*m (some 2)*m (some 4)*
        (m (some 0)*m (some 6)*m (some 3)*m (some 5)) := by ac_rfl
    _ = 1 := by rw [he,←sq,mul_pow,mul_pow,mul_pow,hm,hm,hm,hm,one_mul,one_mul,one_mul]

set_option maxHeartbeats 800000 in
theorem effective.signs (h:effective ζ X) (ht:(2:ℕ) • X=0)
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) :
    ∃ m:Idx→k, (∀ i,m i^2=1) ∧ (∏ i,m i)=1 ∧ ∀ i l, character (X i l)=m i*m l := by
  let m (i:Idx) := character (X i none)
  have hm (i:Idx) : m i^2=1 := char_square _
  have eq (i l:Idx) : character (X i l)=m i*m l := by
    rw [←h.character_triangle ht hz hv i none l,h.symmetric ht hz hv none l]
  refine ⟨m,hm,sign_product m hm ?_,eq⟩
  have a := h.row_sign ht hz hv none 0
  have b := h.row_sign ht hz hv (some 0) 0
  rw [show index none 0=some 0 by decide +kernel,show index none (0+1)=some 1 by decide +kernel,
    show index none (0+2)=some 2 by decide +kernel,show index none (0+4)=some 4 by decide +kernel,
    h.symmetric ht hz hv none (some 0)] at a
  rw [show index (some 0) 0=none by decide +kernel,show index (some 0) (0+1)=some 6 by decide +kernel,
    show index (some 0) (0+2)=some 3 by decide +kernel,show index (some 0) (0+4)=some 5 by decide +kernel] at b
  have E := a.symm.trans b
  have triple (p q r s:Idx) : m p*m q*(m p*m r)*(m p*m s)=m p*m q*m r*m s := by
    linear_combination m p*m q*m r*m s * hm p
  simpa only [eq,triple] using E

end
end FctCubeSeven.Cyclic.Special

/-!
An explicit action of the oriented Paley trace on the rational
point of order two. Evaluate its three summands over the seventh
cyclotomic field, then apply two ordinary secants. The resulting
point lies on the other character coset.
-/
namespace FctCubeSeven.Cyclic.Special
open Matrix Family TripleTrace Octic Octic.Flex WeierstrassCurve WeierstrassCurve.Affine
open FctCubeSeven.Cyclic.Norm (Vec rot traceHom trace_diff clean_rot)
open scoped Classical
noncomputable section

variable {k:Type} [Field k] {t:k}

private def poly (t:k) := t^6+t^5+t^4+t^3+t^2+t+1

private theorem root_eq (ht:IsPrimitiveRoot t 7) : poly t=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ht.ne_one (by decide)))
  unfold poly
  linear_combination ht.pow_eq_one

variable [CharZero k]

omit [CharZero k] in
private theorem some_eq {a b c d:k} (h:(E k).Nonsingular a b) (ha:a=c) (hb:b=d) :
    ∃ g:(E k).Nonsingular c d, Point.some _ _ h=Point.some _ _ g := by
  subst c d
  exact ⟨h,rfl⟩

private theorem atValue {P:Vec k} (hp:Clean P) {x y:k}
    (hn:P 0*P 1*P 2≠0)
    (hx:4*U (P 0) (P 1) (P 2)=(7-x)*(P 0*P 1*P 2))
    (hy:4*W (P 0) (P 1) (P 2)=y*(P 0*P 1*P 2)) :
    ∃ h:(E k).Nonsingular x y, value P=Point.some _ _ h := by
  rw [value_eq hp,image_finite hp hn]
  apply some_eq
  · rw [X,(div_eq_iff hn).mpr hx,sub_sub_cancel]
  · exact (div_eq_iff hn).mpr hy

omit [CharZero k] in
private theorem atLine {x y a b:k} (p:(E k).Nonsingular x y) (q:(E k).Nonsingular a b)
    (l:k) {u v:k} (hne:x≠a) (hl:y-b=l*(x-a)) (hu:l^2-x-a=u) (hv:l*(x-u)-y=v) :
    ∃ r:(E k).Nonsingular u v, Point.some _ _ p+Point.some _ _ q=Point.some _ _ r := by
  rw [Point.add_some (fun e => hne e.1)]
  apply some_eq
  · rw [slope_of_X_ne hne,(div_eq_iff (sub_ne_zero.mpr hne)).mpr hl]
    simpa [addX,E] using hu
  rw [slope_of_X_ne hne,(div_eq_iff (sub_ne_zero.mpr hne)).mpr hl]
  simp only [addY,negY,negAddY,addX,E,zero_mul,add_zero,sub_zero,hu]
  linear_combination hv

private def seed (t:k) : Vec k := ![(1),(-t^5-t^4-t^3-t^2-1),(-t^5-t^2-1)]
omit [CharZero k] in
private theorem seed_clean (ht:poly t=0) : Clean (seed t) := by
  simp [Clean,klein,seed]
  unfold poly at ht
  linear_combination (t^14+2*t^13+3*t^12+5*t^11+4*t^10+6*t^9+8*t^8+5*t^7+6*t^6+4*t^5+3*t^4+2*t^3+t-1)*ht

set_option maxHeartbeats 1600000 in
private theorem point0 (ht:poly t=0) (hp:Clean (seed t)) :
    ∃ h:(E k).Nonsingular (7) (0),
      value (seed t)=Point.some _ _ h := by
  apply atValue hp
  all_goals
    simp only [seed,U,W,Cyclic.V,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    unfold poly at ht
  · intro hp
    have H : (1:k)=0 := by
      linear_combination (t^5+t^2-1)*hp+(-t^9-2*t^6+t^5-t^4+t^2-2*t+2)*ht
    norm_num at H
  · linear_combination (-4*t^9-4*t^8-4*t^7-8*t^6-4*t^4-8*t^3)*ht
  · linear_combination (4*t^9+12*t^8+12*t^7+8*t^6+8*t^5+12*t^4+32*t^3+16*t^2-8*t+8)*ht

set_option maxHeartbeats 1600000 in
private theorem point1 (ht:poly t=0) (hp:Clean (diagonalM t *ᵥ (seed t))) :
    ∃ h:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (8*t^5-12*t^4-32*t^3-24*t^2-16*t-8),
      value (diagonalM t *ᵥ (seed t))=Point.some _ _ h := by
  apply atValue hp
  all_goals
    simp only [seed,U,W,Cyclic.V,diagonal_vec,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    unfold poly at ht
  · intro hp
    have H : (1:k)=0 := by
      linear_combination (t^5+t^2-1)*hp+(-t^16-2*t^13+t^12-t^11+t^9-2*t^8+2*t^7-t+1)*ht
    norm_num at H
  · linear_combination (-4*t^19-4*t^18-4*t^17-8*t^16-4*t^15-20*t^14-12*t^13-4*t^12-20*t^11+4*t^10-12*t^9-8*t^8+8*t^7-8*t^6+4*t^5)*ht
  · linear_combination (12*t^19+12*t^18+4*t^17+16*t^16+12*t^15+52*t^14+44*t^13+20*t^12+60*t^11+4*t^10+28*t^9+32*t^8-16*t^7+16*t^6-4*t^5-8*t^4)*ht

set_option maxHeartbeats 1600000 in
private theorem point2 (ht:poly t=0) (hp:Clean (diagonalM t *ᵥ (rot (seed t)))) :
    ∃ h:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (-40*t^5-24*t^4-8*t^3-20*t^2-32*t-16),
      value (diagonalM t *ᵥ (rot (seed t)))=Point.some _ _ h := by
  apply atValue hp
  all_goals
    simp only [seed,U,W,Cyclic.V,rot,diagonal_vec,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    unfold poly at ht
  · intro hp
    have H : (1:k)=0 := by
      linear_combination (t^5+t^2-1)*hp+(-t^16-2*t^13+t^12-t^11+t^9-2*t^8+2*t^7-t+1)*ht
    norm_num at H
  · linear_combination (-8*t^16-4*t^15-20*t^13-8*t^12-12*t^11-16*t^10-16*t^8-4*t^7-4*t^5)*ht
  · linear_combination (-8*t^18+40*t^16+20*t^15+16*t^14+60*t^13+40*t^12+68*t^11+48*t^10+24*t^9+48*t^8+20*t^7+16*t^6+4*t^5+8*t^4)*ht

set_option maxHeartbeats 1600000 in
private theorem point3 (ht:poly t=0) (hp:Clean (diagonalM t *ᵥ (rot (rot (seed t))))) :
    ∃ h:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (32*t^5+8*t^4+40*t^3+16*t^2+20*t+24),
      value (diagonalM t *ᵥ (rot (rot (seed t))))=Point.some _ _ h := by
  apply atValue hp
  all_goals
    simp only [seed,U,W,Cyclic.V,rot,diagonal_vec,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    unfold poly at ht
  · intro hp
    have H : (1:k)=0 := by
      linear_combination (t^5+t^2-1)*hp+(-t^16-2*t^13+t^12-t^11+t^9-2*t^8+2*t^7-t+1)*ht
    norm_num at H
  · linear_combination (8*t^16+4*t^14+12*t^13-8*t^12+20*t^11-4*t^10-8*t^9+12*t^8-12*t^7+8*t^6-4*t^5)*ht
  · linear_combination (-32*t^16-8*t^15-28*t^14-44*t^13+24*t^12-84*t^11+20*t^10-52*t^8+44*t^7-48*t^6+20*t^5-8*t^4)*ht

private theorem sum1 (ht:poly t=0)
    (p:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (8*t^5-12*t^4-32*t^3-24*t^2-16*t-8))
    (q:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (-40*t^5-24*t^4-8*t^3-20*t^2-32*t-16)) :
    ∃ h:(E k).Nonsingular (4*t^4+4*t^3-1) (8*t^5+4*t^4-4*t^3-8*t^2),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (-2*t^5-2*t^3-2*t^2-2*t+1)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (-2*t^5-t^4-2*t^3-t-1)*hp+(16*t^4-16*t^3-4*t^2-20*t+28)*ht
    norm_num at H
  · linear_combination (16*t^4-24*t^3+8*t^2+8)*ht
  · linear_combination (4*t^4-4*t^3+8*t^2+4)*ht
  · linear_combination (16*t^3+8*t^2+8*t+8)*ht

private theorem sum2 (ht:poly t=0)
    (p:(E k).Nonsingular (4*t^4+4*t^3-1) (8*t^5+4*t^4-4*t^3-8*t^2))
    (q:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (32*t^5+8*t^4+40*t^3+16*t^2+20*t+24)) :
    ∃ h:(E k).Nonsingular (t^4+t^2+t-3) (0),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (2*t^5+t^4+2*t^3+3*t^2+3*t+3)
  · intro hp
    have H : (56:k)=0 := by
      linear_combination (-2*t^5+2*t^4+5*t^3+t+1)*hp+(-16*t^4+40*t^3-52*t+64)*ht
    norm_num at H
  · linear_combination (16*t^4-16*t^3+20*t^2+16*t)*ht
  · linear_combination (4*t^4+5*t^2+7*t+6)*ht
  · linear_combination (6*t^3+5*t^2-3*t+6)*ht

private theorem last_ne (ht:poly t=0) : (t^4+t^2+t-3)≠7 := by
  unfold poly at ht
  intro hp
  have H : (112:k)=0 := by
    linear_combination (-t^4-t^2-t-11)*hp+(t^2-t+2)*ht
  norm_num at H

/- The tangent Y=0 has intersection divisor three times the first
axis plus the last axis. The following six secants compute all
ordered elliptic images of this canonical divisor. -/


private theorem sumK1 (ht:poly t=0)
    (p:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (8*t^5-12*t^4-32*t^3-24*t^2-16*t-8))
    (q:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (32*t^5+8*t^4+40*t^3+16*t^2+20*t+24)) :
    ∃ h:(E k).Nonsingular (-4*t^5-4*t^4-4*t^3-4*t^2-5) (4*t^5-4*t^4+12*t^3+4*t^2+8*t+4),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (2*t^5+2*t+3)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (-2*t^5-2*t^4-t^2-t-1)*hp+(-16*t^4-8*t^3-16*t^2-32*t+20)*ht
    norm_num at H
  · linear_combination (16*t^4-8*t^3+24*t^2-8)*ht
  · linear_combination (4*t^4-4*t^3+8)*ht
  · linear_combination (8*t^4-8*t^3-8*t^2+16)*ht

private theorem sumL1 (ht:poly t=0)
    (p:(E k).Nonsingular (-4*t^5-4*t^4-4*t^3-4*t^2-5) (4*t^5-4*t^4+12*t^3+4*t^2+8*t+4))
    (q:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (8*t^5-12*t^4-32*t^3-24*t^2-16*t-8)) :
    ∃ h:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (-8*t^5+12*t^4+32*t^3+24*t^2+16*t+8),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (-2*t^5-4*t^3-2*t^2+1)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (t^5+t^4-2*t^2+2*t-2)*hp+(4*t^4-8*t^2-12*t+20)*ht
    norm_num at H
  · linear_combination (-8*t^4+8*t^3-8*t^2+8*t+16)*ht
  · linear_combination (4*t^4-4*t^3+16*t^2-8*t+8)*ht
  · linear_combination (8*t^4-8*t^3+8*t^2-8*t-16)*ht

private theorem sumK2 (ht:poly t=0)
    (p:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (-40*t^5-24*t^4-8*t^3-20*t^2-32*t-16))
    (q:(E k).Nonsingular (-4*t^4-8*t^3-8*t^2-1) (8*t^5-12*t^4-32*t^3-24*t^2-16*t-8)) :
    ∃ h:(E k).Nonsingular (4*t^4+4*t^3-1) (8*t^5+4*t^4-4*t^3-8*t^2),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (-2*t^5-2*t^3-2*t^2-2*t+1)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (2*t^5+t^4+2*t^3+t+1)*hp+(16*t^4-16*t^3-4*t^2-20*t+28)*ht
    norm_num at H
  · linear_combination (-16*t^4+24*t^3-8*t^2-8)*ht
  · linear_combination (4*t^4-4*t^3+8*t^2+4)*ht
  · linear_combination (16*t^4-8*t^3+16*t^2+8*t+16)*ht

private theorem sumL2 (ht:poly t=0)
    (p:(E k).Nonsingular (4*t^4+4*t^3-1) (8*t^5+4*t^4-4*t^3-8*t^2))
    (q:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (-40*t^5-24*t^4-8*t^3-20*t^2-32*t-16)) :
    ∃ h:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (40*t^5+24*t^4+8*t^3+20*t^2+32*t+16),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (-2*t^5+2*t^4+2*t^3+2*t^2+3)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (-t^5+t^4-t^3-3*t-3)*hp+(8*t^4-12*t^3+12*t^2-4*t+28)*ht
    norm_num at H
  · linear_combination (16*t^4-24*t^3-8*t^2-8*t+16)*ht
  · linear_combination (4*t^4-12*t^3+4*t^2+4*t+12)*ht
  · linear_combination (-16*t^4+24*t^3+8*t^2+8*t-16)*ht

private theorem sumK3 (ht:poly t=0)
    (p:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (32*t^5+8*t^4+40*t^3+16*t^2+20*t+24))
    (q:(E k).Nonsingular (-8*t^5-4*t^2-8*t-1) (-40*t^5-24*t^4-8*t^3-20*t^2-32*t-16)) :
    ∃ h:(E k).Nonsingular (4*t^5+4*t^2-1) (-12*t^5-8*t^4-8*t^3-4*t^2-16*t-8),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (2*t^3+2*t^2+3)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (-t^4-2*t^3-t^2-2*t-1)*hp+(16*t^3+16*t^2-8*t+36)*ht
    norm_num at H
  · linear_combination (16-32*t^2)*ht
  · linear_combination (4)*ht
  · linear_combination (8*t^2+8)*ht

private theorem sumL3 (ht:poly t=0)
    (p:(E k).Nonsingular (4*t^5+4*t^2-1) (-12*t^5-8*t^4-8*t^3-4*t^2-16*t-8))
    (q:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (32*t^5+8*t^4+40*t^3+16*t^2+20*t+24)) :
    ∃ h:(E k).Nonsingular (8*t^5+8*t^3+8*t^2+4*t+7) (-32*t^5-8*t^4-40*t^3-16*t^2-20*t-24),
      Point.some _ _ p+Point.some _ _ q=Point.some _ _ h := by
  unfold poly at ht
  apply atLine p q (4*t^5+2*t^4+2*t^3+4*t^2+4*t+5)
  · intro hp
    have H : (28:k)=0 := by
      linear_combination (-2*t^4+t^3+2*t^2+t-2)*hp+(-8*t^3+12*t^2-12*t+12)*ht
    norm_num at H
  · linear_combination (16*t^4-8*t^3+32*t^2+8*t+8)*ht
  · linear_combination (16*t^4+4*t^2+20*t+12)*ht
  · linear_combination (-16*t^4+8*t^3-32*t^2-8*t-8)*ht

private theorem diag_clean (ht:IsPrimitiveRoot t 7) (P:Vec k) (h:Clean P) :
    Clean (diagonalM t *ᵥ P) := by
  have hs : mat t [.d]=diagonalM t := by
    rw [mat,mat,mul_one,gen,show (1:ZMod 7).val=1 from rfl,pow_one]
  rw [←hs]
  exact word_ok ht h _

private theorem tangent_seed (hz:IsPrimitiveRoot t 7) :
    (3:ℕ) • value (diagonalM t *ᵥ (seed t))+value (diagonalM t *ᵥ (rot (rot (seed t))))=0 ∧
    (3:ℕ) • value (diagonalM t *ᵥ (rot (seed t)))+value (diagonalM t *ᵥ (seed t))=0 ∧
    (3:ℕ) • value (diagonalM t *ᵥ (rot (rot (seed t))))+value (diagonalM t *ᵥ (rot (seed t)))=0 := by
  have ht := root_eq hz
  have hp := seed_clean ht
  obtain ⟨p1,h1⟩ := point1 ht (diag_clean hz _ hp)
  obtain ⟨p2,h2⟩ := point2 ht (diag_clean hz _ (clean_rot hp))
  obtain ⟨p3,h3⟩ := point3 ht (diag_clean hz _ (clean_rot (clean_rot hp)))
  rw [h1,h2,h3]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,hq⟩ := sumK1 ht p1 p3
    obtain ⟨r,hr⟩ := sumL1 ht q p1
    have hn : Point.some _ _ r= -Point.some _ _ p1 := by
      rw [Point.neg_some,Point.some.injEq]
      refine ⟨rfl,?_⟩
      simp only [negY,E]
      ring
    rw [hn,←hq] at hr
    calc
      _ = (Point.some _ _ p1+Point.some _ _ p3+Point.some _ _ p1)+Point.some _ _ p1 := by abel
      _ = 0 := by rw [hr,neg_add_cancel]
  · obtain ⟨q,hq⟩ := sumK2 ht p2 p1
    obtain ⟨r,hr⟩ := sumL2 ht q p2
    have hn : Point.some _ _ r= -Point.some _ _ p2 := by
      rw [Point.neg_some,Point.some.injEq]
      refine ⟨rfl,?_⟩
      simp only [negY,E]
      ring
    rw [hn,←hq] at hr
    calc
      _ = (Point.some _ _ p2+Point.some _ _ p1+Point.some _ _ p2)+Point.some _ _ p2 := by abel
      _ = 0 := by rw [hr,neg_add_cancel]
  · obtain ⟨q,hq⟩ := sumK3 ht p3 p2
    obtain ⟨r,hr⟩ := sumL3 ht q p3
    have hn : Point.some _ _ r= -Point.some _ _ p3 := by
      rw [Point.neg_some,Point.some.injEq]
      refine ⟨rfl,?_⟩
      simp only [negY,E]
      ring
    rw [hn,←hq] at hr
    calc
      _ = (Point.some _ _ p3+Point.some _ _ p2+Point.some _ _ p3)+Point.some _ _ p3 := by abel
      _ = 0 := by rw [hr,neg_add_cancel]

omit [CharZero k] in
private theorem raw_seed (ht:poly t=0) :
    rawM (t+t^6) *ᵥ axis k=seed t ∧
    rawM (t+t^6) *ᵥ rot (axis k)=rot (rot (seed t)) := by
  unfold poly at ht
  have h1 : t+t^6= -t^5-t^4-t^3-t^2-1 := by linear_combination ht
  have h2 : 1-(t+t^6)^2= -t^5-t^2-1 := by
    linear_combination (-t^6+t^5-2*t+2)*ht
  constructor <;> rw [raw_vec] <;>
    simp only [Flex.row,rot,axis,seed,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,mul_zero,mul_one,
      zero_add,add_zero] <;> rw [h2,h1]

omit [CharZero k] in
private theorem rot_scalar (u:k) (P:Vec k) : rot (u • P)=u • rot P := by
  funext i
  fin_cases i <;> rfl

private theorem scale_pair (hz:IsPrimitiveRoot t 7) (u:k) (hu:u≠0)
    (P Q:Vec k) (hp:Clean P) (hq:Clean Q)
    (he:(3:ℕ) • value (diagonalM t *ᵥ P)+value (diagonalM t *ᵥ Q)=0) :
    (3:ℕ) • value (diagonalM t *ᵥ (u • P))+value (diagonalM t *ᵥ (u • Q))=0 := by
  rw [mulVec_smul,mulVec_smul,rescale (diag_clean hz P hp) hu,rescale (diag_clean hz Q hq) hu]
  exact he

private theorem tangent_shift (hz:IsPrimitiveRoot t 7) (v:ZMod 7) :
    (3:ℕ) • value (diagonalM t *ᵥ (mat t (changeStep v .s) *ᵥ axis k))+
    value (diagonalM t *ᵥ (mat t (changeStep v .s) *ᵥ rot (axis k)))=0 := by
  have ht := root_eq hz
  have ha := (raw_seed ht).1
  have hb := (raw_seed ht).2
  have hd := inv_ne_zero (d_ne _ (row_parameter t hz.pow_eq_one (hz.ne_one (by decide))))
  have hc (P:Vec k) : cycleM k *ᵥ P=rot P := cycle_vec _
  have hp := seed_clean ht
  rw [changeStep]
  split
  · simp only [mat,mul_one,gen,reflectionM,smul_mulVec,ha,hb]
    exact scale_pair hz _ hd _ _ hp (clean_rot (clean_rot hp)) (tangent_seed hz).1
  split
  · simp only [mat,mul_one,gen,reflectionM,←mulVec_mulVec,smul_mulVec,ha,hb,hc,rot_scalar,Norm.rot3]
    exact scale_pair hz _ hd _ _ (clean_rot hp) hp (tangent_seed hz).2.1
  simp only [mat,mul_one,gen,reflectionM,←mulVec_mulVec,smul_mulVec,ha,hb,hc,rot_scalar,Norm.rot3]
  exact scale_pair hz _ hd _ _ (clean_rot (clean_rot hp)) (clean_rot hp) (tangent_seed hz).2.2

private theorem tangent_outer (hz:IsPrimitiveRoot t 7) {u:ZMod 7} (hu:u≠0) :
    (3:ℕ) • value (diagonalM (t^u.val) *ᵥ (gen t .s *ᵥ axis k))+
    value (diagonalM (t^u.val) *ᵥ (gen t .s *ᵥ rot (axis k)))=0 := by
  have hx : ∀ i:ZMod 7,i≠0 → i.val.Coprime 7 := by decide +kernel
  have h := hz.pow_of_coprime u.val (hx u hu)
  have hm : ∀ i:ZMod 7,i≠0 → i.val*(i⁻¹).val % 7=1 := by decide +kernel
  have ht : (t^u.val)^(u⁻¹).val=t := by
    rw [←pow_mul,←pow_residue t hz,hm u hu,pow_one]
  have he := change_mat _ h (u⁻¹) ((by decide +kernel : ∀ i:ZMod 7, i≠0 → i⁻¹≠0) u hu) [.s]
  simp only [changeWord,List.append_nil,ht,mat,mul_one] at he
  rw [←he]
  exact tangent_shift h _

private theorem diag_list (hz:IsPrimitiveRoot t 7) (i:ZMod 7) :
    mat t (List.replicate i.val .d)=diagonalM (t^i.val) := by
  by_cases hi:i=0
  · subst i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mat,diagonalM]
  simpa only [changeWord,changeStep,List.append_nil,mat,mul_one,gen,
    show (1:ZMod 7).val=1 from rfl,pow_one] using change_mat t hz i hi [.d]

private theorem move_axis (hz:IsPrimitiveRoot t 7) (i l:ZMod 7)
    (P:Vec k) (hp:Clean P) (a:k) (ha:a≠0) (he:diagonalM (t^i.val) *ᵥ P=a • P) :
    value (mat t (Family.code (some i) (some l)) *ᵥ P)=
      value (diagonalM (t^(5*(l-i)^5).val) *ᵥ (gen t .s *ᵥ P)) := by
  let u : ZMod 7 := 5*(l-i)^5
  have hs : Clean (gen t .s *ᵥ P) := by
    simpa only [mat,mul_one] using word_ok hz hp [.s]
  have hd : Clean (diagonalM (t^u.val) *ᵥ (gen t .s *ᵥ P)) := by
    rw [←diag_list hz]
    exact word_ok hz hs _
  rw [Family.code,mat_append,mat,diag_list hz,diag_list hz,←mulVec_mulVec,←mulVec_mulVec,
    he,mulVec_smul,mulVec_smul,rescale hd ha]

private theorem tangent_finite (hz:IsPrimitiveRoot t 7) (i l:ZMod 7) (hi:i≠l) :
    (3:ℕ) • projection t (axis k) (some i) (some l)+
      projection t (rot (axis k)) (some i) (some l)=0 := by
  have hn : (some i:Idx)≠some l := fun e=>hi (Option.some.inj e)
  have hu : ∀ i l:ZMod 7, i≠l → 5*(l-i)^5≠0 := by decide +kernel
  have hs : t^i.val≠0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have hp : Clean (axis k) := axis_corner.1
  have hx : diagonalM (t^i.val) *ᵥ axis k=t^i.val • axis k := by
    rw [diagonal_vec]
    funext a
    fin_cases a <;> simp [axis]
  have hy : diagonalM (t^i.val) *ᵥ rot (axis k)=(t^i.val)^2 • rot (axis k) := by
    rw [diagonal_vec]
    funext a
    fin_cases a <;> simp [axis,rot]
  rw [projection,projection,ite_eq_right hn,ite_eq_right hn,
    move_axis hz i l _ hp _ hs hx,move_axis hz i l _ (clean_rot hp) _ (pow_ne_zero _ hs) hy]
  exact tangent_outer hz (hu i l hi)

theorem tangent_section {j:k} {x:Vec k} (hz:IsPrimitiveRoot t 7) (hv:Above x j) :
    (3:ℕ) • projection t (axis k)+projection t (rot (axis k))=0 := by
  have ha : Clean (axis k) := axis_corner.1
  have hb := clean_rot ha
  have hn : rot (axis k)≠0 := fun h => one_ne_zero (show (1:k)=0 from congrFun h 2)
  have he (P:Vec k) (hp:Clean P) (h:P 0*P 1*P 2=0) (l:ZMod 7) :
      projection t P none (some l)=0 := by
    have hc := word_ok hz hp (List.replicate l.val .d)
    rw [projection,ite_eq_right (by simp : (none:Idx)≠some l),Family.code,value_eq hc,image_infty hc]
    rw [diag_list hz,diagonal_vec]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linear_combination (t^l.val)^7*h
  have ea := he _ ha (by simp [axis])
  have eb := he _ hb (by simp [axis,rot])
  funext i l
  change (3:ℕ) • projection t (axis k) i l+projection t (rot (axis k)) i l=0
  by_cases h:i=l
  · simp [h,projection]
  cases i with
  | none =>
    cases l with
    | none => exact (h rfl).elim
    | some l => rw [ea,eb,smul_zero,zero_add]
  | some i =>
    cases l with
    | some l => exact tangent_finite hz i l (fun e=>h (congrArg some e))
    | none =>
      rw [Family.reverse hz hv ha axis_corner.2.1 _ _ (Ne.symm h),
        Family.reverse hz hv hb hn _ _ (Ne.symm h),ea,eb,sub_zero]
      calc
        _ = (2:ℕ) • T₀ k+(2:ℕ) • T₀ k := by abel
        _ = 0 := by rw [torsion_seven,zero_add]

open KleinDiv.Fibre in
theorem canonical_period {j:k} {x P:Vec k} (hz:IsPrimitiveRoot t 7) (hv:Above x j)
    (hp:Clean P) (hn:P≠0) : effective t (-((4:ℕ) • projection t P)) := by
  let A := axis k
  let B := rot A
  have hA : Clean A ∧ A≠0 := ⟨axis_corner.1,axis_corner.2.1⟩
  have hB : Clean B ∧ B≠0 :=
    ⟨clean_rot hA.1,fun h => one_ne_zero (show (1:k)=0 from congrFun h 2)⟩
  refine ⟨[(A,true),(A,true),(A,true),(B,true),(P,false),(P,false),(P,false),(P,false)],
    ?_,by norm_num [KleinDiv.Fibre.weight],?_⟩
  · simp only [valid_cons,hA,hB,hp,hn,ne_eq,not_false_eq_true,true_and]
    simp [valid]
  have h : (3:ℕ) • projection t A+projection t B=0 := tangent_section hz hv
  funext i l
  have hh : (3:ℕ) • projection t A i l+projection t B i l=0 := congrFun (congrFun h i) l
  simp [periods,total,push,signedSum]
  calc
    _ = ((3:ℕ) • projection t A i l+projection t B i l) - (4:ℕ) • projection t P i l := by abel
    _ = _ := by rw [hh,zero_sub]


variable [IsAlgClosed k]

theorem trace_T (hz:IsPrimitiveRoot t 7) :
    character (traceHom hz [.d] (T₀ k))= -1 := by
  have ht := root_eq hz
  have hp := seed_clean ht
  have hq : Clean (axis k) := axis_corner.1
  have hn : seed t ≠ 0 := fun h => one_ne_zero (show (1:k)=0 from congrFun h 0)
  have hs : mat t [.d]=diagonalM t := by
    rw [mat,mat,mul_one,gen,show (1:ZMod 7).val=1 from rfl,pow_one]
  have hd (v:Vec k) (h:Clean v) : Clean (diagonalM t *ᵥ v) := by
    rw [←hs]
    exact word_ok hz h _
  obtain ⟨p₀,h₀⟩ := point0 ht hp
  obtain ⟨p₁,h₁⟩ := point1 ht (hd _ hp)
  obtain ⟨p₂,h₂⟩ := point2 ht (hd _ (clean_rot hp))
  obtain ⟨p₃,h₃⟩ := point3 ht (hd _ (clean_rot (clean_rot hp)))
  obtain ⟨q,hq'⟩ := sum1 ht p₁ p₂
  obtain ⟨r,hr⟩ := sum2 ht q p₃
  have ho (v:Vec k) (h:Clean v) (h0:v 0*v 1*v 2=0) : value v=0 := by
    rw [value_eq h,image_infty h h0]
  have hx := trace_diff hz [.d] hp hn hq axis_corner.2.1
  have hO := ho _ hq (by simp [axis])
  have ha := ho _ (hd _ hq) (by simp [diagonal_vec,axis])
  have hb := ho _ (hd _ (clean_rot hq)) (by simp [diagonal_vec,axis,rot])
  have hc := ho _ (hd _ (clean_rot (clean_rot hq))) (by simp [diagonal_vec,axis,rot])
  change value (seed t)=T₀ k at h₀
  rw [hs,h₀,hO,sub_zero,h₁,h₂,h₃,hq',hr,ha,hb,hc,zero_add,zero_add,sub_zero] at hx
  rw [hx,character,ite_eq_right (last_ne ht)]

end
end FctCubeSeven.Cyclic.Special

/-!
The sign description is faithful and onto the even masks.
A nonzero elliptic point in the kernel of the first character is
detected by the oriented trace. Conversely the reciprocal images
of the rational elliptic two-torsion point give all two-label
masks, using the cyclotomic change of labels.
-/
namespace FctCubeSeven.Cyclic.Special

open Octic Octic.Flex Family Matrix TripleTrace KleinDiv.Fibre
open FctCubeSeven.Cyclic.Norm
open scoped Classical
noncomputable section

variable {k:Type} [Field k] [CharZero k] {ζ j:k} {v P Q:Vec k} {X:Period k}

private theorem small_kernel (T:(E k).Point) (ht:character T=1) : T=0 ∨ T=T₀ k := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y p =>
    by_cases he:x=7
    · subst x
      have hy := (WeierstrassCurve.Affine.equation_iff _ _).mp p.1
      simp only [E] at hy
      have h0 : y=0 := sq_eq_zero_iff.mp (by linear_combination hy)
      subst y
      exact Or.inr rfl
    rw [character,ite_eq_right he] at ht
    norm_num at ht

private theorem index_full : ∀ i l : Idx, i≠l → ∃ u, l=KleinTangent.index i u := by
  decide +kernel

variable [IsAlgClosed k]

theorem effective.detect (h:effective ζ X) (ht:(2:ℕ) • X=0)
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (hc:∀ i l,character (X i l)=1) : X=0 := by
  funext i l
  by_cases hl:i=l
  · subst l;exact h.diag i
  rcases small_kernel _ (hc i l) with he|he
  · exact he
  obtain ⟨u,rfl⟩ := index_full i l hl
  have hr := h.row_sign ht hz hv i u
  rw [he,trace_T,hc,hc,hc] at hr
  norm_num at hr

private theorem trace_shift (hz:IsPrimitiveRoot ζ 7) (i:ZMod 7) (hi:i≠0) :
    character (traceHom hz (code none (some i)) (T₀ k))= -1 := by
  have hd : ∀ a:ZMod 7,a≠0 → a.val.Coprime 7 := by decide +kernel
  have hh := trace_T (hz.pow_of_coprime i.val (hd i hi))
  have he := change_mat ζ hz i hi [.d]
  simp only [changeWord,changeStep,List.append_nil] at he
  change character (traceAt ζ (List.replicate i.val .d) (T₀ k)-
    traceAt ζ (List.replicate i.val .d) 0)= -1
  unfold traceAt
  rw [he]
  exact hh

private theorem trace_empty (hz:IsPrimitiveRoot ζ 7) : traceHom hz [] (T₀ k)=T₀ k := by
  have hr {P:Vec k} (hp:Clean P) : value (rot P)=value P := by
    have h := rotate hp
    rw [cycle_vec] at h
    exact h
  obtain ⟨hp,hn,he⟩ := root_spec (T₀ k)
  obtain ⟨hq,hm,hf⟩ := root_spec (0:(E k).Point)
  have h := trace_diff hz [] hp hn hq hm
  simp only [mat,one_mulVec,hr (clean_rot hp),hr (clean_rot hq),hr hp,hr hq,
    he,hf,zero_add,sub_zero] at h
  rw [h,←two_nsmul,torsion_seven,zero_add]

omit [IsAlgClosed k] in
private theorem cloud_ok (hz:IsPrimitiveRoot ζ 7) (a:Word) (hp:Clean P) (hn:P≠0) :
    valid (cloud ζ a P) := by
  have A := word_transport (RingHom.id k) hz a
  rw [cloud,valid_cons,valid_cons,valid_cons]
  exact ⟨⟨A.target _ hp,A.target_ne hn⟩,⟨A.target _ (clean_rot hp),A.target_ne (rot_ne hn)⟩,
    ⟨A.target _ (clean_rot (clean_rot hp)),A.target_ne (rot_ne (rot_ne hn))⟩,by simp [valid]⟩

private theorem cloud_pair (hz:IsPrimitiveRoot ζ 7) (hp:Clean P) (hn:P≠0)
    (hq:Clean Q) (hm:Q≠0) (a:Word) (i l:Idx) (hi:i≠l) :
    periods ζ (minus (cloud ζ a P) (cloud ζ a Q)) i l=
      traceHom hz (code i l++a) (value P-value Q) := by
  rw [periods_minus,trace_diff hz _ hp hn hq hm,cloud_periods,cloud_periods]
  simp only [mat_append,←mulVec_mulVec,Pi.sub_apply,Pi.add_apply,projection,ite_eq_right hi]

private theorem cloud_twice (hz:IsPrimitiveRoot ζ 7) (hp:Clean P) (hn:P≠0)
    (hq:Clean Q) (hm:Q≠0) (he:value P=T₀ k) (hf:value Q=0) :
    let X := periods ζ (minus (cloud ζ [] P) (cloud ζ [] Q))
    effective ζ X ∧ (2:ℕ) • X=0 ∧ character (X none (some 0))=1 ∧
      ∀ i:ZMod 7,i≠0→character (X none (some i))= -1 := by
  refine ⟨⟨_,all_minus (F:=fun p:Vec k => Clean p ∧ p≠0)
    (cloud_ok hz [] hp hn) (cloud_ok hz [] hq hm),
    by rw [weight_minus,cloud_weight,cloud_weight,sub_self],rfl⟩,?_,?_,?_⟩
  · funext i l
    rw [Pi.smul_apply,Pi.smul_apply]
    by_cases hi:i=l
    · subst l;rw [periods_diag,smul_zero];rfl
    rw [cloud_pair hz hp hn hq hm _ i l hi,he,hf,sub_zero,←map_nsmul,torsion_seven,map_zero]
    rfl
  · rw [cloud_pair hz hp hn hq hm _ _ _ (by decide),he,hf,sub_zero,List.append_nil,
      show code none (some 0)=[] from rfl,trace_empty hz,T₀,character,ite_eq_left rfl]
  intro i hi
  rw [cloud_pair hz hp hn hq hm _ _ _ (by simp),he,hf,sub_zero,List.append_nil]
  exact trace_shift hz i hi

omit [IsAlgClosed k] in
private theorem cloud_move (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) (hp:Clean P)
    (a:Word) (i l:Idx) :
    periods ζ (cloud ζ a P) i l=periods ζ (cloud ζ [] P) (act a i) (act a l) := by
  by_cases hi:i=l
  · subst l;rw [periods_diag,periods_diag]
  have he (R:Vec k) (hr:Clean R) :
      projection ζ (mat ζ a *ᵥ R) i l=projection ζ R (act a i) (act a l) := by
    have H := recorded hz hv hr (code i l++a)
    rw [cat,cat,(Family.index i l hi).1,(Family.index i l hi).2,mat_append,←mulVec_mulVec] at H
    rw [H,projection,ite_eq_right hi]
  rw [cloud_periods,cloud_periods]
  simp only [Pi.add_apply,show mat ζ []=1 by rfl,one_mulVec,he P hp,he _ (clean_rot hp),
    he _ (clean_rot (clean_rot hp))]

private def pairSign (i l r:Idx) : k := if r=i ∨ r=l then -1 else 1

private theorem pair_mask (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) (i l:Idx) (hi:i≠l) :
    ∃ X:Period k,effective ζ X ∧ (2:ℕ) • X=0 ∧
      ∀ p q,character (X p q)=pairSign i l p*pairSign i l q := by
  obtain ⟨hp,hn,he⟩ := root_spec (T₀ k)
  obtain ⟨hq,hm,hf⟩ := root_spec (0:(E k).Point)
  let P := rootOf (T₀ k)
  let Q := rootOf (0:(E k).Point)
  let Y := periods ζ (minus (cloud ζ [] P) (cloud ζ [] Q))
  obtain ⟨hy,ht,h0,h1⟩ := cloud_twice hz hp hn hq hm he hf
  change effective ζ Y at hy
  change (2:ℕ) • Y=0 at ht
  change character (Y none (some 0))=1 at h0
  change ∀ i:ZMod 7,i≠0→character (Y none (some i))= -1 at h1
  have mask (r:Idx) : character (Y none r)= -pairSign none (some 0) r := by
    cases r with
    | none => rw [hy.diag,char_zero,pairSign,ite_eq_left (.inl rfl),neg_neg]
    | some r =>
      by_cases hr:r=0
      · subst r;rw [h0,pairSign,ite_eq_left (.inr rfl),neg_neg]
      rw [h1 r hr]
      simp [pairSign,hr]
  let a := undo (code i l)
  have match_sign (r:Idx) : (pairSign none (some 0) (act a r):k)=pairSign i l r := by
    have h₀ : act a i=none := ((congrArg (act a) (Family.index i l hi).1).symm).trans
      (undo_left _ _)
    have h₁ : act a l=some 0 := ((congrArg (act a) (Family.index i l hi).2).symm).trans
      (undo_left _ _)
    unfold pairSign
    rw [←h₀,←h₁]
    simp only [(act_injective a).eq_iff]
  let X := periods ζ (minus (cloud ζ a P) (cloud ζ a Q))
  have hx (p q:Idx) : X p q=Y (act a p) (act a q) := by
    dsimp only [X,Y]
    rw [periods_minus,periods_minus,Pi.sub_apply,Pi.sub_apply,cloud_move hz hv hp,cloud_move hz hv hq]
    rfl
  refine ⟨X,⟨_,all_minus (F:=fun p:Vec k => Clean p ∧ p≠0)
    (cloud_ok hz a hp hn) (cloud_ok hz a hq hm),
    by rw [weight_minus,cloud_weight,cloud_weight,sub_self],rfl⟩,?_,?_⟩
  · funext p q
    rw [Pi.smul_apply,Pi.smul_apply,hx,point_two ht]
    rfl
  intro p q
  rw [hx,←hy.character_triangle ht hz hv _ none _,hy.symmetric ht hz hv _ none,
    mask,mask,match_sign,match_sign,neg_mul_neg]

private def toggle (m:Idx→k) (i p:Idx) :=
  (if p=i then m i else 1)*(if p=none then m i else 1)

private theorem toggle_one (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (m:Idx→k) (hs:∀ i,m i^2=1) (i:Idx) :
    ∃ X:Period k,effective ζ X ∧ (2:ℕ) • X=0 ∧
      ∀ p q,character (X p q)=toggle m i p*toggle m i q := by
  by_cases hi:i=none
  · subst i
    have he (p:Idx) : toggle m none p=1 := by
      by_cases hp:p=none
      · subst p;rw [toggle,ite_eq_left rfl,←sq,hs]
      simp [toggle,hp]
    exact ⟨0,effective.zero _,smul_zero _,fun p q => by rw [he,he,one_mul];exact char_zero⟩
  rcases sq_eq_one_iff.mp (hs i) with hm|hm
  · refine ⟨0,effective.zero _,smul_zero _,?_⟩
    intro p q
    simp only [Pi.zero_apply,char_zero,toggle,hm,ite_self,mul_one]
  have ht (p:Idx) : toggle m i p=pairSign i none p := by
    by_cases hp:p=i
    · subst p; simp [toggle,hm,hi,pairSign]
    simp [toggle,hp,hm,pairSign]
  obtain ⟨X,hX,hd,he⟩ := pair_mask hz hv i none hi
  exact ⟨X,hX,hd,fun p q => by rw [he,ht,ht]⟩

private theorem toggle_set (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (m:Idx→k) (hs:∀ i,m i^2=1) (s:Finset Idx) :
    ∃ X:Period k,effective ζ X ∧ (2:ℕ) • X=0 ∧ ∀ p q,
      character (X p q)=(∏ i∈s,toggle m i p)*(∏ i∈s,toggle m i q) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,effective.zero _,smul_zero _,fun p q => by
      rw [Finset.prod_empty,Finset.prod_empty,one_mul];exact char_zero⟩
  | @insert i s hi ih =>
    obtain ⟨X,hX,ht,hx⟩ := ih
    obtain ⟨Y,hY,hr,hy⟩ := toggle_one hz hv m hs i
    refine ⟨Y+X,hY.add hX,by rw [smul_add,hr,ht,zero_add],?_⟩
    intro p q
    rw [Pi.add_apply,Pi.add_apply,character_add _ _ (point_two hr p q) (point_two ht p q),
      hy,hx,Finset.prod_insert hi,Finset.prod_insert hi,mul_mul_mul_comm]

theorem realize_signs (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (m:Idx→k) (hs:∀ i,m i^2=1) (hm:(∏ i,m i)=1) :
    ∃ X:Period k,effective ζ X ∧ (2:ℕ) • X=0 ∧
      ∀ i l,character (X i l)=m i*m l := by
  have h (p:Idx) : (∏ i,toggle m i p)=m p := by
    unfold toggle
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq p m]
    by_cases hp:p=none
    · simp only [ite_eq_left hp,hm,mul_one]
    simp [hp]
  obtain ⟨X,hX,ht,hc⟩ := toggle_set hz hv m hs Finset.univ
  exact ⟨X,hX,ht,fun i l => by rw [hc,h,h]⟩

end
end FctCubeSeven.Cyclic.Special

/-!
Products of the eight-label Kummer classes. An invariant half of
the sum corrects a product of three radical systems by the actual
two-torsion character. The triangle identity makes the correction
consistent across all ordered pairs.
-/
namespace FctCubeSeven.Cyclic.Special
open Octic Octic.Flex KleinDiv.Fibre Seven
open FctCubeSeven.Cyclic.Norm (Vec)
open scoped Classical
noncomputable section

variable {k Γ:Type} [Field k] [CharZero k] {ζ j:k} {v:Vec k}
  {X Y W T R:Period k} {ρ:Γ → k ≃ₐ[ℚ] k} {o:Γ → Idx → Idx}
  {d e:Idx → Idx → k}

def Preserved (ρ:Γ → k ≃ₐ[ℚ] k) (o:Γ → Idx → Idx) (X:Period k) : Prop :=
  ∀ g i l,action (ρ g) (X i l)=X (o g i) (o g l)

def Roots (ρ:Γ → k ≃ₐ[ℚ] k) (o:Γ → Idx → Idx) (d:Idx → Idx → k) : Prop :=
  ∃ u:Idx → Idx → k, (∀ i,u i i=1) ∧ (∀ i l r,u i l*u l r=u i r) ∧
    (∀ i l,i≠l → u i l^2=d i l) ∧ (∀ g i l,ρ g (u i l)=u (o g i) (o g l))

theorem Preserved.add (hx:Preserved ρ o X) (hy:Preserved ρ o Y) :
    Preserved ρ o (X+Y) := by
  intro g i l
  simp only [Pi.add_apply,map_add,hx g i l,hy g i l]

theorem Preserved.location {E:Γ → Vec k → Vec k} (s:∀g,Motion ζ (ρ g) (E g))
    (hz:IsPrimitiveRoot ζ 7) (hv:Above v j) {D:Divisor k} (hd:valid D)
    (he:∀g,push (E g) D=D) :
    Preserved ρ (fun g => (s g).label) (periods ζ D) := by
  intro g i l
  rw [(s g).period hz hv hd,he]

theorem Preserved.delta (hx:Preserved ρ o X) (h:(2:ℕ) • W=X)
    (g:Γ) (i l:Idx) : (2:ℕ) • (action (ρ g) (W i l)-W (o g i) (o g l))=0 := by
  have he (a b:Idx) : (2:ℕ) • W a b=X a b := congrFun (congrFun h a) b
  rw [smul_sub,←map_nsmul,he,he,hx g,sub_self]

theorem SquareLift.bit (hw:SquareLift ρ o X W d) (b:Bool) :
    SquareLift ρ o (if b then X else 0) (if b then W else 0)
      (fun i l => if b then d i l else 1) := by
  cases b
  · refine ⟨smul_zero _,fun _ _ => 1,fun _ => rfl,fun _ _ _ => one_mul _,fun _ _ _ => one_pow _,?_⟩
    intro g i l
    simp only [Bool.false_eq_true,ite_false,Pi.zero_apply,map_zero,sub_self,char_zero,map_one,mul_one]
  exact hw

theorem Preserved.bit (hx:Preserved ρ o X) (b:Bool) : Preserved ρ o (if b then X else 0) := by
  cases b
  · intro g i l
    exact map_zero _
  exact hx

theorem effective.bit (hx:effective ζ X) (b:Bool) : effective ζ (if b then X else 0) := by
  cases b
  · exact effective.zero _
  exact hx

variable [IsAlgClosed k]

theorem SquareLift.add (hw:SquareLift ρ o X W d) (ht:SquareLift ρ o Y T e)
    (hx:Preserved ρ o X) (hy:Preserved ρ o Y) :
    SquareLift ρ o (X+Y) (W+T) (fun i l => d i l*e i l) := by
  obtain ⟨aw,u,bu,cu,du,eu⟩ := hw
  obtain ⟨at',v,bv,cv,dv,ev⟩ := ht
  refine ⟨by rw [smul_add,aw,at'],fun i l => u i l*v i l,?_,?_,?_,?_⟩
  · intro i;dsimp only;rw [bu,bv,one_mul]
  · intro i l r;rw [mul_mul_mul_comm,cu,cv]
  · intro i l hi;rw [mul_pow,du _ _ hi,dv _ _ hi]
  intro g i l
  simp only [Pi.add_apply,map_add,map_mul,eu,ev]
  rw [add_sub_add_comm,character_add _ _ (hx.delta aw g i l) (hy.delta at' g i l),
    mul_mul_mul_comm]

theorem SquareLift.fixed (hw:SquareLift ρ o X W d) (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (hW:effective ζ W) (hR:effective ζ R) (h:(2:ℕ) • R=X) (hr:Preserved ρ o R) :
    Roots ρ o d := by
  obtain ⟨aw,u,bu,cu,du,eu⟩ := hw
  have hT := hW.sub hR
  have ht : (2:ℕ) • (W-R)=0 := by rw [smul_sub,aw,h,sub_self]
  have hx : Preserved ρ o X := by
    intro g i l
    rw [←h,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply, map_nsmul,hr g]
  refine ⟨fun i l => character ((W-R) i l)*u i l,?_,?_,?_,?_⟩
  · intro i;dsimp only;rw [hT.diag,char_zero,bu,one_mul]
  · intro i l r
    rw [mul_mul_mul_comm,hT.character_triangle ht hz hv,cu]
  · intro i l hi
    rw [mul_pow,char_square,du _ _ hi,one_mul]
  intro g i l
  have hΔ := hx.delta aw g i l
  have he : action (ρ g) ((W-R) i l)=
      (action (ρ g) (W i l)-W (o g i) (o g l))+(W-R) (o g i) (o g l) := by
    simp only [Pi.sub_apply,map_sub,hr g i l]
    abel
  rw [map_mul,eu,←on_character,he,character_add _ _ hΔ (point_two ht _ _)]
  rw [mul_mul_mul_comm,←sq,char_square,one_mul]

end
end FctCubeSeven.Cyclic.Special

/-!
The kernel of the descent map. An ambiguous square radical gives
a mask with no a priori parity. A transitive completion detects
its parity, since any preserved mask there is either constant or
partitions the eight roots into two sets of four. Only after this
test do we adjust the global half by an actual torsion tuple.
-/

namespace FctCubeSeven.Cyclic.Special
open Octic Octic.Flex KleinDiv.Fibre Seven
open FctCubeSeven.Cyclic.Norm (Vec)
open scoped Classical
noncomputable section

variable {k Γ:Type} [Field k] [CharZero k] {ζ j:k} {v:Vec k}
  {X W R:Period k} {ρ:Γ→Gal(k/ℚ)} {o:Γ→Idx→Idx} {e:Γ→Vec k→Vec k}

theorem fixed_parity (o:Γ→Idx→Idx) (ho:∀g,Function.Bijective (o g))
    (htr:∀i l,∃g,o g i=l) (m:Idx→k) (hm:∀i,m i^2=1)
    (hinv:∀g i l,m i*m l=m (o g i)*m (o g l)) : (∏ i,m i)=1 := by
  have n : (Finset.univ : Finset Idx).card=8 := by decide
  by_cases hc:∀i,m i=m none
  · rw [Finset.prod_congr rfl (fun i _ => hc i),Finset.prod_const,n]
    exact (show m none^8=(m none^2)^4 by ring).trans (by rw [hm,one_pow])
  obtain ⟨i,hi⟩ := not_forall.mp hc
  obtain ⟨g,hg⟩ := htr none i
  have he : m i= -m none := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((hm i).trans (hm none).symm)).resolve_left hi
  have hn : m none≠0 := by
    intro h
    have h1 := hm none
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at h1
    exact zero_ne_one h1
  have hf (p:Idx) : m (o g p)= -m p := by
    have H := hinv g none p
    rw [hg,he] at H
    apply mul_left_cancel₀ hn
    linear_combination H
  let A := Finset.univ.filter (fun i => m i= -1)
  let B := Finset.univ.filter (fun i => ¬m i= -1)
  have hh : A.image (o g)=B := by
    ext p
    obtain ⟨r,rfl⟩ := (ho g).2 p
    have he : (o g r)∈A.image (o g) ↔ r∈A :=
      ⟨fun h => by
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
        exact ((ho g).1 he) ▸ ha, Finset.mem_image_of_mem _⟩
    rw [he]
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,hf]
    rcases sq_eq_one_iff.mp (hm r) with h|h <;> norm_num [h]
  have ha : A.card+B.card=8 := (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i=>m i= -1)).trans n
  have hb : A.card=B.card := (Finset.card_image_of_injective A (ho g).1).symm.trans
    (congrArg Finset.card hh)
  have h4 : A.card=4 := by omega
  have hm' (i:Idx) (_hi:i∈(Finset.univ:Finset Idx)) :
      m i=(if m i= -1 then -1 else 1) := by
    split
    · assumption
    exact (sq_eq_one_iff.mp (hm i)).resolve_right (by assumption)
  rw [Finset.prod_congr rfl hm',←Finset.prod_filter,Finset.prod_const,h4]
  norm_num

private theorem fixed_sign (g:Gal(k/ℚ)) {a:k} (h:a^2=1) : g a=a := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact map_one _
  rw [map_neg,map_one]

private theorem on_signs (g:Gal(k/ℚ)) (P:(E k).Point) :
    character (action g P)=character P :=
  (on_character g P).trans (fixed_sign g (char_square _))

def Coboundary (ρ:Γ→Gal(k/ℚ)) (o:Γ→Idx→Idx) (W:Period k) (m:Idx→k) : Prop :=
  ∀g i l, character (action (ρ g) (W i l)-W (o g i) (o g l))=
    m i*m l*(m (o g i)*m (o g l))

private theorem lift_mask {u:Idx→Idx→k} (hu:∀i,u i i=1)
    (hs:∀i l r,u i l*u l r=u i r) (hx:∀i l,i≠l→u i l^2=1)
    (hσ:∀g i l,ρ g (u i l)=
      character (action (ρ g) (W i l)-W (o g i) (o g l))*u (o g i) (o g l)) :
    ∃ m:Idx→k,(∀i,m i^2=1) ∧ Coboundary ρ o W m := by
  have hm (i l:Idx) : u i l^2=1 := by
    by_cases hi:i=l
    · subst l;rw [hu,one_pow]
    exact hx _ _ hi
  have he (i l:Idx) : u i l=u none i*u none l := by
    rw [←hs none i l,←mul_assoc,←sq,hm,one_mul]
  refine ⟨fun i => u none i,hm none,?_⟩
  intro g i l
  dsimp only
  rw [←he,←he,←fixed_sign (ρ g) (hm i l),hσ,mul_assoc,←sq,hm,mul_one]

theorem SquareLift.mask {r:Idx→k} {d:Idx→Idx→k} (h:SquareLift ρ o X W d)
    (hr:∀i,r i≠0) (he:∀g i,ρ g (r i)=r (o g i))
    (hd:∀i l,d i l=(r l/r i)^2) :
    ∃ m:Idx→k,(∀i,m i^2=1) ∧ Coboundary ρ o W m := by
  obtain ⟨_,u,hu,hc,hp,ha⟩ := h
  apply lift_mask (u:=fun i l => u i l*(r i/r l))
  · intro i;rw [hu,div_self (hr i),mul_one]
  · intro i l a;rw [mul_mul_mul_comm,hc,div_mul_div_cancel₀ (hr l)]
  · intro i l hi
    rw [mul_pow,hp _ _ hi,hd,←mul_pow,div_mul_div_cancel₀ (hr i),div_self (hr l),one_pow]
  intro g i l
  rw [map_mul,map_div₀,ha,he,he,mul_assoc]

private theorem moving_valid {g:Gal(k/ℚ)} {f:Vec k→Vec k}
    (s:Motion ζ g f) (hz:IsPrimitiveRoot ζ 7) {D:Divisor k} (hd:valid D) :
    valid (push f D) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  refine ⟨s.clean hz (hd q hq).1,?_⟩
  intro h
  change f q.1=0 at h
  obtain ⟨_,_,he⟩ := s.coeff q.1
  rw [h,Matrix.mulVec_zero,smul_zero] at he
  apply (hd q hq).2
  exact funext fun i => g.injective ((congrFun he i).trans (map_zero g).symm)

variable [IsAlgClosed k]

private theorem preserved_of_character (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (s:∀g,Motion ζ (ρ g) (e g)) (hW:effective ζ W)
    (hx:Preserved ρ (fun g => (s g).label) ((2:ℕ) • W))
    (hc:∀ g i l,character (action (ρ g) (W i l)-W ((s g).label i) ((s g).label l))=1) :
    Preserved ρ (fun g => (s g).label) W := by
  obtain ⟨D,hd,hw,rfl⟩ := hW
  intro g i l
  have ht := (effective.periods (moving_valid (s g) hz hd)
    ((weight_push _ _).trans hw) ζ).sub (effective.periods hd hw ζ)
  have h2 : (2:ℕ) • (periods ζ (push (e g) D)-periods ζ D)=0 := by
    funext a b
    obtain ⟨a,rfl⟩ := (s g).label_surj a
    obtain ⟨b,rfl⟩ := (s g).label_surj b
    rw [Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,←(s g).period hz hv hd]
    exact hx.delta rfl g a b
  have hh := ht.detect h2 hz hv (by
    intro a b
    obtain ⟨a,rfl⟩ := (s g).label_surj a
    obtain ⟨b,rfl⟩ := (s g).label_surj b
    rw [Pi.sub_apply,Pi.sub_apply,←(s g).period hz hv hd]
    exact hc g a b)
  rw [(s g).period hz hv hd,sub_eq_zero.mp hh]

theorem Coboundary.adjust (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (s:∀g,Motion ζ (ρ g) (e g)) (hW:effective ζ W)
    (hx:Preserved ρ (fun g => (s g).label) X) (hw:(2:ℕ) • W=X)
    {m:Idx→k} (hc:Coboundary ρ (fun g => (s g).label) W m)
    (hs:∀i,m i^2=1) (hm:(∏ i,m i)=1) :
    ∃ R,effective ζ R ∧ (2:ℕ) • R=X ∧ Preserved ρ (fun g => (s g).label) R := by
  obtain ⟨T,hT,ht,he⟩ := realize_signs hz hv m hs hm
  have hR : (2:ℕ) • (W+T)=X := by rw [smul_add,hw,ht,add_zero]
  refine ⟨_,hW.add hT,hR,preserved_of_character hz hv s (hW.add hT) (by rw [hR];exact hx) ?_⟩
  intro g i l
  have ht' : (2:ℕ) • action (ρ g) (T i l)=0 := by
    rw [←map_nsmul,point_two ht,map_zero]
  have hn : T ((s g).label i) ((s g).label l)= -T ((s g).label i) ((s g).label l) := by
    rw [←add_eq_zero_iff_eq_neg,←two_nsmul,point_two ht]
  simp only [Pi.add_apply,map_add]
  rw [add_sub_add_comm,sub_eq_add_neg (action (ρ g) (T i l)),←hn,
    character_add _ _ (hx.delta hw g i l)
      (by rw [smul_add,ht',point_two ht,zero_add]),character_add _ _ ht' (point_two ht _ _),
    on_signs,he,he,hc g i l,←sq,mul_pow,mul_pow,mul_pow,hs,hs,hs,hs]
  simp

theorem Coboundary.local_even (hz:IsPrimitiveRoot ζ 7) (hv:Above v j)
    (ho:∀g,Function.Bijective (o g)) (htr:∀i l,∃g,o g i=l)
    (hW:effective ζ W) (hR:effective ζ R) (hr:Preserved ρ o R)
    (he:(2:ℕ) • W=(2:ℕ) • R) {m:Idx→k} (hc:Coboundary ρ o W m)
    (hs:∀i,m i^2=1) : (∏ i,m i)=1 := by
  have ht : (2:ℕ) • (W-R)=0 := by rw [smul_sub,he,sub_self]
  obtain ⟨n,ns,nh,na⟩ := (hW.sub hR).signs ht hz hv
  have hh : (∏ i,m i*n i)=1 := by
    apply fixed_parity o ho htr _ (fun i => by rw [mul_pow,hs,ns,one_mul])
    intro g i l
    have hT : (2:ℕ) • action (ρ g) ((W-R) i l)=0 := by
      rw [←map_nsmul,point_two ht,map_zero]
    have hn : (W-R) (o g i) (o g l)= -(W-R) (o g i) (o g l) := by
      rw [←add_eq_zero_iff_eq_neg,←two_nsmul,point_two ht]
    have heq : action (ρ g) (W i l)-W (o g i) (o g l)=
        action (ρ g) ((W-R) i l)+(W-R) (o g i) (o g l) := by
      conv_rhs => rw [hn]
      simp only [Pi.sub_apply,map_sub,hr g i l]
      abel
    have H := hc g i l
    rw [heq,character_add _ _ hT (point_two ht _ _),on_signs,na,na] at H
    have H1 : (m i*m l)^2=1 := by rw [mul_pow,hs,hs,one_mul]
    have H2 : (n (o g i)*n (o g l))^2=1 := by rw [mul_pow,ns,ns,one_mul]
    linear_combination m i*m l*(n (o g i)*n (o g l))*H +
      (m (o g i)*m (o g l)*(n (o g i)*n (o g l)))*H1 -
      (m i*m l*(n i*n l))*H2
  rwa [Finset.prod_mul_distrib,nh,mul_one] at hh

end
end FctCubeSeven.Cyclic.Special

/-!
Scalar extension for the elliptic quotients and their signed periods.
The additive map is the base extension of the rational Weierstrass
model. The Galois automorphisms act compatibly on its coordinates.
-/

namespace FctCubeSeven.Cyclic.Special
open Octic Octic.Flex Family Matrix TripleTrace KleinDiv.Fibre Seven
open FctCubeSeven.Cyclic.Norm (Vec clean_map mapped_word)
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {k L:Type} [Field k] [Field L] [CharZero k] [CharZero L]
  (φ:k →ₐ[ℚ] L) {ζ:k} {v:Vec k} {D:Divisor k} {X:Period k}

private theorem extension :
    ∃ f : (E k).Point →+ (E L).Point, Function.Injective f ∧
      ∀ x y : k, ∀ p : (E k).Nonsingular x y,
        ∃ q : (E L).Nonsingular (φ x) (φ y), f (.some _ _ p)=.some _ _ q := by
  have hf (F:Type) [Field F] [CharZero F] : (E ℚ).baseChange F=E F := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      E,map_zero,map_neg,map_ofNat]
  rw [←hf k,←hf L]
  exact ⟨Point.map (W':=E ℚ) φ,Point.map_injective _,fun _ _ p => ⟨_,Point.map_some _ p⟩⟩

def pointMap : (E k).Point →+ (E L).Point := (extension φ).choose

theorem pointMap_injective : Function.Injective (pointMap φ) := (extension φ).choose_spec.1

theorem pointMap_some {x y:k} (p : (E k).Nonsingular x y) :
    ∃ q : (E L).Nonsingular (φ x) (φ y), pointMap φ (.some _ _ p)=.some _ _ q :=
  (extension φ).choose_spec.2 _ _ p

theorem pointMap_action (g:Gal(k/ℚ)) (h:Gal(L/ℚ)) (he:∀a,h (φ a)=φ (g a)) (P:(E k).Point) :
    action h (pointMap φ P)=pointMap φ (action g P) := by
  cases P with
  | zero => rw [←Point.zero_def,map_zero,map_zero,map_zero,map_zero]
  | some x y p =>
    obtain ⟨q,hq⟩ := pointMap_some φ p
    obtain ⟨r,hr⟩ := on_some g p
    obtain ⟨_,ht⟩ := on_some h q
    obtain ⟨_,hu⟩ := pointMap_some φ r
    rw [hq,ht,hr,hu,Point.some.injEq]
    exact ⟨he x,he y⟩

theorem pointMap_character (P:(E k).Point) : character (pointMap φ P)=φ (character P) := by
  cases P with
  | zero => rw [←Point.zero_def,map_zero,Point.zero_def];exact (map_one _).symm
  | some x y p =>
    obtain ⟨_,h⟩ := pointMap_some φ p
    have he : φ x=7 ↔ x=7 := by
      calc
        φ x=7 ↔ φ x=φ 7 := by rw [map_ofNat]
        _ ↔ x=7 := φ.injective.eq_iff
    simp only [h,character,he,apply_ite φ,map_one,map_neg]

theorem pointMap_value (hv:Clean v) : pointMap φ (value v)=value (φ ∘ v) := by
  have hq : Clean (φ ∘ v) := clean_map φ.toRingHom hv
  rw [value_eq hv,value_eq hq]
  by_cases hn : v 0*v 1*v 2=0
  · have he : (φ ∘ v) 0*(φ ∘ v) 1*(φ ∘ v) 2=0 := by
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,←map_mul,←map_mul,hn,map_zero]
    rw [image_infty hv hn,image_infty hq he,map_zero]
  have he : (φ ∘ v) 0*(φ ∘ v) 1*(φ ∘ v) 2≠0 := by
    simpa only [Function.comp_apply,map_mul] using (map_ne_zero φ).mpr hn
  obtain ⟨_,hh⟩ := pointMap_some φ (finite_lift hv hn)
  rw [image_finite hv hn,image_finite hq he,hh,Point.some.injEq]
  simp only [Cyclic.X,Y,W,U,V,Function.comp_apply,map_mul,map_add,map_neg,map_sub,map_ofNat,
    map_pow,map_div₀,and_self]

theorem pointMap_projection (hz:IsPrimitiveRoot ζ 7) (hv:Clean v) (i l:Idx) :
    pointMap φ (projection ζ v i l)=projection (φ ζ) (φ ∘ v) i l := by
  by_cases hi:i=l
  · subst l;simp [projection]
  have he (a:Word) : φ ∘ (mat ζ a *ᵥ v)=mat (φ ζ) a *ᵥ (φ ∘ v) := by
    have eq : (mat ζ a).map φ.toRingHom=mat (φ ζ) a := mapped_word φ.toRingHom ζ a
    rw [←eq]
    exact funext fun r => φ.toRingHom.map_mulVec _ _ r
  rw [projection,projection,ite_eq_right hi,ite_eq_right hi,
    pointMap_value φ (word_ok hz hv _),he]

def embedPeriod : Period k →+ Period L where
  toFun Y i l := pointMap φ (Y i l)
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _

theorem embedPeriod_apply (Y:Period k) (i l:Idx) : embedPeriod φ Y i l=pointMap φ (Y i l) := rfl

theorem embedPeriod_injective : Function.Injective (embedPeriod φ) :=
  fun _ _ h => funext fun i => funext fun l => pointMap_injective φ (congrFun (congrFun h i) l)

theorem embedPeriod_signed (hz:IsPrimitiveRoot ζ 7) (hd:valid D) :
    embedPeriod φ (periods ζ D)=periods (φ ζ) (push (fun P:Vec k => φ ∘ P) D) := by
  funext i l
  rw [embedPeriod_apply,periods,periods,total_map,total_push]
  exact total_eq _ _ _ fun p hp => pointMap_projection φ hz (hd _ hp).1 i l

theorem effective.extend (hx:effective ζ X) (hz:IsPrimitiveRoot ζ 7) :
    effective (φ ζ) (embedPeriod φ X) := by
  obtain ⟨D,hd,hw,rfl⟩ := hx
  rw [embedPeriod_signed φ hz hd]
  refine ⟨_,?_,(weight_push _ _).trans hw,rfl⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  refine ⟨clean_map φ.toRingHom (hd _ ha).1,?_⟩
  intro h
  apply (hd _ ha).2
  exact funext fun i => φ.injective ((congrFun h i).trans (map_zero φ).symm)

end
end FctCubeSeven.Cyclic.Special

/-!
Compatibility of the label action with any characteristic zero
extension. This includes the passage from the algebraic closure
of the rationals to the algebraic closure of the dyadic field.
-/

namespace FctCubeSeven.Cyclic.Special
open Matrix Octic Octic.Flex
open scoped Classical
noncomputable section

variable {k L Γ : Type} [Field k] [Field L] [CharZero k] [CharZero L]
    {N : Pull.M k} {ζ j : k}

theorem extension_label (φ : k →ₐ[ℚ] L) (N : Pull.M k) (p : Pull.V ℚ) (i : Idx) :
    φ (atLabel ζ (N *ᵥ Pull.incl p) i)=
      atLabel (φ ζ) (N.map φ *ᵥ Pull.incl p) i := by
  have h : φ ∘ (N *ᵥ Pull.incl p)=N.map φ *ᵥ Pull.incl p := by
    have he : φ.toRingHom ∘ (Pull.incl p : Pull.V k)=Pull.incl p :=
      funext (fun a => map_ratCast φ (p a))
    exact (funext (φ.toRingHom.map_mulVec N (Pull.incl p))).trans (congrArg (N.map φ *ᵥ ·) he)
  rw [←h]
  cases i <;> simp only [atLabel,triangleValue,companionValue,Flex.label,cubic,phi6,
    Function.comp_apply,map_div₀,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]

theorem restrict_motion [IsAlgClosure ℚ k]
    (hz : IsPrimitiveRoot ζ 7) (hN : N.det≠0) (p : Pull.V ℚ)
    (hv : Above (N *ᵥ Pull.incl p) j) (φ : k →ₐ[ℚ] L)
    (ρ : Γ → Gal(L/ℚ)) (s : ∀ σ, Motion ζ σ (Passport.move N σ))
    (t : ∀ g, Motion (φ ζ) (ρ g) (Passport.move (N.map φ) (ρ g))) :
    ∃ r : Γ → Gal(k/ℚ), (∀ g a, ρ g (φ a)=φ (r g a)) ∧
      ∀ g i, (s (r g)).label i=(t g).label i := by
  let : Algebra k L := φ.toAlgebra
  let : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let r := fun g => (ρ g).restrictNormal k
  have hr (g a) : ρ g (φ a)=φ (r g a) := ((ρ g).restrictNormal_commutes k a).symm
  have hd : (N.map φ).det≠0 := by
    have e : φ N.det=(N.map φ).det := φ.map_det N
    rw [←e]
    exact (map_ne_zero φ).mpr hN
  refine ⟨r,hr,?_⟩
  intro g i
  have hs := (s (r g)).labels hz (N *ᵥ Pull.incl p) i
  have ht := (t g).labels (hz.map_of_injective φ.injective) (N.map φ *ᵥ Pull.incl p) i
  rw [Passport.move_anchor _ hN] at hs
  rw [Passport.move_anchor _ hd] at ht
  apply hv.label_inj hz
  refine (show Function.Injective (φ : k → L) from φ.injective) ?_
  rw [←hs,←hr,extension_label,ht,extension_label]

end
end FctCubeSeven.Cyclic.Special

/-!
Descent of parity from pairwise differences of labels, as in the
unramified part of Poonen, Schaefer and Stoll, section eleven.
Outside the discriminant the inertia group fixes every conjugate
field pointwise. Thus no even ramification index is being cancelled.
-/
namespace FctCubeSeven.C5.Octic
open NumberField IsDedekindDomain WithZero

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem unramified (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (42:𝓞 K)∉v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ=1 := by
  let p := (v.asIdeal.under ℤ).absNorm
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp (Nat.absNorm_under_prime _)
  have hh : ¬(p:ℤ)∣42 := by
    intro h
    apply hv
    simpa using (Int.cast_mem_ideal_iff (I:=v.asIdeal) (d:=42)).mpr h
  have hx : ¬(p:ℤ)∣NumberField.discr K := by
    obtain ⟨n,hn⟩ := hd
    exact fun h => hh (hp.dvd_of_dvd_pow (h.trans hn))
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem K (𝓞 K) hp).mp hx v.asIdeal inferInstance
      (by simpa using Int.absNorm_under_mem v.asIdeal)
  exact Ideal.ramificationIdx_eq_one _ _

omit [NumberField L] in
private theorem same_index [Algebra K L]
    (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (hw : (42:𝓞 L)∉w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ=w.asIdeal.ramificationIdx (𝓞 K) := by
  have hh : (42:𝓞 K)∉v.asIdeal := by
    intro h
    exact hw (by simpa only [map_ofNat] using (Ideal.mem_of_liesOver w.asIdeal v.asIdeal 42).mp h)
  rw [Ideal.ramificationIdx_tower (R:=ℤ) v.asIdeal w.asIdeal,unramified hd v hh,one_mul]

private theorem over_rat [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx ℤ = Nat.card (w.asIdeal.inertia Gal(L/ℚ)) := by
  let p := w.under ℤ
  have : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hf := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn p.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(L/ℚ)]

set_option maxHeartbeats 1800000 in
private theorem fixes [IsGalois ℚ L]
    (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (w : HeightOneSpectrum (𝓞 L)) (hw : (42:𝓞 L)∉w.asIdeal)
    (s : K →ₐ[ℚ] L) (σ : w.asIdeal.inertia Gal(L/ℚ)) (x : K) :
    σ.val (s x)=s x := by
  let : Algebra K L := s.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => (s.commutes q).symm
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let v := w.under (𝓞 K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hf := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hcard : Nat.card (w.asIdeal.inertia Gal(L/K)) =
      Nat.card (w.asIdeal.inertia Gal(L/ℚ)) := by
    rw [← over_rat w,same_index hd v w hw,
      Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/K)]
  let f : w.asIdeal.inertia Gal(L/K) → w.asIdeal.inertia Gal(L/ℚ) :=
    fun τ => ⟨τ.val.restrictScalars ℚ,fun a => τ.property a⟩
  have hi : Function.Injective f := by
    intro τ υ he
    apply Subtype.ext
    apply AlgEquiv.ext
    intro z
    exact congrArg (fun σ : w.asIdeal.inertia Gal(L/ℚ) => σ.val z) he
  obtain ⟨τ,rfl⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩).2 σ
  exact τ.val.commutes x

set_option maxHeartbeats 1500000 in
private theorem over_closure [IsNormalClosure ℚ K L] [IsGalois ℚ L]
    (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (w : HeightOneSpectrum (𝓞 L)) (hw : (42:𝓞 L)∉w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ=1 := by
  let I := w.asIdeal.inertia Gal(L/ℚ)
  let M : IntermediateField ℚ L := FixedPoints.intermediateField I
  have hM : ⊤≤M := by
    rw [← (Algebra.IsAlgebraic.isNormalClosure_iff.mp (inferInstance : IsNormalClosure ℚ K L)).2,
      normalClosure_le_iff]
    intro s z hz
    obtain ⟨x,rfl⟩ := s.mem_fieldRange.mp hz
    exact fun σ : I => fixes hd w hw s σ x
  have hI : I=⊥ := by
    apply bot_unique
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.ext
    intro x
    exact (show x∈M from hM (IntermediateField.mem_top)) ⟨σ,hσ⟩
  rw [over_rat]
  change Nat.card I=1
  rw [hI,Subgroup.card_bot]

open scoped Pointwise

private theorem at_embedding (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : (42:𝓞 L)∉w.asIdeal) (he : w.asIdeal.ramificationIdx ℤ=1)
    (s : K →ₐ[ℚ] L)
    (h : ∀ a : 𝓞 K, ∃ b : 𝓞 L, (b:L)=s a ∧ (a∈v.asIdeal ↔ b∈w.asIdeal)) (x : K) :
    w.valuation L (s x)=v.valuation K x := by
  let : Algebra K L := s.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => (s.commutes q).symm
  have : w.asIdeal.LiesOver v.asIdeal := by
    constructor
    ext a
    obtain ⟨b,hb,ha⟩ := h a
    have hm : b=algebraMap (𝓞 K) (𝓞 L) a := Subtype.ext hb
    rw [ha,hm]
    rfl
  have h1 := v.valuation_liesOver L w x
  rw [← same_index hd v w hw,he,pow_one] at h1
  exact h1.symm

private theorem compare_lifts [Algebra K L] [IsScalarTower ℚ K L]
    [IsNormalClosure ℚ K L] [IsGalois ℚ L]
    (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v u : HeightOneSpectrum (𝓞 K)) (hv : (42:𝓞 K)∉v.asIdeal)
    (he : v.asIdeal.under ℤ=u.asIdeal.under ℤ) (x : K)
    (h : ∀ (s t : K →ₐ[ℚ] L) (w : HeightOneSpectrum (𝓞 L)),
      (42:𝓞 L)∉w.asIdeal → IsSquare (w.valuation L (s x/t x))) :
    IsSquare (v.valuation K x/u.valuation K x) := by
  obtain ⟨⟨J,hJ,hvJ⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 L)
  obtain ⟨⟨T,hT,huT⟩⟩ := u.asIdeal.nonempty_primesOver (S:=𝓞 L)
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨J,hJ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩
  have : w.asIdeal.LiesOver v.asIdeal := hvJ
  let p := v.asIdeal.under ℤ
  have hp : T.LiesOver p := by
    have : u.asIdeal.LiesOver p := ⟨he⟩
    exact Ideal.LiesOver.trans T u.asIdeal p
  have hm : w.asIdeal.LiesOver p := Ideal.LiesOver.trans w.asIdeal v.asIdeal p
  have hw : (42:𝓞 L)∉w.asIdeal := by
    intro h'
    exact hv ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal 42).mpr (by simpa only [map_ofNat] using h'))
  have ht := over_closure hd w hw
  have hi := v.valuation_liesOver L w x
  rw [← same_index hd v w hw,ht,pow_one] at hi
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p T w.asIdeal Gal(L/ℚ)
  let s := IsScalarTower.toAlgHom ℚ K L
  let t := σ.toAlgHom.comp s
  have hu : w.valuation L (t x)=u.valuation K x := by
    apply at_embedding hd u w hw ht t
    intro a
    refine ⟨σ • (algebraMap (𝓞 K) (𝓞 L) a),rfl,?_⟩
    rw [← hσ,Ideal.smul_mem_pointwise_smul_iff]
    exact Ideal.mem_of_liesOver T u.asIdeal a
  change v.valuation K x = w.valuation L (s x) at hi
  rw [hi,← hu,← map_div₀]
  exact h _ _ _ hw

private theorem general_compare (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v u : HeightOneSpectrum (𝓞 K)) (hv : (42:𝓞 K)∉v.asIdeal)
    (he : v.asIdeal.under ℤ=u.asIdeal.under ℤ) (x : K)
    (h : ∀ (M : Type) [Field M] [NumberField M] (s t : K →ₐ[ℚ] M)
      (w : HeightOneSpectrum (𝓞 M)), (42:𝓞 M)∉w.asIdeal → IsSquare (w.valuation M (s x/t x))) :
    IsSquare (v.valuation K x/u.valuation K x) := by
  have : Nonempty (K →ₐ[ℚ] AlgebraicClosure K) :=
    ⟨IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)⟩
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  have : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ _
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let : NumberField L := NumberField.of_module_finite ℚ L
  have : IsNormalClosure ℚ K L := isNormalClosure_normalClosure ℚ K (AlgebraicClosure K)
  exact compare_lifts (L:=L) hd v u hv he x (h L)

private noncomputable def below (v : HeightOneSpectrum (𝓞 K)) : ℕ := (v.asIdeal.under ℤ).absNorm

omit [NumberField K] in
private theorem prime_below (v : HeightOneSpectrum (𝓞 K)) : (below v).Prime := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime _

private theorem twist_one (hd : ∃ n : ℕ, NumberField.discr K∣42^n)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (42:𝓞 K)∉v.asIdeal) :
    v.valuation K (below v : K)=exp (-1:ℤ) := by
  let p := v.under ℤ
  have : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have he := p.valuation_liesOver K v (algebraMap ℤ ℚ (below v:ℤ))
  have hn : (below v:ℤ)≠0 := Int.natCast_ne_zero.mpr (prime_below v).ne_zero
  have hp : Ideal.span {(below v:ℤ)}=p.asIdeal :=
    Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ)
  rw [unramified hd v hv,pow_one,p.valuation_of_algebraMap,
    p.intValuation_eq_exp_neg_multiplicity hn,hp,p.irreducible.multiplicity_self] at he
  simpa using he.symm

private theorem twist_other (v : HeightOneSpectrum (𝓞 K)) (q : ℕ)
    (hq : q.Prime) (h : q≠below v) : v.valuation K (q:K)=1 := by
  have hn : (q:𝓞 K)∉v.asIdeal := by
    intro hmem
    have ht : (below v : ℤ)∣(q:ℤ) := Int.cast_mem_ideal_iff.mp (by simpa using hmem)
    exact h ((Nat.prime_dvd_prime_iff_eq (prime_below v) hq).mp
      (Int.natCast_dvd_natCast.mp ht)).symm
  simpa using (v.valuation_eq_one_iff_notMem (K:=K)).mpr hn

private theorem support_finite (x : K) (hx : x≠0) :
    {v : HeightOneSpectrum (𝓞 K) | ¬IsSquare (v.valuation K x)}.Finite := by
  obtain ⟨a,b,-,he⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain ⟨ha,hb⟩ := div_ne_zero_iff.mp (he.trans_ne hx)
  have hh : a*b≠0 := by
    intro h
    exact (mul_ne_zero ha hb) (congrArg (algebraMap (𝓞 K) K) h)
  apply (Ideal.finite_factors (show Ideal.span {a*b} ≠ (0:Ideal (𝓞 K)) by simpa using hh)).subset
  intro v hv
  apply Ideal.dvd_iff_le.mpr
  rw [Ideal.span_singleton_le_iff_mem]
  by_contra h
  have ha' : a∉v.asIdeal := fun hh' => h (Ideal.mul_mem_right b _ hh')
  have hb' : b∉v.asIdeal := fun hh' => h (Ideal.mul_mem_left _ a hh')
  apply hv
  rw [← he,map_div₀,(v.valuation_eq_one_iff_notMem (K:=K)).mpr ha',
    (v.valuation_eq_one_iff_notMem (K:=K)).mpr hb',div_one]
  exact IsSquare.one

private theorem adjust {x : ℤᵐ⁰} (hx : ¬IsSquare x) : IsSquare (x*exp (-1:ℤ)) := by
  have hn : x≠0 := by intro h;apply hx;rw [h];exact IsSquare.zero
  have hh : log x≠log x/2+log x/2 := by
    intro h
    apply hx
    exact ⟨exp (log x/2),by rw [← exp_add,← h,exp_log hn]⟩
  refine ⟨exp (log x/2),?_⟩
  rw [← exp_add,show log x/2+log x/2=log x+(-1) by omega,exp_add,exp_log hn]

theorem parity_twist (hd : ∃ n : ℕ, NumberField.discr K∣42^n) (x : K) (hx : x≠0)
    (hv : ∀ (M : Type) [Field M] [NumberField M] (s t : K →ₐ[ℚ] M)
      (w : HeightOneSpectrum (𝓞 M)), (42:𝓞 M)∉w.asIdeal → IsSquare (w.valuation M (s x/t x))) :
    ∃ q : ℚ, q≠0 ∧ ∀ v : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉v.asIdeal →
      IsSquare (v.valuation K (x*(q:K))) := by
  classical
  let T := (support_finite x hx).toFinset.image below
  have ht (p : ℕ) (hp : p∈T) : p.Prime := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    exact prime_below u
  have h0 : ∏ p∈T, p≠0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (ht p hp).ne_zero)
  refine ⟨((∏ p∈T, p : ℕ):ℚ),by exact_mod_cast h0,?_⟩
  intro v h
  rw [Rat.cast_natCast,Nat.cast_prod,map_mul,map_prod]
  by_cases hp : below v ∈ T
  · rw [Finset.prod_eq_single_of_mem (below v) hp
      (fun q hq hq' => twist_other v q (ht q hq) hq'),twist_one hd v h]
    apply adjust
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hp
    have hh : v.asIdeal.under ℤ = u.asIdeal.under ℤ := by
      rw [← Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ),
        ← Int.ideal_span_absNorm_eq_self (u.asIdeal.under ℤ)]
      exact congrArg (fun n : ℕ => Ideal.span {(n:ℤ)}) he.symm
    intro hs
    apply ((support_finite x hx).mem_toFinset.mp hu)
    have hdv := general_compare hd v u h hh x hv
    have hk := hs.div hdv
    rwa [div_div_cancel₀ ((map_ne_zero (v.valuation K)).mpr hx)] at hk
  · rw [Finset.prod_eq_one (fun p hp' =>
      twist_other v p (ht p hp') (by intro e; exact hp (e ▸ hp'))),mul_one]
    by_contra hh
    exact hp (Finset.mem_image.mpr ⟨v,(support_finite x hx).mem_toFinset.mpr hh,rfl⟩)

end FctCubeSeven.C5.Octic

/- The labels are the eight embeddings of the field used in section
eleven of Poonen, Schaefer and Stoll. Both transitivity and the
equivariant descent are statements about the actual Galois groups. -/
namespace FctCubeSeven.C5.Octic
open NumberField

theorem conjugate_emb {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Normal F L] (s t : E →ₐ[F] L) :
    ∃ g : Gal(L/F), g.toAlgHom.comp s=t := by
  let e := s.equivFieldRange.symm.trans t.equivFieldRange
  refine ⟨e.liftNormal L,AlgHom.ext fun x => ?_⟩
  have h := e.liftNormal_commutes L (s.equivFieldRange x)
  unfold e at h
  rw [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply] at h
  exact h

theorem d_descend {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosure ℚ k] (d : (K →ₐ[ℚ] k) → k)
    (h : ∀ g : Gal(k/ℚ), ∀ s, g (d s)=d (g.toAlgHom.comp s)) :
    ∃ x : K, ∀ s : K →ₐ[ℚ] k, s x=d s := by
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let ι : K →ₐ[ℚ] k := IsAlgClosed.lift
  have ht : d ι ∈ ι.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange,
      IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg' : g.toAlgHom.comp ι = ι :=
      AlgHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg (ι x)
        (ι.mem_fieldRange.mpr ⟨x,rfl⟩)
    rw [h,hg']
  obtain ⟨x,hx⟩ := ι.mem_fieldRange.mp ht
  refine ⟨x,?_⟩
  intro s
  obtain ⟨g,rfl⟩ := conjugate_emb ι s
  change g (ι x)=_
  rw [hx,h]

variable {K : Type} [Field K] [NumberField K]

theorem transitive (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L]
    (s t : K →ₐ[ℚ] L) :
    ∃ g : Gal(L/ℚ_[2]), (g.toRingHom.comp s.toRingHom).toRatAlgHom=t := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  apply with_dvr_field θ hθ P hp hd
  intro S F _ _ _ _ _ _ _ _ _ _ _ _ _ _ i f j B _ _ _ _ _ hb he
  have hh := (restrict_bijective (L:=L) θ P hp hd j B hb he).2
  obtain ⟨σ,rfl⟩ := hh s
  obtain ⟨τ,rfl⟩ := hh t
  obtain ⟨g,rfl⟩ := conjugate_emb σ τ
  exact ⟨g,rfl⟩

end FctCubeSeven.C5.Octic

/-!
The product of the eight descent coordinates is a square in the
base field, not just a square after extending scalars. The proof
uses the even parity of the signs of an actual geometric period.
-/

namespace FctCubeSeven.Cyclic.Special
open Family FctCubeSeven.Cyclic.Norm Matrix KleinDiv.Fibre TripleTrace Octic Octic.Flex Seven
open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] {ζ j : k} {v : Vec k}
    {X W : Period k} {σ : k ≃ₐ[ℚ] k} {e : Vec k → Vec k} {d : Idx → k}
    {u : Idx → Idx → k}

theorem Motion.defect (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hw : effective ζ W) (he : (2:ℕ) • W=X)
    (hf : ∀ i l, action σ (X i l)=X (s.label i) (s.label l)) :
    ∃ T, effective ζ T ∧ (2:ℕ) • T=0 ∧
      ∀ i l, action σ (W i l)-W (s.label i) (s.label l)=T (s.label i) (s.label l) := by
  obtain ⟨D,hd,hr,hD⟩ := hw
  have hb : valid (push e D) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    refine ⟨s.clean hz (hd a ha).1,?_⟩
    intro h
    obtain ⟨r,_,ht⟩ := s.coeff a.1
    change e a.1=0 at h
    rw [h,mulVec_zero,smul_zero] at ht
    exact (hd a ha).2 (funext (fun i => σ.injective
      ((congrFun ht i).trans (map_zero σ).symm)))
  have hw' : effective ζ W := ⟨D,hd,hr,hD⟩
  have h (i l) : action σ (W i l)=periods ζ (push e D) (s.label i) (s.label l) := by
    rw [←hD,s.period hz hv hd]
  have h2 (i l) : (2:ℕ) • W i l=X i l := congrFun (congrFun he i) l
  refine ⟨_,(effective.periods hb (by rw [weight_push,hr]) ζ).sub hw',?_,?_⟩
  · funext a b
    obtain ⟨i,rfl⟩ := s.label_surj a
    obtain ⟨l,rfl⟩ := s.label_surj b
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_sub,←h,←map_nsmul,h2,hf,sub_self]
  intro i l
  rw [h]
  rfl

private theorem eight : Fintype.card Idx=8 := by decide +kernel

omit [CharZero k] in
private theorem relocate (hd : ∀ i, d i≠0)
    (hc : ∀ i l r, u i l*u l r=u i r)
    (hs : ∀ i l, u i l^2=d l/d i) (a b : Idx) :
    (∏ l, u a l)*d a^4=(∏ l, u b l)*d b^4 := by
  have hh : (∏ l, u a l)=(∏ l, u a b*u b l) := by simp only [hc]
  have h8 : u a b ^ 8=(d b/d a)^4 := by rw [←hs];ring
  rw [hh,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,eight,h8]
  field_simp [hd a]

variable [IsAlgClosed k]

theorem Motion.fixed_root (s : Motion ζ σ e) (hz : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hw : effective ζ W) (he : (2:ℕ) • W=X)
    (hf : ∀ i l, action σ (X i l)=X (s.label i) (s.label l))
    (hd : ∀ i, d i≠0) (hd' : ∀ i, σ (d i)=d (s.label i))
    (hc : ∀ i l r, u i l*u l r=u i r)
    (hs : ∀ i l, u i l^2=d l/d i)
    (ht : ∀ i l, σ (u i l)=character (action σ (W i l)-W (s.label i) (s.label l))*
      u (s.label i) (s.label l)) (a : Idx) :
    σ ((∏ l, u a l)*d a^4)=(∏ l, u a l)*d a^4 := by
  obtain ⟨T,hT,h2,hv'⟩ := s.defect hz hv hw he hf
  obtain ⟨m,hm,hp,hχ⟩ := hT.signs h2 hz hv
  have h8 (i) : m i ^ 8=1 := by
    rw [show (8:ℕ)=2*4 from rfl,pow_mul,hm,one_pow]
  have h : (∏ l, σ (u a l))=(∏ t, m (s.label a)*m t*u (s.label a) t) := by
    refine Fintype.prod_bijective s.label ⟨s.label_inj,s.label_surj⟩ _ _ ?_
    intro l
    rw [ht,hv',hχ]
  rw [map_mul,map_prod,map_pow,hd',h,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,eight,h8,hp,one_mul,one_mul]
  exact relocate hd hc hs _ _

end
end FctCubeSeven.Cyclic.Special

/-!
The simultaneous lift gives an element of the octic field. Its
rational norm is a square. Over every number field containing two
embeddings the quotient of their values has even valuations outside
the bad primes: inertia fixes both labels and hence the corresponding
elliptic half by good reduction.
-/

namespace FctCubeSeven.Cyclic.Special
open FctCubeSeven.Cyclic.Norm Matrix Octic Octic.Flex Seven
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ j : k} {X W : Period k} {N : Mat k}
    {o : Gal(k/ℚ) → Idx → Idx} {u : Idx → Idx → k} {d : Idx → k} {x : K}

theorem inertial_ratio (lab : (K →ₐ[ℚ] k) ≃ Idx)
    (ho : ∀ (σ:Gal(k/ℚ)) t, o σ (lab t)=lab (σ.toAlgHom.comp t))
    (hx : ∀ t : K →ₐ[ℚ] k, t x=d (lab t))
    (hs : ∀ i l, u i l^2=d l/d i)
    (ht : ∀ σ i l, σ (u i l)=character (action σ (W i l)-W (o σ i) (o σ l))*
      u (o σ i) (o σ l))
    (he : (2:ℕ) • W=X)
    (hfix : ∀ σ i l, action σ (X i l)=X (o σ i) (o σ l))
    (M : Type) [Field M] [NumberField M] (s t : K →ₐ[ℚ] M)
    (w : HeightOneSpectrum (𝓞 M)) (hw : (42:𝓞 M)∉w.asIdeal) :
    IsSquare (w.valuation M (s x/t x)) := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let ι : M →ₐ[ℚ] k := IsAlgClosed.lift
  let i := lab (ι.comp t)
  let l := lab (ι.comp s)
  have hr : ι (s x/t x)=u i l ^ 2 := by
    rw [map_div₀,hs]
    exact congrArg₂ (· / ·) (hx (ι.comp s)) (hx (ι.comp t))
  apply C5.Formal.closure_support ι w hw hr (fun _ : Unit => W i l)
  intro σ hσ hI
  have h (a : K →ₐ[ℚ] M) : o σ (lab (ι.comp a))=lab (ι.comp a) := by
    rw [ho]
    exact congrArg lab (AlgHom.ext fun z => hσ (a z))
  have hi : o σ i=i := h t
  have hl : o σ l=l := h s
  have h2 : (2:ℕ) • W i l=X i l := congrFun (congrFun he i) l
  have hv : action σ (W i l)=W i l := hI () (by rw [h2,hfix,hi,hl])
  rw [ht,hi,hl,hv,sub_self,char_zero,one_mul]

set_option maxHeartbeats 750000 in
theorem global_ratios (hz : IsPrimitiveRoot ζ 7) (hN : N.det≠0)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : ∀ σ, Motion ζ σ (Passport.move N σ)) (hx : effective ζ X)
    (hfix : ∀ σ i l, action σ (X i l)=X ((s σ).label i) ((s σ).label l))
    (lab : (K →ₐ[ℚ] k) ≃ Idx)
    (ho : ∀ (σ:Gal(k/ℚ)) t, (s σ).label (lab t)=lab (σ.toAlgHom.comp t))
    (hd : Module.finrank ℚ K=8) :
    ∃ (W : Period k) (x : K), effective ζ W ∧ x≠0 ∧ IsSquare (Algebra.norm ℚ x) ∧
      (∀ (M : Type) [Field M] [NumberField M] (a b : K →ₐ[ℚ] M)
        (w : HeightOneSpectrum (𝓞 M)), (42:𝓞 M)∉w.asIdeal →
          IsSquare (w.valuation M (a x/b x))) ∧
      SquareLift (fun σ : Gal(k/ℚ) => σ) (fun σ => (s σ).label) X W
        (fun i l => lab.symm l x/lab.symm i x) := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨W,d,hw,hn,hd',HL⟩ := global_lift hz hN p hv s hx hfix
  obtain ⟨x,he⟩ := C5.Octic.d_descend (fun t => d (lab t)) (fun σ t => by
    rw [hd',ho])
  have hd0 (i : Idx) : lab.symm i x=d i := (he _).trans (congrArg d (lab.apply_symm_apply i))
  have hx0 : x≠0 := (map_ne_zero (lab.symm none)).mp ((hd0 none).trans_ne (hn _))
  refine ⟨W,x,hw,hx0,?_,?_,?_⟩
  · obtain ⟨h2,u,hu,hc,hs,ht⟩ := HL
    have ha (i l) : u i l^2=d l/d i := by
      by_cases hi : i=l
      · subst l;rw [hu,one_pow,div_self (hn i)]
      exact hs i l hi
    apply C5.Octic.norm_square x hd (d none) (fun t => u none (lab t))
    · intro t
      rw [he,ha,mul_div_cancel₀ _ (hn none)]
    intro σ
    rw [lab.prod_comp (u none)]
    exact (s σ).fixed_root hz hv hw h2 (hfix σ) hn (hd' σ) hc ha (ht σ) none
  · obtain ⟨h2,u,hu,_,hs,ht⟩ := HL
    have ha (i l) : u i l^2=d l/d i := by
      by_cases hi : i=l
      · subst l;rw [hu,one_pow,div_self (hn i)]
      exact hs i l hi
    exact inertial_ratio (o:=fun σ => (s σ).label) lab ho he ha ht h2 hfix
  simpa only [hd0] using HL

end
end FctCubeSeven.Cyclic.Special

/-!
Selection of the unramified octic representative for the actual
Galois invariant elliptic period. The rational factor fixes all
ratios and has square norm in degree eight.
-/

namespace FctCubeSeven.Cyclic.Special
open FctCubeSeven.Cyclic.Norm Matrix Octic Octic.Flex Seven
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

variable {K k : Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ j : k} {X W : Period k} {N : Mat k}

theorem fifth_discr (θ : 𝓞 K) (hθ : C5.Octic.Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=8) : ∃ n : ℕ, NumberField.discr K∣42^n := by
  obtain ⟨b,hb⟩ := C5.Octic.field_disc θ hθ P hp hd
  exact ⟨12,b^2*(-12252303),by rw [←mul_assoc,←hb];norm_num⟩

theorem global_supported (hz : IsPrimitiveRoot ζ 7) (hN : N.det≠0)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : ∀ σ, Motion ζ σ (Passport.move N σ)) (hx : effective ζ X)
    (hfix : ∀ σ i l, action σ (X i l)=X ((s σ).label i) ((s σ).label l))
    (lab : (K →ₐ[ℚ] k) ≃ Idx)
    (ho : ∀ (σ:Gal(k/ℚ)) t, (s σ).label (lab t)=lab (σ.toAlgHom.comp t))
    (hd : Module.finrank ℚ K=8) (hdisc : ∃ n : ℕ, NumberField.discr K∣42^n) :
    ∃ (W : Period k) (x : K), effective ζ W ∧ x≠0 ∧ IsSquare (Algebra.norm ℚ x) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉w.asIdeal → IsSquare (w.valuation K x)) ∧
      SquareLift (fun σ : Gal(k/ℚ) => σ) (fun σ => (s σ).label) X W
        (fun i l => lab.symm l x/lab.symm i x) := by
  obtain ⟨W,x,hW,h0,hn,hv',h⟩ := global_ratios hz hN p hv s hx hfix lab ho hd
  obtain ⟨q,hq,hp⟩ := C5.Octic.parity_twist hdisc x h0 hv'
  have hqK : (q:K)≠0 := by exact_mod_cast hq
  have hqk : (q:k)≠0 := by exact_mod_cast hq
  refine ⟨W,x*(q:K),hW,mul_ne_zero h0 hqK,?_,hp,?_⟩
  · change IsSquare (Algebra.norm ℚ (x*algebraMap ℚ K q))
    rw [map_mul,Algebra.norm_algebraMap,hd]
    exact hn.mul ⟨q^4,by ring⟩
  simpa only [map_mul,map_ratCast,mul_div_mul_right _ _ hqk] using h

end
end FctCubeSeven.Cyclic.Special

end

section

/-!
An independently reconstructed cyclic Klein frame and contact cubic.
Reference: Poonen–Schaefer–Stoll, sections 11.1–11.2.
The coefficient data are validated by exact kernel decisions.
-/

namespace FctCubeSeven.KleinTensor
open C5.Octic

def record10 : Entry where
  T := ⟨12,24,-112,84,0,-14,0,3⟩
  A := ⟨⟨-624456,2296728,-2790648,444528,444528,-49392,-74088,47628⟩,
    ⟨24444,74088,-150528,36456,25872,-5880,-4116,2436⟩,
    ⟨-210,-1470,1750,-154,-294,28,56,-21⟩⟩
  W := 5206846111072704
  u := ⟨⟨⟨20533515758594447616,70620967330843894272,-96054381376222804416,11154122545457340288,15902271346076829504,-1993405086778648032,-2838406495511373696,1234148353398898560⟩,⟨-1832006354472379008,-6161417817733515456,8515204592046483744,-1024726151369344032,-1410869374361985888,182074662994605696,250570780644252096,-110245684076815392⟩,⟨-3423563540966016,-11810566505148768,16140977349362208,-1899507664317312,-2672231989184352,339664714963560,476623604395008,-207999198499176⟩⟩,
    ⟨⟨247773360518233837056,832852221481754643456,-1153742288797643299776,139624015384436655744,191261450475071238528,-24741625561797973248,-33932013951379182912,14953710787859507328⟩,⟨-12953848511957484096,-43845414561356486400,60400199405560861728,-7227354274624034208,-10007253666555421248,1285603917458638176,1779264592652911392,-781057960075970640⟩,⟨-25943505598277568,-87216900711319008,120666401867519424,-14596319120199264,-20007263114461728,2586058503614208,3549618230793264,-1564186859855424⟩⟩,
    ⟨⟨-28823286500299303488,-89755884031118171328,124049090641537660032,-14541859086389381376,-20612970069437180736,2625949745406013824,3681501632132304960,-1575979178886692496⟩,⟨-7425439336783917792,-25102590357408006240,34638290251213614336,-4165019754060975264,-5740382145545431776,739829912435904528,1019911341511233360,-448438864417866504⟩,⟨-14131091081767968,-48113471808497088,66234646765034496,-7915769140876128,-10972586610540576,1408128072318072,1951455762724104,-856408716575496⟩⟩⟩
  v := ⟨⟨⟨167248052723808,8911152117701568,-13388341239044352,2427521544268128,2325767246055792,-344858025122352,-379410107692896,202512337163136⟩,⟨-46598350843296,-83109429635904,106070049421056,-3722935780368,-16290073958256,1666607263272,3283813240848,-1053011929032⟩,⟨120548658888,-616143813264,457778712888,-17381933856,-78659785260,130691232,16238385576,-5958119916⟩⟩,
    ⟨⟨2562568192265760,3440453739726528,-5736222055043424,522632668473216,898411781667456,-134116257117024,-165267884522160,63962314654896⟩,⟨-58274697583872,-213158314230624,263915390767392,-22952386237536,-42937950817440,4566874411008,8081913114072,-3196086751368⟩,⟨-308211932952,-548511100704,1278552322656,-285494996304,-219920670648,43128106560,33064881696,-19557009360⟩⟩,
    ⟨⟨5459657190621984,5923016549807616,-8689603818450240,957314581312320,1434156374719152,-189272792596608,-251633682240192,104224362497136⟩,⟨-145611465810048,-603650777014656,829466798446944,-104668974068400,-138460825742400,17756331562872,24365125782648,-10983160446048⟩,⟨-423957689064,-444611571264,650286897624,-25256080584,-98492179716,12137948172,19587348396,-6116816412⟩⟩⟩
  w := ⟨⟨⟨-274399441398432,-7441290963745632,11896694118096480,-2228796639008352,-2063672841569472,318403636632144,332956432043424,-181348003016208⟩,⟨20982607988832,51323819064336,-61017449124240,2089948836528,9353310091776,-877558950072,-1913613691752,624573397728⟩,⟨-49835367288,422459407440,-468201338640,78284047968,82923586704,-8690966928,-13951289016,7169347584⟩⟩,
    ⟨⟨1322842927724640,2076755948731296,-3587364929838816,398660142019104,567818377789824,-92792081632320,-103281621295104,43300226912544⟩,⟨-53214594463296,-239723855613648,278674024869072,-23936295177648,-45889677637776,4566874411008,8573867584128,-3406924381392⟩,⟨-308211932952,-548511100704,1278552322656,-285494996304,-219920670648,43128106560,33064881696,-19557009360⟩⟩,
    ⟨⟨-2746390376340576,369151107363360,3428753868564192,-813400402532256,-540499466799936,175296345518448,69882235390800,-43003819198368⟩,⟨55268276482944,307420084112400,-378703394855856,39220504068816,62898814754496,-6931960963704,-11485798924320,4847305122072⟩,⟨450562689864,-128796209136,-354303929952,112263768288,56916031536,-21041288352,-6240506328,4910256288⟩⟩⟩
  a := ⟨⟨40873460544,-87470145000,41410450368,6775063596,-6556269384,-1231342560,1841877072,-410114124⟩,
    ⟨245691936,-428359176,62037528,93238572,-6854316,-12803700,6040524,842520⟩,
    ⟨-4713120,10794882,-5920740,-679903,961744,125958,-255766,65305⟩⟩
  b := ⟨⟨-17187027500421960048,-75649821313522231440,56484377805070753776,27109416266771043744,-9014857297386681888,-6662870366290636680,437415922018217016,4454757850056444⟩,
    ⟨2035259398928311416,7195347854714113416,-9772170133400418744,1183741739188663536,1575732197158855344,-222209277132812508,-280685146749917868,131818611332309202⟩,
    ⟨4320103492795608,12958767948445704,-17923951791551736,1988107105881456,3007373840009280,-343990415042316,-530931055276692,222323838525306⟩⟩
  c := ⟨⟨-22126020742024416,45237523031755488,-21535082562528864,-2771832038474016,3601082020167072,365260756114800,-1059558775607808,221200431864552⟩,
    ⟨-130378814609904,484589561713488,-387203160511440,-20781474182784,73472062151376,8408510502840,-14297555435184,3048323977188⟩,
    ⟨1861873966512,-4726056331584,3325177015776,60085293912,-563801974848,-24406587576,124189343208,-39816484092⟩⟩
  F := ⟨0,1,-1,0,0,3,0,3,3,3,-1,1,3,-12,3⟩
  S := ⟨⟨141164088011184138526112690705503380960137969664,0,0,0,0,0,0,0⟩,
    ⟨-14418903275428094149452939122062131055214092615680,-49125102627892080207087216365515176574128013443072,69217457821483955923970589342598491130787651125248,-8846282848700872680969728617544878540168646098944,-11528400520913371312965869740949442778411267522560,1529277620121161500699554149309619960401494671360,2023351928160305985540948566778881793761977565184,-910844472643592893823250932885509910480890232832⟩,
    ⟨19057151881509858701025213245242956429618625904640,64653152309122335444959612343120548479743190106112,-89356867711079559687029333216583640147767334797312,10634361296842538435633822699814588032330393714688,14775174545170606499066461627176020540494440824832,-1905715188150985870102521324524295642961862590464,-2635062976208770585820770226502729777922575433728,1152840052091337131296586974094944277841126752256⟩,
    ⟨-49346931909052512424771107736623824744208230252544,-165020818885074257937025735434733452342401286537216,229909244674215233612862202262363173123744706592768,-28044598818221915520521054553493338350747409973248,-38114303763019717402050426490485912859237251809280,4964270428393308871501629623143535563764851933184,6752348876534974626165723705413245055926599548928,-2984612146522178928837811174916357197442917072896⟩,
    ⟨-53037364495630612046239482365067698846451837173760,-179843048126248592482267567958811307343215773351936,245578458443456672989260710930674048410320021225472,-29032747434300204490203843388431862017468375760896,-40655257347221031895520454923184973716519735263232,5176016560410085079290798659201790635205058887680,7246423184574119111007118122882506889287082442752,-3166108831107987106942813205823432972963094462464⟩,
    ⟨142999221155329532326952155684674924912619763269632,486733775462562909638036557552575657550555719401472,-671470511973199218922542698789177748767056275701760,81028186518419695513988684464958940671119194587136,111331410744820557250927542069740333117228812075008,-14351682281137054083488123555059510397614026915840,-19762972321565779393655776698770473334419315752960,8705118760689688542443615926839375159208508129280⟩,
    ⟨3771097779727347700626153308847018891363685761024,12845932009017756605876254854200807667372555239424,-16327979513293632022853701224936557731055958491136,1552804968123025523787239597760537190561517666304,2682117672212498631996141123404564238242621423616,-305855524024232300139910829861923992080298934272,-494074308039144484841394417469261833360482893824,201662982873120197894446701007861972800197099520⟩,
    ⟨30592274501852334020587564542892661273789899997184,98673697519817712829752770803146863291136440795136,-141540525579213962895515657880718056642698337583104,18680714313480034331622246070028280747058257985536,23621457393871479180036190244720899080663086923776,-3199719328253507139925220989324743301763127312384,-4117285900326204040344953478910515278004024115200,1872104691005465837120113541022985314161829740544⟩,
    ⟨14539901065151966268189607142666848238894210875392,57030291556518391964549527045023365907895739744256,-75569841781987242157645660424346143273993859760128,8328681192659864173040648751624699476648140210176,12469494440987932236473287678986131984812187320320,-1529277620121161500699554149309619960401494671360,-2258625408178946216417803051288054095362207514624,964621268076424946595103386487606436560942792704⟩,
    ⟨-71045868866200245718213572765069773017509438160896,-241108262323102508602600475724999774679915652186112,320771862657414090777503404179805516001753513066496,-34914584434766210262125205501161169557474124496896,-52889478308190323901116888117661933399731692634112,6470020700512606349113498324002238294006323609600,9552103288756793373600292071072395444969335947264,-4056787005464267980976619468608156686163964985344⟩⟩
  N := ⟨⟨5206846111072704,0,0,0,0,0,0,0⟩,
    ⟨76721283514173312,297534063489868800,-401423040658414656,46117779840929664,66325301652949920,-8306159272425504,-11901362539594752,5171425389228672⟩,
    ⟨-106262165532096,-11157527380870080,30001351401895104,-13141087804135872,-6446571375613824,1363697790995232,619862632270560,-708414436880640⟩,
    ⟨-37510544432829888,-136121834046614976,193893031374231168,-23306834973373056,-31612994245798560,4215065899439808,5702736216889152,-2497160890004256⟩,
    ⟨138990912515981568,459690128091847296,-630772214598521856,75871186189916544,104384867274362304,-13389032857044096,-18595878968116800,8217607467815424⟩,
    ⟨447682503386720448,1687018139987556096,-2253324640829939712,260094360500726976,374149084838510016,-46365724893837888,-66821191758766368,29168964438560352⟩,
    ⟨-44417585192416128,-161412229443253824,207530009284183488,-22810944867556608,-34712307407151360,4091093372985696,6198626322705600,-2674264499224416⟩,
    ⟨-7332089421714624,10413692222145408,-8182186745971392,6198626322705600,3099313161352800,-371917579362336,-123972526454112,336496857518304⟩,
    ⟨124964306665744896,288608041585172736,-351834030076769856,19091769073933248,55167774272079840,-5578763690435040,-11033554854415968,3843148320077472⟩,
    ⟨-396676663931314368,-1165589693721561024,1346589582344564544,-82813647671346816,-219183426770870016,20703411917836704,42150658994398080,-15425724363075936⟩⟩
  d := ⟨27111246424392941400313573871616,1659872230064873963284504522752,-94612717113697815907216757796864,36517189061427227192259099500544,109551567184281681576777298501632,263919684580314960162236219117568,-65288307715885042555857177894912,106231822724151933650208289456128,58095528052270588714957658296320,-516220263550175802581480906575872⟩
  q := ⟨⟨503463432447463531720437515619764407601787631270920210548665684702057626228228096,1769229548836479044451031741206779919484283807562656625713368769759697385870589952,-2466679227801992569699702782986584900105045460997173200353362824340492801582039040,307628706060566195615300945525035486618198503004302058529477388066993117773955072,410050111751347120932717492554105358347717198909762814983011921297828504141824000,-53671003515898545384304578469859568014845651146188955116665338143204664208785408,-72351064162348803115683930908435478784019434652078150021446992335661296064135168,32296327849368006572510225365928107747958297476035604570566748467933730754789376⟩,
    ⟨2640700404026335249439575061980816515630953306981652949561890214686108201856794624,8824434614455371508041959570237701256541292298518632830935362455632620962847916032,-12245372048354006999871623893197976550266584012953236917483794229263863489021083648,1486646443252407828539684714909493598245799840771128651502218839996736713873424384,2030724362959052408428696153601283679436313746981682512296820943570198306226176000,-263317259063690462292920934583633117100242015858624832427821115682935713707327488,-359906840942896673001516610607489045955482067157368962179375034921979761349623808,158820497705270065832824511265717977434596098211743235604576644564715399400128512⟩,
    ⟨2905364040781218343549073263977643157808037714005859044021673691507454926162755584,9764191365806268376434808497935033765425051029429540676625952824595568117483044864,-13395829469825770677769773307704221736300061809945205744866925263564164680736833536,1593467751729600034075363436938032917947430549795049720065729818605307529904783360,2218540331605034511946704026063843428967769738914065302600785895966549723932786688,-283910886898313673255319635320794852875038479626092920469190158841448878582005760,-394923818740075204916088358384331694017556964461091564474749703756619719322370048,172942586361232560328802092392501995989210902785533434321043730870092767474745344⟩,
    ⟨-726664587154237621710589371974929675313018511461148655471663520719520521380691968,-2463112442702949105854129303845003158257830397108243834915097895247298991736487936,3289747433065934657392841247088520569870425240446902827837358943699829330467094528,-366962306357792867907724003653975557200703105944959166805431938456691604182794240,-544025849851184091365718395200672099557707846883708176627620133805677741114130432,67065973833109218001440016559960343054204412977241207072777060905600395344084992,97761153627067202482689154574010515593376386152772023508648239014180700511272960,-41923672196473331039941873705849211784992909443182280730054515889969368695570432⟩,
    ⟨-2327924220825960759807304674190974844741070081952034684810766672432482933064859648,-7590535249608174971566707961214890503936104430256455125963624868458698161241718784,10814570525082973112563728322512518253205282800224104535069737965215307228568879104,-1389405988179945511289925995246662898980484047886813469663390298660394525748363264,-1799169715726259945344531748599619358347767920498925021728001386235411848077770752,241291710203903816939963537840726886423278920602900429794447903910366639770566656,315699533656941916725722686648322639703137698665383104411682702073490059760238592,-142042846420822656648901712091916895606872267968823144372029100102361618155831296⟩,
    ⟨230476057369682343673094218399934701551848883283811175681335897859263825348395008,293673984797155271372765289905416409026174603409658701778309490300920985823477760,-461390989235388804899658374796435248294491695179607403627234112332705825422311424,40952941319674223569978705764292554201965660564130597331319222361998999175561216,73782985187512237506242626914179973686186066140334464613451160949717205126217728,-9828185218167208771561958948519033192143697942122886517846793669201921289748480,-13407987781075794747958698962880270447560276662763672997857215204341693944954880,5223722285304009354648541662514657376865023182483100894726895632315647474532352⟩⟩
  p := ⟨1,0,0⟩
  h := 2058
  L := ⟨-300,378,168,-147,-35,21,0,-5⟩
  j := 21286964605120704
  J := ⟨15410517000629184,-8475065012736,-1722379746528,-17605975968,-135581040,-566244,-1176,-1⟩
  l := 86436
  I := ⟨-2018388,-6824412,9408504,-1127868,-1558963,200508,277095,-121711⟩

set_option maxHeartbeats 8000000 in
theorem record10_ok : record10.Checked :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem record10_registered : record10.Registered 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    norm_num [Entry.form, Form4.val, Octic.Pull.fi, Quartic, record10] <;> ring
  all_goals decide +kernel

theorem record10_scale_anchor : record10.scale record10.anchor ≠ (0 : ℚ) := by
  decide +kernel

end FctCubeSeven.KleinTensor

end
