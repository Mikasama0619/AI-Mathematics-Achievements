import Conjectures.Goldbach.FctCube7.ReductionDescent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Conjectures.Goldbach.FctCube7.Pack0026
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.Goldbach.FctCube7.KleinMore8
import Conjectures.Goldbach.FctCube7.Pack0014

section

/-!
Derive the local trace and small-neighborhood laws directly from
the array of values of a degree-zero geometric divisor.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Cyclic Cyclic.Family Cyclic.Special TripleTrace Octic Octic.Flex Matrix KleinDiv.Fibre
open FctCubeSeven.Cyclic.Norm (traceHom trace_diff rootOf root_spec rot)
open C5.Formal (Near t w)
open scoped Classical

variable {M : Type} [NormedField M] [CharZero M] [IsAlgClosed M]
  {z : M} {x : Fin 3 → M} {j : M}

omit [IsAlgClosed M] in
private theorem at_axis (v : Fin 3 → M) (hv : Clean v) (hd : v 0*v 1*v 2=0) :
    value v=0 := by rw [value_eq hv,image_infty hv hd]

theorem trace_eq_chart (hz : IsPrimitiveRoot z 7) (P : (E M).Point) :
    Axis.traceSum z (rootOf P) = traceHom hz [.d] P := by
  obtain ⟨hv,hn,he⟩ := root_spec P
  let e : Fin 3 → M := ![1,0,0]
  have hh : Clean e := by simp [Clean,klein,e]
  have hh' : e≠0 := by intro h; exact one_ne_zero (congrFun h 0)
  have h := trace_diff hz [.d] hv hn hh hh'
  have hM : mat z [.d]=diagonalM z := by
    rw [mat,mat,gen,Matrix.mul_one,show (1:ZMod 7).val=1 by decide,pow_one]
  rw [he,at_axis e hh (by simp [e]),sub_zero,hM] at h
  have ho (v : Fin 3 → M) (hf : Clean v) (hd : v 0*v 1*v 2=0) :
      value (diagonalM z *ᵥ v)=0 := by
    refine at_axis _ (Axis.diagonal_clean hf hz.pow_eq_one) ?_
    rw [diagonal_vec]
    change (z*v 0)*(z^4*v 1)*(z^2*v 2)=0
    rw [show z*v 0*(z^4*v 1)*(z^2*v 2)=z^7*(v 0*v 1*v 2) by ring,hd,mul_zero]
  have hr (v : Fin 3 → M) : cycleM M *ᵥ v=rot v := by rw [cycle_vec];rfl
  rw [ho e hh (by simp [e]),ho (rot e) (by simp [Clean,klein,e,rot]) (by simp [e,rot]),
    ho (rot (rot e)) (by simp [Clean,klein,e,rot]) (by simp [e,rot]),zero_add,zero_add,sub_zero] at h
  rw [h,Axis.traceSum,hr,hr]
  rfl

variable {L : Type} [NormedField L] [CharZero L]
  {φ : L →+* M} {f : (E L).Point →+ (E M).Point}

structure TransferChart (φ : L →+* M) (f : (E L).Point →+ (E M).Point) : Prop where
  coords : ∀ a b, ∀ p : (E L).Nonsingular a b,
    ∃ q : (E M).Nonsingular (φ a) (φ b), f (.some _ _ p)=.some _ _ q
  norm : ∀ a, ‖φ a‖=‖a‖

omit [IsAlgClosed M] in
theorem TransferChart.params (h : TransferChart φ f) (P : (E L).Point) :
    t (f P)=φ (t P) ∧ w (f P)=φ (w P) ∧ (f P=0 ↔ P=0) := by
  cases P with
  | zero =>
    change t (f 0)=φ 0 ∧ w (f 0)=φ 0 ∧ (f 0=0 ↔ _)
    rw [map_zero,map_zero]
    exact ⟨rfl,rfl,iff_of_true rfl rfl⟩
  | some a b p =>
    obtain ⟨q,hq⟩ := h.coords a b p
    rw [hq]
    refine ⟨?_,?_,iff_of_false (fun e => by cases e) (fun e => by cases e)⟩
    · change -φ a/φ b=φ (-a/b)
      rw [map_div₀,map_neg]
    · change -1/φ b=φ (-1/b)
      rw [map_div₀,map_neg,map_one]

omit [IsAlgClosed M] in
theorem TransferChart.near (h : TransferChart φ f) (P : (E L).Point) (s : ℝ) :
    Near s (f P) ↔ Near s P := by
  obtain ⟨ht,hw,hp⟩ := h.params P
  unfold C5.Formal.Near
  erw [ht,hw,hp,h.norm,h.norm,map_ne_zero_iff φ φ.injective]
  exact Iff.rfl

theorem TransferChart.lift (h : TransferChart φ f) (hz : IsPrimitiveRoot z 7)
    {P Q : (E L).Point} (he : f Q=traceHom hz [.d] (f P)) :
    Lift φ z P Q := by
  obtain ⟨hv,_,hp⟩ := root_spec (f P)
  refine ⟨_,hv,fun s hs => ?_,?_,?_⟩
  · rw [hp]; exact (h.near P s).mpr hs
  · rw [hp];exact (h.params P).1
  · rw [trace_eq_chart hz,←he];exact (h.params Q).1

variable {G : Type} [AddCommGroup G] {F : G →+ (Idx → Idx → (E L).Point)}

def Represented (F : G →+ (Idx → Idx → (E L).Point))
    (f : (E L).Point →+ (E M).Point) (z : M) :=
  ∀ g, effective z (fun i l => f (F g i l))

omit [IsAlgClosed M] [CharZero L] in
theorem Represented.basic (hr : Represented F f z) (hh : Function.Injective f)
    (hz : IsPrimitiveRoot z 7) (hx : Above x j) :
    (∀ g i, F g i i=0) ∧ (∀ g i l, F g i l= - F g l i) := by
  constructor
  · intro g i
    obtain ⟨D,_,_,he⟩ := hr g
    apply hh
    rw [map_zero]
    exact (congrFun (congrFun he i) i).symm.trans (periods_diag i)
  · intro g i l
    obtain ⟨D,hd,hw,he⟩ := hr g
    apply hh
    rw [map_neg]
    have h := periods_flip hz hx D hd hw i l
    rw [he] at h
    exact h

variable [NormedAlgebra ℚ_[2] L]

theorem Represented.law (hr : Represented F f z) (hh : Function.Injective f)
    (ht : TransferChart φ f) (hz : IsPrimitiveRoot z 7) (hx : Above x j)
    (ha : ∀ (σ : L ≃ₐ[ℚ_[2]] L) i l, ∃ k q, ∀ g, σ (t (F g k q)) = t (F g i l)) :
    GeometricLaw F φ z := by
  obtain ⟨hd,hs⟩ := hr.basic hh hz hx
  refine ⟨hd,hs,ha,?_⟩
  intro g i u
  obtain ⟨D,hD,hw,hE⟩ := hr g
  apply ht.lift hz
  erw [map_add f,map_add f]
  have h := row_trace hz hx D hD hw i u
  rw [hE] at h
  exact h

open Wheel

def spoke (i : Fin 8) : Idx := if i=7 then none else some (i.val:ZMod 7)

def oriented (s : Word) : Fin 8 ≃ Idx :=
  Equiv.ofBijective (fun i => act s (spoke i))
    ⟨(act_injective s).comp (show Function.Injective spoke by
       have hh : ∀ i l, spoke i=spoke l → i=l := by decide +kernel
       exact fun _ _ => hh _ _),
     fun q => by
       have hu : ∀ v, ∃ i, spoke i=v := by decide +kernel
       obtain ⟨i,hi⟩ := hu (act (undo s) q)
       exact ⟨i,by dsimp only;rw [hi,undo_right]⟩⟩

private def coord (i : Fin 8) := act (undo (Family.code (some 0) (some 4))) (spoke i)

private theorem hturn : ∀ i : Fin 8, twice (coord i)=coord (H i) := by decide +kernel

private def anchor (s : Word) := Family.code (some 0) (some 4) ++ s
private theorem anchor_coord (s : Word) (i : Fin 8) :
    act (anchor s) (coord i)=oriented s i := by
  rw [anchor,cat,coord,undo_right]
  rfl

private theorem anchor_head (s : Word) :
    act (anchor s) none=oriented s 0 ∧ act (anchor s) (some 0)=oriented s 4 := by
  rw [anchor,cat,cat]
  have hh := Family.index (some 0) (some 4) (by decide)
  rw [hh.1,hh.2]
  exact ⟨rfl,rfl⟩

theorem at_wheel (hz : IsPrimitiveRoot z 7) (hx : Above x j)
    (D : Divisor M) (hd : valid D) (hw : weight D=0)
    (s : Word) (i l : Fin 8) (hi : i≠l) :
    wheelSum (periods z D) (oriented s) i l =
      traceHom hz (Family.code (coord i) (coord l)) (periods z D (oriented s 0) (oriented s 4)) := by
  have hv : coord i ≠ coord l := by
    intro h
    have he := congrArg (act (anchor s)) h
    rw [anchor_coord,anchor_coord] at he
    exact hi ((oriented s).injective he)
  let a := Family.code (coord i) (coord l)
  obtain ⟨ha,hb⟩ := Family.index (coord i) (coord l) hv
  change act a none=coord i at ha
  change act a (some 0)=coord l at hb
  have he := periods_trace hz hx D hd hw a (anchor s)
  simp only [takeWord,cat,ha,hb,act,nextLabel,hturn,anchor_coord] at he
  rw [(anchor_head s).1,(anchor_head s).2] at he
  exact he

variable [IsUltrametricDist M]

theorem Represented.wheel (hr : Represented F f z) (hh : Function.Injective f)
    (ht : TransferChart φ f) (hz : IsPrimitiveRoot z 7) (hx : Above x j)
    (s : Word) (ha : ∀ a i l g r, Near r (F g (oriented s i) (oriented s l)) →
      Near r (F g (oriented s (Wheel.D a i)) (oriented s (Wheel.D a l)))) :
    WheelLaw F (oriented s) := by
  obtain ⟨hd,hs⟩ := hr.basic hh hz hx
  refine ⟨hd,hs,ha,?_⟩
  intro i l r hr₁ hr₂
  by_cases hi : i=l
  · subst l
    refine ⟨1/4,by norm_num,le_rfl,fun g _ => ?_⟩
    erw [wheelSum,hd,hd,hd,zero_add]
    exact C5.Formal.origin hr₁.le
  have h₂ : ‖(2:M)‖=1/2 := by rw [←map_ofNat φ 2,ht.norm,C5.Formal.norm_two]
  let a := Family.code (coord i) (coord l)
  obtain ⟨δ,hδ,hδ',hh'⟩ := ChartLimit.trace_small h₂ hz a hr₁ hr₂
  refine ⟨δ,hδ,hδ',?_⟩
  intro g hnear
  obtain ⟨D,hD,hw,hE⟩ := hr g
  apply (ht.near _ r).mp
  have he := at_wheel hz hx D hD hw s i l hi
  rw [hE] at he
  have hn := hh' _ ((ht.near _ δ).mpr hnear)
  erw [wheelSum,map_add f,map_add f]
  change Near r (wheelSum (fun q t => f (F g q t)) (oriented s) i l)
  rw [he]
  exact hn

end FctCubeSeven.KleinTangent

/-!
The three-term correspondence on the elliptic quotients.
Each entry factors through just one coordinate of the input.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Family Cyclic.Special TripleTrace Octic Octic.Flex Matrix KleinDiv.Fibre
open FctCubeSeven.Cyclic.Norm (traceHom trace_diff rootOf root_spec rot Vec word_transport)
open scoped Classical
variable {k : Type} [Field k] [CharZero k] {z j : k} {v : Vec k}

def spun (X : Period k) (a : Word) : Period k :=
  fun i l => X (act a i) (act a l)

def wheel (X : Period k) (a b : Word) : Period k :=
  spun X (a++b)+spun X (a++(.h::b))+spun X (a++(.h::.h::b))

private theorem spins (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    {P : Vec k} (hp : Clean P) (a : Word) :
    spun (projection z P) a=projection z (mat z a *ᵥ P) := by
  funext i l
  by_cases hi : i=l
  · subst l
    simp [spun,projection]
  obtain ⟨h1,h2⟩ := Family.index i l hi
  have h := recorded hz hv hp (code i l++a)
  rw [cat,cat,h1,h2,mat_append,←mulVec_mulVec] at h
  rw [spun]
  change projection z P _ _=_
  rw [h]
  simp only [projection,ite_eq_right hi]

theorem three (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    {D : Divisor k} (hd : valid D) :
    pos (wheel (periods z D))-neg (wheel (periods z D))=(3:ℕ) • periods z D := by
  have h : ∀ a b, serial a=serial b → spun (periods z D) a=spun (periods z D) b := by
    intro a b hab
    obtain ⟨d,hd',he⟩ := mat_eq hz hv a b hab
    funext i l
    apply total_eq D
    intro p hp
    have hh := hd p hp
    change spun (projection z p.1) a i l = spun (projection z p.1) b i l
    rw [spins hz hv hh.1,spins hz hv hh.1,he,smul_mulVec]
    simp only [projection,mulVec_smul,value_invariant d hd']
  have he := count _ h
  have hw : threefold (spun (periods z D))=wheel (periods z D) := by
    funext a b
    simp only [threefold,wheel,List.append_assoc,List.cons_append,List.nil_append]
    congr 1
    funext i l
    simp only [spun,cat,act,nextLabel,Function.comp_apply]
  rw [hw] at he
  exact he

variable [IsAlgClosed k]

def arm (hz : IsPrimitiveRoot z 7) (a : Word) (P : (E k).Point) : Period k :=
  fun i l => if i=l then 0 else traceHom hz (code i l++a) P

theorem wheel_arm (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    {D : Divisor k} (hd : valid D) (hw : weight D=0) (a b : Word) :
    wheel (periods z D) a b = arm hz a (takeWord z D b) := by
  funext i l
  by_cases hi : i=l
  · subst l
    simp [wheel,spun,periods_diag,arm]
  obtain ⟨h1,h2⟩ := Family.index i l hi
  have h := periods_trace hz hv D hd hw (code i l++a) b
  simp only [takeWord,cat,h1,h2] at h
  simpa only [wheel,arm,ite_eq_right hi,Pi.add_apply,spun,cat,takeWord] using h

omit [IsAlgClosed k] in
private theorem valid_cloud (hz : IsPrimitiveRoot z 7)
    {P : Vec k} (hp : Clean P) (hn : P≠0) (a : Word) :
    valid (cloud z a P) := by
  have h (b : Word) := (word_transport (RingHom.id k) hz b)
  have hh (b : Word) : Clean (mat z b *ᵥ P) ∧ mat z b *ᵥ P≠0 :=
    ⟨(h b).target _ hp,(h b).target_ne hn⟩
  have h₁ := hh (a++[.h])
  have h₂ := hh (a++[.k])
  simp only [mat_append,mat,gen,mul_one,←mulVec_mulVec,cycle_vec] at h₁ h₂
  intro p hmem
  simp only [cloud,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl
  · exact hh _
  · exact h₁
  · exact h₂

theorem arm_effective (hz : IsPrimitiveRoot z 7) (a : Word) (P : (E k).Point) :
    effective z (arm hz a P) := by
  obtain ⟨hP,hP',eP⟩ := root_spec P
  obtain ⟨hO,hO',eO⟩ := root_spec (0 : (E k).Point)
  refine ⟨minus (cloud z a (rootOf P)) (cloud z a (rootOf 0)),
    all_minus (F:=fun u : Vec k => Clean u ∧ u≠0)
      (valid_cloud hz hP hP' a) (valid_cloud hz hO hO' a),?_,?_⟩
  · rw [weight_minus,cloud_weight,cloud_weight,sub_self]
  rw [periods_minus]
  funext i l
  by_cases hi : i=l
  · subst l
    simp only [Pi.sub_apply,periods_diag,sub_self,arm,ite_true]
  have ht := trace_diff hz (code i l ++ a) hP hP' hO hO'
  rw [eP,eO,sub_zero] at ht
  rw [cloud_periods,cloud_periods]
  simp only [Pi.sub_apply,arm,ite_eq_right hi,ht,mat_append,←mulVec_mulVec,Pi.add_apply,projection]

end FctCubeSeven.KleinTangent.Deep

/-!
Halving in a small neighborhood of the identity over the algebraic
closure. The large root is obtained by the coefficient of degree three
in the duplication polynomial; no completeness is needed.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open WeierstrassCurve WeierstrassCurve.Affine C5.Formal
open scoped Classical

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {r : ℝ} {x y : L}

private theorem rad (hr : 0 < r) (hr' : r ≤ 1/4) : 1 ≤ 1/r^2 := by
  rw [le_div_iff₀ (by positivity),one_mul]
  nlinarith

private theorem outside (hr : 0 < r) (hr' : r ≤ 1/4)
    {p : (E L).Nonsingular x y} (h : ¬Near r (.some x y p)) : ‖x‖ ≤ 1/r^2 := by
  by_contra! hx
  have h₁ := (rad hr hr').trans_lt hx
  have hx₀ : 0 < ‖x‖ := lt_trans zero_lt_one h₁
  have hu : ‖x‖^3 ≤ ‖y‖^2 := by
    have hx' : ‖x^3‖ ≤ max (‖y‖^2) ‖x‖ := by
      have hh : x^3 = y^2-((-35:L)*x+(-98:L)) := by linear_combination -eqn p.1
      rw [hh]
      exact diff (by rw [norm_pow]; exact le_max_left _ _)
        ((sum (times scalarB le_rfl) (scalarC.trans h₁.le)).trans (le_max_right _ _))
    rw [norm_pow] at hx'
    have hl : ‖x‖ < ‖x‖^3 := by simpa using pow_lt_pow_right₀ h₁ (show 1<3 by decide)
    exact (le_max_iff.mp hx').resolve_right hl.not_ge
  have he : ‖x‖ < r * ‖y‖ := by
    apply (pow_lt_pow_iff_left₀ hx₀.le (mul_nonneg hr.le (norm_nonneg _))
      (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow]
    calc
      _ < ‖x‖^2 * (‖x‖*r^2) :=
        lt_mul_of_one_lt_right (by positivity) ((div_lt_iff₀ (by positivity)).mp hx)
      _ = r^2 * ‖x‖^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hy : y ≠ 0 := by intro hz;rw [hz,norm_zero,mul_zero] at he; exact hx₀.not_ge he.le
  apply h
  refine ⟨Or.inr (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy),?_,?_⟩
  · change ‖-x/y‖ ≤ r
    rw [norm_div,norm_neg]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr he.le
  · change ‖-1/y‖ ≤ r
    rw [norm_div,norm_neg,norm_one]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr (h₁.trans he).le



open Polynomial
variable {k : Type} [NormedField k] [IsUltrametricDist k]

private theorem large_entry (s : Multiset k) (hr : 0≤r) (hs : r<‖s.sum‖) :
    ∃ x ∈ s, r<‖x‖ := by
  by_contra! h
  apply hs.not_ge
  clear hs
  induction s using Multiset.induction_on with
  | empty => simpa using hr
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact C5.Formal.sum (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

variable [CharZero k] [IsAlgClosed k]

private theorem large_half (a : k) (hr : 0≤r) (ha : r < ‖4*a‖) :
    ∃ x y : k, (Cyclic.E k).Nonsingular x y ∧ y≠0 ∧ r < ‖x‖ ∧
      (((x-7)^2-112)/(2*y))^2=a-7 := by
  let p : k[X] := X^4-C (4*a)*X^3+C 70*X^2+C (784+140*a)*X+C (1225+392*a)
  have hd : p.natDegree=4 := by unfold p;compute_degree!
  have hm : p.Monic := by
    rw [Monic,leadingCoeff,hd]
    simp only [p,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_mul_X,coeff_C]
    norm_num
  have hn : p.nextCoeff= -(4*a) := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0<p.natDegree),hd]
    simp only [p,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_mul_X,coeff_C]
    norm_num
  have he : p.roots.sum=4*a := by
    rw [(IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hm] at hn
    exact neg_injective hn
  obtain ⟨x,hx,hb⟩ := large_entry p.roots hr (he.symm ▸ ha)
  have hh := (Polynomial.mem_roots hm.ne_zero).mp hx
  have hq : ((x-7)^2-112)^2-4*(x^3-35*x-98)*(a-7)=0 := by
    simp only [IsRoot,p,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C] at hh
    linear_combination hh
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-35*x-98) (by decide : 0<(2:ℕ))
  have hn : y≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hy
    rw [←hy,mul_zero,zero_mul,sub_zero,sq_eq_zero_iff] at hq
    have hh : x= -7/2 := by linear_combination (-hy - (x+14)*hq)/224
    rw [hh] at hq
    norm_num at hq
  have hΔ : (Cyclic.E k).Δ ≠ 0 := by norm_num [Cyclic.E,Δ,b₂,b₄,b₆,b₈]
  refine ⟨x,y,?_,hn,hb,?_⟩
  · apply (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    rw [equation_iff]
    dsimp only [Cyclic.E]
    linear_combination hy
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hn))]
  linear_combination hq - 4*(a-7)*hy


variable [NormedAlgebra ℚ_[2] k]
open Cyclic (torsionX radical_sq)

omit [IsAlgClosed k] in
private theorem enough {a b : k} {p : (Cyclic.E k).Nonsingular a b}
    (hr : 0<r) (hr' : r≤1/4)
    (hp : Near (r/4) (.some _ _ p)) : 1/r^2 < ‖4*a‖ := by
  let P := Point.some _ _ p
  have hr'' : r/4≤1/4 := by linarith
  have ht : 0<‖t P‖ := norm_pos_iff.mpr (hp.t_nonzero hr'' (fun h => by cases h))
  have he : t P=a*w P := by change -a/b=a*(-1/b);ring
  have hh : ‖t P‖=‖a‖*‖t P‖^3 := by
    calc
      _ = ‖a*w P‖ := congrArg norm he
      _ = _ := by erw [norm_mul,hp.norm_w hr''];rfl
  have hx : 1=‖a‖*‖t P‖^2 := by
    apply mul_right_cancel₀ ht.ne'
    rw [one_mul]
    exact hh.trans (by ring)
  have h4 : ‖(4:k)‖=1/4 := by
    rw [show (4:k)=2^2 by norm_num,norm_pow,norm_two];norm_num
  rw [norm_mul,h4,div_lt_iff₀ (by positivity),hx]
  have ha := norm_nonneg a
  have hh' : 0<‖a‖ := lt_of_le_of_ne ha (fun h => by rw [←h,zero_mul] at hx;exact one_ne_zero hx)
  have hu : ‖t P‖≤r/4 := hp.2.1
  have hq : 4*‖t P‖^2 < r^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hq hh']

theorem near_half (hr : 0<r) (hr' : r≤1/4) (P : (Cyclic.E k).Point)
    (hp : Near (r/4) P) : ∃ Q : (Cyclic.E k).Point, (2:ℕ) • Q=P ∧ Near r Q := by
  cases P with
  | zero => exact ⟨0,smul_zero _,origin hr.le⟩
  | some a b p =>
    obtain ⟨x,y,q,hy,hx,he⟩ := large_half a (by positivity) (enough hr hr' hp)
    let Q := Point.some _ _ q
    have hn : y≠(Cyclic.E k).negY x y := by
      intro h
      dsimp only [Cyclic.E,negY] at h
      exact hy (by linear_combination h/2)
    have ht : torsionX ((2:ℕ)•Q)=a-7 := (radical_sq Q).symm.trans he
    have hsame : ((2:ℕ)•Q).xRep=(Point.some _ _ p).xRep := by
      dsimp only [Q] at ht ⊢
      rw [two_smul,Point.add_self_of_Y_ne hn] at ht ⊢
      rw [torsionX] at ht
      have h := congrArg (· + 7) ht
      simp only [sub_add_cancel] at h
      exact congrArg (fun t:k => ![t,1]) h
    have hq : Near r Q := Classical.byContradiction fun h => hx.not_ge (outside hr hr' h)
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hsame with h|h
    · exact ⟨Q,h,hq⟩
    exact ⟨-Q,by rw [smul_neg,h,neg_neg],hq.neg⟩

end FctCubeSeven.KleinTangent.Deep

/-!
Small representatives. Divisibility by two on the geometric group
preserves the formal neighborhood by choosing small halves separately
and recombining the nineteen trace terms.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Family Cyclic.Special TripleTrace Octic Octic.Flex Matrix KleinDiv.Fibre
open FctCubeSeven.Cyclic.Norm (traceHom)
open C5.Formal (Near t)
open scoped Classical

variable {k : Type} [NormedField k] [CharZero k] [IsUltrametricDist k] [IsAlgClosed k]
  [NormedAlgebra ℚ_[2] k] {z j : k} {v : Fin 3 → k}
  {X Y : Period k} {r s : ℝ}

def Tiny (r : ℝ) (X : Period k) := ∀ i l, Near r (X i l)

def Half (z : k) (X : Period k) : Prop :=
  ∃ Y : Period k, effective z Y ∧ Tiny (1/4) Y ∧ (2:ℕ) • Y=X

def OpenHalf (z : k) (u : Period k → Period k) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∀ X, effective z X → Tiny r X → Half z (u X)

variable {u u' : Period k → Period k}

omit [CharZero k] [IsUltrametricDist k] [IsAlgClosed k] [NormedAlgebra ℚ_[2] k] in
theorem Tiny.grow (h : Tiny r X) (hrs : r≤s) : Tiny s X :=
  fun i l => (h i l).increase hrs

omit [IsAlgClosed k] [NormedAlgebra ℚ_[2] k] in
theorem Half.add (h : Half z X) (h' : Half z Y) : Half z (X+Y) := by
  obtain ⟨V,hv,ht,rfl⟩ := h
  obtain ⟨V',hv',ht',rfl⟩ := h'
  exact ⟨V+V',hv.add hv',fun i l =>
    (C5.Formal.Near.plus (by norm_num) le_rfl (ht i l) (ht' i l)).1,smul_add _ _ _⟩

omit [IsAlgClosed k] [NormedAlgebra ℚ_[2] k] in
theorem Half.sub (h : Half z X) (h' : Half z Y) : Half z (X-Y) := by
  obtain ⟨V,hv,ht,rfl⟩ := h
  obtain ⟨V',hv',ht',rfl⟩ := h'
  exact ⟨V-V',hv.sub hv',fun i l =>
    C5.Formal.Near.sub (by norm_num) le_rfl (ht i l) (ht' i l),smul_sub _ _ _⟩

omit [IsAlgClosed k] [NormedAlgebra ℚ_[2] k] in
theorem OpenHalf.add (h : OpenHalf z u) (h' : OpenHalf z u') :
    OpenHalf z (fun X => u X+u' X) := by
  obtain ⟨r,hr,ht⟩ := h
  obtain ⟨s,hs,ht'⟩ := h'
  exact ⟨min r s,lt_min hr hs,fun X hX hx =>
    (ht X hX (hx.grow (min_le_left _ _))).add (ht' X hX (hx.grow (min_le_right _ _)))⟩

omit [IsAlgClosed k] [NormedAlgebra ℚ_[2] k] in
theorem OpenHalf.sub (h : OpenHalf z u) (h' : OpenHalf z u') :
    OpenHalf z (fun X => u X-u' X) := by
  obtain ⟨r,hr,ht⟩ := h
  obtain ⟨s,hs,ht'⟩ := h'
  exact ⟨min r s,lt_min hr hs,fun X hX hx =>
    (ht X hX (hx.grow (min_le_left _ _))).sub (ht' X hX (hx.grow (min_le_right _ _)))⟩

private theorem threshold (hz : IsPrimitiveRoot z 7) (a : Word) :
    ∃ r : ℝ, 0<r ∧ r≤1/4 ∧ ∀ P, Near r P → Tiny (1/4) (arm hz a P) := by
  choose δ hd hb ht using fun p : Idx × Idx =>
    ChartLimit.trace_small C5.Formal.norm_two hz (code p.1 p.2++a) (by norm_num : (0:ℝ)<1/4)
      le_rfl
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ p,hd p,hb p,?_⟩
  intro P hP i l
  by_cases hi : i=l
  · simp only [arm,ite_eq_left hi];exact C5.Formal.origin (by norm_num)
  simp only [arm,ite_eq_right hi]
  exact ht (i,l) P (hP.increase (hp (i,l) (Finset.mem_univ _)))

theorem small_arm (hz : IsPrimitiveRoot z 7) (hv : Above v j) (a b : Word) :
    OpenHalf z (fun X => wheel X a b) := by
  obtain ⟨r,hr,hr',hh⟩ := threshold hz a
  refine ⟨r/4,by positivity,?_⟩
  intro X hX hx
  obtain ⟨D,hD,hw,rfl⟩ := hX
  obtain ⟨Q,hq,hn⟩ := near_half hr hr' (takeWord z D b) (hx _ _)
  refine ⟨arm hz a Q,arm_effective hz a Q,hh Q hn,?_⟩
  change (2:ℕ) • arm hz a Q=wheel (periods z D) a b
  rw [wheel_arm hz hv hD hw,←hq]
  funext i l
  by_cases hi : i=l
  · simp only [Pi.smul_apply,arm,ite_eq_left hi,smul_zero]
  simp only [Pi.smul_apply,arm,ite_eq_right hi,map_nsmul]

set_option maxHeartbeats 2000000 in
theorem threshold_three (hz : IsPrimitiveRoot z 7) (hv : Above v j) :
    OpenHalf z (fun X => pos (wheel X)-neg (wheel X)) := by
  apply OpenHalf.sub
  · unfold TripleTrace.pos
    repeat' first | exact small_arm hz hv _ _ | apply OpenHalf.add
  unfold TripleTrace.neg
  repeat' first | exact small_arm hz hv _ _ | apply OpenHalf.add

theorem halving (hz : IsPrimitiveRoot z 7) (hv : Above v j) :
    OpenHalf z id := by
  obtain ⟨r,hr,hh⟩ := threshold_three hz hv
  refine ⟨min (1/4) r,lt_min (by norm_num) hr,?_⟩
  intro X he ht
  obtain ⟨Y,hy,hY,hm⟩ := hh X he (ht.grow (min_le_right _ _))
  have hp : (2:ℕ) • Y=(3:ℕ) • X := by
    obtain ⟨D,hD,_,rfl⟩ := he
    exact hm.trans (three hz hv hD)
  refine ⟨Y-X,hy.sub he,fun i l => C5.Formal.Near.sub (by norm_num) le_rfl (hY i l)
    (ht.grow (min_le_left _ _) i l),?_⟩
  rw [smul_sub,hp,show 3=Nat.succ 2 by rfl,succ_nsmul,add_sub_cancel_left]
  rfl

end FctCubeSeven.KleinTangent.Deep

/-!
A fixed small half is unique. In particular the homomorphism
to the quotient by doubles kills a neighborhood of zero.
-/

noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Special TripleTrace Octic Octic.Flex Matrix KleinDiv.Fibre
open C5.Formal (Near)
open scoped Classical
variable {k : Type} [NormedField k] [CharZero k] [IsUltrametricDist k] [IsAlgClosed k]
  [NormedAlgebra ℚ_[2] k] {z j : k} {v : Fin 3 → k}

omit [IsAlgClosed k] [CharZero k] in
theorem unique {P Q : (E k).Point} (hp : Near (1/4) P) (hq : Near (1/4) Q)
    (he : (2:ℕ) • P = (2:ℕ) • Q) : P=Q := by
  have h := C5.Formal.Near.sub (by norm_num) le_rfl hp hq
  have ht := h.twice (by norm_num) le_rfl
  have hn : (2:ℕ) • (P-Q)=0 := by rw [smul_sub,he,sub_self]
  apply sub_eq_zero.mp
  by_contra hh
  have hb := norm_pos_iff.mpr (h.t_nonzero le_rfl hh)
  erw [hn] at ht
  change ‖(0:k)‖=‖C5.Formal.t (P-Q)‖/2 at ht
  rw [norm_zero] at ht
  exact (div_pos hb (show (0:ℝ)<2 by norm_num)).ne ht

variable {Γ : Type} (ρ : Γ → Gal(k/ℚ)) (o : Γ → Idx → Idx)

theorem fixed_half (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    (hn : ∀ σ a, ‖ρ σ a‖=‖a‖) :
    ∃ δ : ℝ, 0<δ ∧ ∀ X, effective z X → Tiny δ X →
      (∀ σ i l, Seven.action (ρ σ) (X i l)=X (o σ i) (o σ l)) →
      ∃ Y, effective z Y ∧ Tiny (1/4) Y ∧ (∀ σ i l, Seven.action (ρ σ) (Y i l)=Y (o σ i) (o σ l)) ∧
        (2:ℕ) • Y=X := by
  obtain ⟨δ,hd,hh⟩ := halving hz hv
  refine ⟨δ,hd,?_⟩
  intro X he ht hx
  obtain ⟨Y,hy,hY,ha⟩ := hh X he ht
  change (2:ℕ) • Y=X at ha
  refine ⟨Y,hy,hY,?_,ha⟩
  intro σ i l
  have hc : TransferChart (ρ σ).toRingEquiv.toRingHom (Seven.action (ρ σ)) :=
    ⟨fun _ _ p => Seven.on_some _ p,hn σ⟩
  apply unique ((hc.near _ _).mpr (hY i l)) (hY _ _)
  rw [←map_nsmul]
  have hm (a b) : (2:ℕ) • Y a b=X a b := congrFun (congrFun ha a) b
  rw [hm,hm,hx]

variable {L : Type} [NormedField L] [CharZero L]
    {G A : Type} [AddCommGroup G] [AddCommGroup A]
    {F : G →+ Period L} {f : (E L).Point →+ (E k).Point} {φ : L →+* k}

def Fixed (ρ : Γ → Gal(k/ℚ)) (o : Γ → Idx → Idx) (X : Period k) :=
  ∀ σ i l, Seven.action (ρ σ) (X i l)=X (o σ i) (o σ l)

def liftArray (f : (E L).Point →+ (E k).Point) (x : Period L) : Period k :=
  fun i l => f (x i l)

theorem small_kernel (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    (hn : ∀ σ a, ‖ρ σ a‖=‖a‖)
    (ht : TransferChart φ f) (hf : Function.Injective f) (hi : Function.Injective F)
    (he : ∀ g, effective z (liftArray f (F g))) (ha : ∀ g, Fixed ρ o (liftArray f (F g)))
    (hl : ∀ Y, effective z Y → Fixed ρ o Y → ∃ x, liftArray f (F x)=Y)
    (q : G →+ A) (h₂ : ∀ a : A, a+a=0) : SmallKernel F q := by
  obtain ⟨δ,hd,hh⟩ := fixed_half ρ o hz hv hn
  refine ⟨δ,hd,?_⟩
  intro g hg
  have h : Tiny δ (liftArray f (F g)) := fun i l => (ht.near _ _).mpr (hg i l)
  obtain ⟨Y,hy,_,hY,hm⟩ := hh _ (he g) h (ha g)
  obtain ⟨x,rfl⟩ := hl Y hy hY
  have hx : (2:ℕ) • x=g := by
    apply hi
    rw [map_nsmul]
    funext i l
    apply hf
    rw [Pi.smul_apply,Pi.smul_apply,map_nsmul]
    exact congrFun (congrFun hm i) l
  rw [←hx,map_nsmul,two_nsmul,h₂]

end FctCubeSeven.KleinTangent.Deep

/-!
A transitive subgroup of the word group contains a conjugate of the
wheel. The point stabilizer has odd order by the oriented triple sign.
The wheel therefore fixes a coset of the transitive subgroup.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Cyclic Cyclic.Family TripleTrace Octic Octic.Flex Wheel
open scoped Classical

namespace WheelProof

private def words : Subgroup (Equiv.Perm Idx) where
  carrier := {p | ∃ s : Word, ∀ i, p i = act s i}
  one_mem' := ⟨[], fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨t++s, fun i => ?_⟩
    change x (y i) = _
    rw [hs,ht,cat]
  inv_mem' := by
    rintro x ⟨s,hs⟩
    refine ⟨undo s, fun i => ?_⟩
    apply x.injective
    change x (x.symm i) = x _
    rw [Equiv.apply_symm_apply,hs,undo_right]

private theorem reps (p : words) : ∃ s : Word, ∀ i, p.val i = act s i := p.property

private def permOf (s : Word) : words :=
  ⟨⟨act s, act (undo s), undo_left s, undo_right s⟩,s,fun _ => rfl⟩

private theorem every_spoke (j : Idx) : ∃ i, spoke i = j :=
  (oriented []).surjective j

private def wheelGroup : Subgroup words where
  carrier := {p | ∃ a : Fin 8, ∀ i, p.val (spoke i) = spoke (D a i)}
  one_mem' := by
    refine ⟨0, fun i => ?_⟩
    have hd : ∀ j, D 0 j=j := by decide +kernel
    rw [hd]
    rfl
  mul_mem' := by
    rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨D a b,fun i => ?_⟩
    have hd : ∀ x y j, D x (D y j)=D (D x y) j := by decide +kernel
    change p.val (q.val (spoke i)) = _
    rw [hb,ha,hd]
  inv_mem' := by
    rintro p ⟨a,ha⟩
    have hd : ∀ x j, D x (D (D (D x x) x) j)=j := by decide +kernel
    refine ⟨D (D a a) a,fun i => ?_⟩
    apply p.val.injective
    change p.val (p.val.symm (spoke i)) = p.val _
    rw [Equiv.apply_symm_apply,ha,hd]

private def wheelWord : Fin 8 → Word :=
  ![[],[.d,.k,.d,.s,.d,.k],[.d,.k,.s,.e],[.d,.d,.s,.e,.h],
    [.e,.e,.e,.s,.d],[.e,.k,.s,.e,.k],[.d,.k,.s,.e,.s],[.s]]

set_option maxHeartbeats 2000000 in
private theorem wheelWord_eq : ∀ a i, act (wheelWord a) (spoke i) = spoke (D a i) := by
  decide +kernel

private def wheelElt (a : Fin 8) : wheelGroup :=
  ⟨permOf (wheelWord a), a, wheelWord_eq a⟩

private theorem wheelElt_eq (a i : Fin 8) :
    (wheelElt a).val.val (spoke i) = spoke (D a i) := wheelWord_eq a i

private theorem isTwo : IsPGroup 2 wheelGroup := by
  have he : Function.Bijective wheelElt := by
    constructor
    · intro a b h
      have hx := congrArg (fun p : wheelGroup => p.val.val (spoke 0)) h
      change (wheelElt a).val.val (spoke 0) = (wheelElt b).val.val (spoke 0) at hx
      have hd : ∀ j, D j 0=j := by decide +kernel
      rw [wheelElt_eq,wheelElt_eq,hd,hd] at hx
      exact (oriented []).injective hx
    · intro p
      obtain ⟨a,ha⟩ : ∃ a, ∀ i, p.val.val (spoke i) = spoke (D a i) := p.property
      refine ⟨a,Subtype.ext (Subtype.ext (Equiv.ext fun j => ?_))⟩
      obtain ⟨i,rfl⟩ := every_spoke j
      exact (wheelElt_eq a i).trans (ha i).symm
  apply IsPGroup.of_card (n:=3)
  rw [← Nat.card_congr (Equiv.ofBijective wheelElt he), Nat.card_fin]
  rfl

private theorem stab_odd : ¬ 2 ∣ Nat.card (MulAction.stabilizer words (none : Idx)) := by
  intro h
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 h
  have h0 : g.val.val none = none := g.property
  have h2 : g*g=1 := by rw [←sq,←hg,pow_orderOf_eq_one]
  have h0' : g=1 := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun i => ?_))
    change g.val.val i=i
    by_cases hi : i=none
    · subst i; exact h0
    have hj : g.val.val i ≠ none := fun he => hi (g.val.val.injective (he.trans h0.symm))
    have h2i : g.val.val (g.val.val i)=i :=
      congrArg (fun p : MulAction.stabilizer words (none : Idx) => p.val.val i) h2
    obtain ⟨s,hs⟩ := reps g.val
    have ht := sign_word s none i (g.val.val i)
    rw [←hs,←hs,←hs,h0,h2i] at ht
    have hc : ∀ j k : Idx, j ≠ none → k ≠ none →
        tripleSign none j k = tripleSign none k j → j=k := by decide +kernel
    exact hc _ _ hj hi ht
  rw [h0',orderOf_one] at hg
  contradiction

private theorem orbit_card (V : Type) [Group V] [MulAction V Idx]
    (h : ∀ i : Idx, ∃ p : V, p • (none : Idx) = i) :
    Nat.card V = 8 * Nat.card (MulAction.stabilizer V (none : Idx)) := by
  have ho : MulAction.orbit V (none : Idx) = Set.univ := Set.eq_univ_of_forall h
  have ht := (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup V (none : Idx))).symm
  rw [Nat.card_prod,ho,Nat.card_univ] at ht
  have he : Nat.card Idx = 8 := by
    rw [← Nat.card_congr (oriented []), Nat.card_fin]
  rwa [he] at ht

private theorem odd_index (H : Subgroup words)
    (ht : ∀ i : Idx, ∃ p : H, p.val.val none = i) :
    ¬ 2 ∣ Nat.card (words ⧸ H) := by
  have hh := H.card_eq_card_quotient_mul_card_subgroup
  have hw : ∀ i : Idx, ∃ p : words, p.val none = i := by
    intro i
    obtain ⟨p,hp⟩ := ht i
    exact ⟨p.val,hp⟩
  rw [orbit_card words hw, orbit_card H ht, mul_left_comm (Nat.card (words ⧸ H))] at hh
  have hd := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hh
  intro h
  apply stab_odd
  rw [hd]
  exact dvd_mul_of_dvd_left h _

private theorem conjugate (H : Subgroup words)
    (ht : ∀ i : Idx, ∃ p : H, p.val.val none = i) :
    ∃ p : words, ∀ d : wheelGroup, p * d.val * p⁻¹ ∈ H := by
  obtain ⟨x,hx⟩ :=
    isTwo.nonempty_fixed_point_of_prime_not_dvd_card (words ⧸ H) (odd_index H ht)
  obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨p⁻¹,fun d => ?_⟩
  have hu : p⁻¹ * (d.val * p) ∈ H :=
    QuotientGroup.eq.mp ((MulAction.mem_fixedPoints.mp hx d).symm)
  rwa [inv_inv,mul_assoc]

end WheelProof
open WheelProof

theorem wheel_exists {Γ : Type} [Group Γ] (o : Γ →* Equiv.Perm Idx)
    (h0 : ∀ g, ∃ s : Word, ∀ i, o g i = act s i)
    (ht : ∀ i j : Idx, ∃ g, o g i=j) :
    ∃ s : Word, ∀ a : Fin 8, ∃ g, ∀ i, o g (oriented s i) = oriented s (D a i) := by
  let f := o.codRestrict words h0
  have ht' : ∀ i : Idx, ∃ p : f.range, p.val.val none = i := by
    intro i
    obtain ⟨g,hg⟩ := ht none i
    exact ⟨⟨f g,g,rfl⟩,hg⟩
  obtain ⟨p,hp⟩ := conjugate f.range ht'
  obtain ⟨s,hs⟩ := reps p
  refine ⟨s,fun a => ?_⟩
  obtain ⟨g,hg⟩ := hp (wheelElt a)
  refine ⟨g,fun i => ?_⟩
  have hc : f g * p = p * (wheelElt a).val := by rw [hg,mul_assoc,inv_mul_cancel,mul_one]
  have he : o g (p.val (spoke i)) = p.val ((wheelElt a).val.val (spoke i)) :=
    congrArg (fun t : words => t.val (spoke i)) hc
  rw [wheelElt_eq,hs,hs] at he
  exact he

end FctCubeSeven.KleinTangent

/-!
The quadratic period of a primitive seventh root is fixed by every
isometric automorphism at two. Thus the local action on the eight
labels consists of words in the three geometric permutations.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Cyclic Cyclic.Family Cyclic.Special TripleTrace Octic Octic.Flex
open scoped Classical

variable {k : Type} [NormedField k] [CharZero k] [IsUltrametricDist k]
    [NormedAlgebra ℚ_[2] k] {z : k} {σ : Gal(k/ℚ)}

theorem fix_period (h : ∀ a, ‖σ a‖=‖a‖) {u : k} (hu : u^2+u+2=0) : σ u=u := by
  have hv := congrArg σ hu
  simp only [map_add,map_pow,map_ofNat,map_zero] at hv
  by_contra hh
  have ht : σ u+u= -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
    linear_combination hv-hu
  have hp : σ u*u=2 := by linear_combination u*ht-hu
  have h₁ : 1 ≤ ‖u‖ := by
    have hs := IsUltrametricDist.norm_add_le_max (σ u) u
    rwa [ht,norm_neg,norm_one,h,max_self] at hs
  have ht' := congrArg norm hp
  rw [norm_mul,h,C5.Formal.norm_two] at ht'
  nlinarith

private theorem other_period (hz : IsPrimitiveRoot z 7) (h : ∀ a, ‖σ a‖=‖a‖)
    {n : ℕ} (hn : n=3 ∨ n=5 ∨ n=6) (hp : σ z=z^n) : False := by
  have ht := hz.pow_eq_one
  have hl := hz.ne_one (by decide : 1<7)
  have he := gauss_period ht hl
  have hs := fix_period h he
  rw [map_add,map_add,map_pow,map_pow,hp,←pow_mul,←pow_mul] at hs
  have hc (i : ℕ) : z^i=z^(i % 7) := by
    calc
      _ = z^(i % 7+7*(i/7)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,ht,one_pow,mul_one]
  have hg : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hl)
    linear_combination ht
  rw [hc (n*2),hc (n*4)] at hs
  let u := z+z^2+z^4
  have hu : 2*u+1=0 := by
    unfold u
    rcases hn with rfl|rfl|rfl <;> norm_num at hs <;> linear_combination hg-hs
  have hx : (7:k)=0 := by
    change u^2+u+2=0 at he
    linear_combination 4*he-(2*u+1)*hu
  exact (by norm_num : (7:k)≠0) hx

theorem local_word {e : (Fin 3 → k) → Fin 3 → k}
    (hz : IsPrimitiveRoot z 7) (s : Motion z σ e) (h : ∀ a, ‖σ a‖=‖a‖) :
    ∃ a : Word, ∀ i, s.label i=act a i := by
  have hh : s.r.val=1 ∨ s.r.val=2 ∨ s.r.val=4 := by
    have hm := s.r.val_lt
    have hn : s.r.val≠0 := (ZMod.val_ne_zero _).mpr s.hr
    by_contra hc
    exact other_period hz h (n:=s.r.val) (by omega) s.power
  have hb : ∀ r : ZMod 7, r.val=1 ∨ r.val=2 ∨ r.val=4 →
      ∃ a : Fin 3, ∀ i : Idx, Family.dilation r i=act (List.replicate a.val .h) i := by
    decide +kernel
  obtain ⟨a,ha⟩ := hb _ hh
  refine ⟨List.replicate a.val .h++s.word,fun i => ?_⟩
  rw [cat,←ha]
  rfl

end FctCubeSeven.KleinTangent

/-!
A finite Galois intermediate extension containing all coordinates
of the families fixed by the local twisted action.
-/
noncomputable section
local instance (priority := 2000) {K : Type} [Field K] [Algebra ℚ_[2] K]
    (L : IntermediateField ℚ_[2] K) : DecidableEq L :=
  fun _ _ => Classical.propDecidable _
namespace FctCubeSeven.KleinTangent.Deep
open IntermediateField Cyclic Cyclic.Special Cyclic.Seven Matrix Octic Octic.Flex
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[2] K]
    [IsAlgClosure ℚ_[2] K] {z j : K} {N : Pull.M K}

def localRestrict (σ : Gal(K/ℚ_[2])) : Gal(K/ℚ) := σ.restrictScalars ℚ

theorem restrict_norm (σ : Gal(K/ℚ_[2])) (a : K) : ‖localRestrict σ a‖=‖a‖ := by
  change ‖σ a‖=‖a‖
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[2],NormedAlgebra.norm_eq_spectralNorm ℚ_[2],
    spectralNorm,spectralNorm,minpoly.algEquiv_eq]

omit [CharZero K] in
theorem contain (z : K) (b : Idx → K) :
    ∃ L : IntermediateField ℚ_[2] K, FiniteDimensional ℚ_[2] L ∧ IsGalois ℚ_[2] L ∧
      z∈L ∧ ∀ i, b i∈L := by
  let S := insert z (Set.range b)
  let L := IntermediateField.adjoin ℚ_[2] S
  have : Finite S := (Set.finite_range b).insert z |>.to_subtype
  have : FiniteDimensional ℚ_[2] L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨normalClosure ℚ_[2] L K, normalClosure.is_finiteDimensional _ _ _,
    IsGalois.normalClosure _ _ _,?_⟩
  have h : S ⊆ normalClosure ℚ_[2] L K :=
    (IntermediateField.subset_adjoin _ _).trans (IntermediateField.le_normalClosure L)
  exact ⟨h (Set.mem_insert _ _),fun i => h (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

omit [NormedAlgebra ℚ_[2] K] [IsAlgClosure ℚ_[2] K] in
private theorem reflected {M : Type} [Field M] [CharZero M] (φ : M →ₐ[ℚ] K)
    (a b : M) : (E K).Nonsingular (φ a) (φ b) ↔ (E M).Nonsingular a b := by
  have h (F:Type) [Field F] [CharZero F] : (E ℚ).baseChange F=E F := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      E,map_zero,map_neg,map_ofNat]
  rw [←h M,←h K]
  exact (E ℚ).baseChange_nonsingular φ.injective a b

theorem local_point (M : IntermediateField ℚ_[2] K) (P : (E K).Point)
    (h : ∀ σ : Gal(K/ℚ_[2]), σ ∈ M.fixingSubgroup → action (localRestrict σ) P=P) :
    ∃ Q : (E M).Point, pointMap (M.val.restrictScalars ℚ) Q=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y p =>
    have hp (σ : Gal(K/ℚ_[2])) (hσ : σ ∈ M.fixingSubgroup) : σ x=x ∧ σ y=y := by
      obtain ⟨_,he⟩ := on_some (localRestrict σ) p
      have hs := h σ hσ
      rw [he,Point.some.injEq] at hs
      exact hs
    have hx : x∈M := by
      rw [←InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => (hp σ hσ).1
    have hy : y∈M := by
      rw [←InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => (hp σ hσ).2
    have hq := (reflected (M.val.restrictScalars ℚ) ⟨x,hx⟩ ⟨y,hy⟩).mp p
    obtain ⟨_,he⟩ := pointMap_some (M.val.restrictScalars ℚ) hq
    exact ⟨_,he⟩


variable {G : Type} [AddCommGroup G]

theorem local_inject (L : IntermediateField ℚ_[2] K) (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : ∀ σ, Motion z (localRestrict σ) (Passport.move N (localRestrict σ)))
    (F : G →+ Period K) (hF : Function.Injective F)
    (hL : ∀ i, atLabel z (N *ᵥ Pull.incl p) i∈L)
    (hf : ∀ x σ i l, action (localRestrict σ) (F x i l)=F x ((s σ).label i) ((s σ).label l)) :
    ∃ A : G →+ Period L, Function.Injective A ∧
        ∀ x, embedPeriod (L.val.restrictScalars ℚ) (A x)=F x := by
  let φ := L.val.restrictScalars ℚ
  have hl (σ : Gal(K/ℚ_[2])) (hσ : σ∈L.fixingSubgroup) (i) : (s σ).label i=i := by
    have ht := (s σ).labels hz (N *ᵥ Pull.incl p) i
    rw [Passport.move_anchor _ hN] at ht
    apply hv.label_inj hz
    exact ht.symm.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ (hL i))
  have h (x : G) : ∃ Y, embedPeriod φ Y=F x := by
    have h₁ (i l : Idx) : ∃ P, pointMap φ P=F x i l := by
      apply local_point
      intro σ hσ
      rw [hf,hl σ hσ,hl σ hσ]
    choose f he using h₁
    exact ⟨f,funext fun i => funext fun l => he i l⟩
  choose f he using h
  let A : G →+ Period L := {
    toFun := f
    map_zero' := by
      apply embedPeriod_injective φ
      rw [he,map_zero,map_zero]
    map_add' := by
      intro x y
      apply embedPeriod_injective φ
      exact (he (x+y)).trans ((map_add F x y).trans ((((embedPeriod φ).map_add' (f x) (f y)).trans (congrArg₂ (·+·) (he x) (he y))).symm)) }
  refine ⟨A,?_,he⟩
  intro a b hab
  apply hF
  exact (he a).symm.trans ((congrArg (embedPeriod φ) hab).trans (he b))
end FctCubeSeven.KleinTangent.Deep

/-!
The eight labels at the marked point furnish the local permutation
representation. Automorphisms of any finite Galois scalar field
extend to the chosen algebraic closure.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Special Cyclic.Seven Matrix Octic Octic.Flex TripleTrace
open C5.Formal (Near t)
open scoped Classical

variable {K : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[2] K]
    [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] {z j : K} {N : Pull.M K}

abbrev LabelChoice (z : K) (N : Pull.M K) :=
  ∀ σ, Motion z (localRestrict σ) (Passport.move N (localRestrict σ))

omit [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] in
theorem label_representation (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N) :
    ∃ o : Gal(K/ℚ_[2]) →* Equiv.Perm Idx, ∀ σ i, o σ i=(s σ).label i := by
  let Y := N *ᵥ Pull.incl p
  let u (σ : Gal(K/ℚ_[2])) := Equiv.ofBijective _ ⟨(s σ).label_inj,(s σ).label_surj⟩
  have hu (σ : Gal(K/ℚ_[2])) (i : Idx) :
      σ (atLabel z Y i)=atLabel z Y (u σ i) := by
    have h := (s σ).labels hz (N *ᵥ Pull.incl p) i
    rw [Passport.move_anchor _ hN] at h
    exact h
  refine ⟨⟨⟨u,?_⟩,?_⟩,fun _ _ => rfl⟩
  · apply Equiv.ext
    intro i
    apply hv.label_inj hz
    change atLabel z Y (u 1 i)=atLabel z Y i
    rw [←hu];rfl
  · intro σ τ
    apply Equiv.ext
    intro i
    apply hv.label_inj hz
    change atLabel z Y (u (σ*τ) i)=atLabel z Y (u σ (u τ i))
    rw [←hu,←hu,←hu];rfl

theorem wheel_labels (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N) (ht : ∀ i l, ∃ σ, (s σ).label i=l) :
    ∃ a : Word, ∀ b : Fin 8, ∃ σ, ∀ i, (s σ).label (oriented a i) =
        oriented a (Wheel.D b i) := by
  obtain ⟨o,ho⟩ := label_representation hz hN p hv s
  simp_rw [←ho] at ht ⊢
  exact wheel_exists o (fun σ => by
    simp_rw [ho]
    exact local_word hz (s σ) (restrict_norm σ)) ht

variable {L : IntermediateField ℚ_[2] K} {G : Type} [AddCommGroup G]
    {F : G →+ Period L} {A : G →+ Period K}

omit [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] in
theorem chartOf (L : IntermediateField ℚ_[2] K) :
    TransferChart (L.val.restrictScalars ℚ).toRingHom (pointMap (L.val.restrictScalars ℚ)) :=
  ⟨fun _ _ p => pointMap_some _ p,fun _ => rfl⟩

omit [NormedAlgebra ℚ_[2] K] [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] in
private theorem act_coord
    {σ : Gal(K/ℚ)} (hn : ∀ a, ‖σ a‖=‖a‖) :
    TransferChart σ.toRingEquiv.toRingHom (action σ) :=
  ⟨fun _ _ p => on_some _ p,hn⟩

omit [IsUltrametricDist K] in
theorem induced_action [IsGalois ℚ_[2] L] (s : LabelChoice z N)
    (hF : ∀ g, embedPeriod (L.val.restrictScalars ℚ) (F g)=A g)
    (ha : ∀ g σ i l, action (localRestrict σ) (A g i l)=A g ((s σ).label i) ((s σ).label l)) :
    ∀ (τ : Gal(L/ℚ_[2])) i l, ∃ k q, ∀ g, τ (t (F g k q))=t (F g i l) := by
  intro τ i l
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective K τ
  obtain ⟨k,rfl⟩ := (s σ).label_surj i
  obtain ⟨q,rfl⟩ := (s σ).label_surj l
  refine ⟨k,q,fun g => ?_⟩
  have hh (i l) : t (A g i l)=(↑(t (F g i l)) : K) := by
    rw [←hF]
    exact ((chartOf L).params _).1
  have hg : t (action (localRestrict σ) (A g k q))=σ (t (A g k q)) :=
    ((act_coord (restrict_norm σ)).params _).1
  rw [ha,hh,hh] at hg
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply]
  exact hg.symm

omit [IsUltrametricDist K] in
theorem induced_wheel (s : LabelChoice z N)
    (hF : ∀ g, embedPeriod (L.val.restrictScalars ℚ) (F g)=A g)
    (ha : ∀ g σ i l, action (localRestrict σ) (A g i l)=A g ((s σ).label i) ((s σ).label l))
    (w : Word) (hw : ∀ b : Fin 8, ∃ σ, ∀ i, (s σ).label (oriented w i) =
        oriented w (Wheel.D b i)) :
    ∀ b i l g r, Near r (F g (oriented w i) (oriented w l)) →
      Near r (F g (oriented w (Wheel.D b i)) (oriented w (Wheel.D b l))) := by
  intro b i l g r h
  obtain ⟨σ,hσ⟩ := hw b
  have he (i l) : Near r (A g i l) ↔ Near r (F g i l) := by
    rw [←hF]
    exact (chartOf L).near _ _
  have ht := ((act_coord (restrict_norm σ)).near _ _).mpr ((he _ _).mpr h)
  rwa [ha,hσ,hσ,he] at ht

end FctCubeSeven.KleinTangent.Deep

/-!
An actual bound at two for the invariant subgroup of the geometric
period image. The only orbit hypothesis asks that the eight triangle
labels are transitive over the dyadic ground field.
-/

noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Special Cyclic.Seven Matrix Octic Octic.Flex TripleTrace
open scoped Classical

variable {K : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[2] K]
    [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] {z j : K} {N : Pull.M K}

theorem two {H : Type} [AddCommGroup H] (x : ModN H 2) : x+x=0 := by
  rw [←two_nsmul,←Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]

set_option maxHeartbeats 1200000 in
theorem local_index (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N) (ht : ∀ i l, ∃ σ, (s σ).label i=l)
    (G : AddSubgroup (Period K))
    (hG : ∀ X, X∈G ↔ effective z X ∧ Fixed localRestrict (fun σ => (s σ).label) X) :
    Finite (ModN G 2) ∧ Nat.card (ModN G 2) ≤ 32 := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ_[2]
  let Z := N *ᵥ Pull.incl p
  obtain ⟨L,hl,hgal,hz',hL⟩ := contain z (atLabel z Z)
  let : ProperSpace L := FiniteDimensional.proper ℚ_[2] L
  let φ := L.val.restrictScalars ℚ
  have ha (g : G) (σ : Gal(K/ℚ_[2])) (i l) :
      action (localRestrict σ) (G.subtype g i l)=
        G.subtype g ((s σ).label i) ((s σ).label l) := ((hG _).mp g.property).2 σ i l
  obtain ⟨F,hF,hg⟩ := local_inject L hz hN p hv s G.subtype Subtype.val_injective hL ha
  have he (g : G) : effective z (embedPeriod φ (F g)) := by
    rw [hg]; exact ((hG _).mp g.property).1
  have hr : Represented F (pointMap φ) z := he
  obtain ⟨a,hw⟩ := wheel_labels hz hN p hv s ht
  have hω := hr.wheel (pointMap_injective φ) (chartOf L) hz hv a (induced_wheel s hg ha a hw)
  have hγ := hr.law (pointMap_injective φ) (chartOf L) hz hv (induced_action s hg ha)
  let u : L := ⟨z,hz'⟩
  have hu : φ.toRingHom (u+u^2+u^4)=z+z^2+z^4 := by
    rw [map_add,map_add,map_pow,map_pow]; rfl
  have hs : Function.Surjective (ModN.mkQ (G:=G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  refine dyadic_image hω hγ (chartOf L).norm hz.pow_eq_one (hz.ne_one (by decide))
    hu _ hs two ?_
  refine small_kernel localRestrict (fun σ => (s σ).label) hz hv restrict_norm (chartOf L)
    (pointMap_injective φ) hF he ?_ ?_ _ two
  · intro g
    change Fixed localRestrict _ (embedPeriod φ (F g))
    rw [hg]
    exact ((hG _).mp g.property).2
  · intro Y hY hy
    exact ⟨⟨Y,(hG _).mpr ⟨hY,hy⟩⟩,hg _⟩
end FctCubeSeven.KleinTangent.Deep

/-!
When the fixed subgroup has no binary torsion, a binary torsion
limit is also trivial. A sufficiently close representative doubles
to a small point. Its unique small half is fixed and represented,
so that the difference already realizes the limit in the original
subgroup.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Special Cyclic.Seven Matrix Octic Octic.Flex TripleTrace Filter
open C5.Formal (Near Limit)
open scoped Classical

variable {K : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[2] K]
    [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] {z j : K} {N : Pull.M K}

theorem no_boundary (hz : IsPrimitiveRoot z 7)
    (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N) (G : AddSubgroup (Period K))
    (hG : ∀ X, X∈G ↔ effective z X ∧ Fixed localRestrict (fun σ => (s σ).label) X)
    (h₂ : ∀ X : Period K, X∈G → (2:ℕ) • X=0 → X=0)
    {L : IntermediateField ℚ_[2] K} {F : G →+ Period L}
    (he : ∀ g, embedPeriod (L.val.restrictScalars ℚ) (F g)=G.subtype g)
    (X : Idx × Idx → (E L).Point) (hx : Limit (flatten F) X)
    (ht : (2:ℕ) • X=0) : X=0 := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨δ,hδ,h⟩ := fixed_half localRestrict (fun σ => (s σ).label) hz hv restrict_norm
  let r := min δ (1/4)
  have hr : 0<r := lt_min hδ (by norm_num)
  have hr' : r≤1/4 := min_le_right _ _
  obtain ⟨U,hU⟩ := hx
  obtain ⟨n,hn⟩ := (hU r hr hr').exists
  let φ := L.val.restrictScalars ℚ
  let Y : Period K := fun i l => pointMap φ (X (i,l))
  let Z := G.subtype (U n)
  have hy (i l) : Near r (Z i l-Y i l) := by
    have ht' := ((chartOf L).near _ _).mpr (hn (i,l))
    change Near r (pointMap φ (F (U n) i l-X (i,l))) at ht'
    rw [map_sub] at ht'
    change Near r (embedPeriod φ (F (U n)) i l-Y i l) at ht'
    rw [he] at ht'
    exact ht'
  have ht' (i l) : (2:ℕ) • Y i l = 0 := by
    rw [show Y i l = pointMap φ (X (i,l)) from rfl, ←map_nsmul,
      show (2:ℕ) • X (i,l) = 0 from congrFun ht (i,l),map_zero]
  have hs (i l) : (2:ℕ) • (Z i l-Y i l)=((2:ℕ) • Z) i l := by
    rw [smul_sub,ht',sub_zero];rfl
  have hz' : Tiny δ ((2:ℕ) • Z) := by
    intro i l
    rw [←hs,two_nsmul]
    exact ((hy i l).plus hr hr' (hy i l)).1.increase (min_le_left _ _)
  obtain ⟨h1,h2⟩ := (hG ((2:ℕ) • Z)).mp (G.nsmul_mem (U n).property 2)
  obtain ⟨W,hw,hW,hd,hd'⟩ := h _ h1 hz' h2
  have hyw : Z-Y=W := by
    funext i l
    apply unique ((hy i l).increase hr') (hW i l)
    exact (hs i l).trans (congrFun (congrFun hd' i) l).symm
  have hY : Y∈G := by
    rw [←sub_sub_cancel Z Y,hyw]
    exact G.sub_mem (U n).property ((hG _).mpr ⟨hw,hd⟩)
  have hy0 := h₂ Y hY (funext fun i => funext fun l => ht' i l)
  funext ⟨i,l⟩
  apply pointMap_injective φ
  change Y i l=pointMap φ 0
  rw [hy0,map_zero]
  rfl

set_option maxHeartbeats 1200000 in
theorem local_odd_index (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N)
    (G : AddSubgroup (Period K))
    (h₂ : ∀ X : Period K, X∈G → (2:ℕ) • X=0 → X=0)
    (hG : ∀ X, X∈G ↔ effective z X ∧ Fixed localRestrict (fun σ => (s σ).label) X) :
    Finite (ModN G 2) ∧ Nat.card (ModN G 2) ≤ 8 := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ_[2]
  let Z := N *ᵥ Pull.incl p
  obtain ⟨L,hl,hgal,hz',hL⟩ := contain z (atLabel z Z)
  let : ProperSpace L := FiniteDimensional.proper ℚ_[2] L
  let φ := L.val.restrictScalars ℚ
  have ha (g : G) (σ : Gal(K/ℚ_[2])) (i l) :
      action (localRestrict σ) (G.subtype g i l)=
        G.subtype g ((s σ).label i) ((s σ).label l) := ((hG _).mp g.property).2 σ i l
  obtain ⟨F,hF,hg⟩ := local_inject L hz hN p hv s G.subtype Subtype.val_injective hL ha
  have he (g : G) : effective z (embedPeriod φ (F g)) := by
    rw [hg]; exact ((hG _).mp g.property).1
  have hr : Represented F (pointMap φ) z := he
  have hγ := hr.law (pointMap_injective φ) (chartOf L) hz hv (induced_action s hg ha)
  let u : L := ⟨z,hz'⟩
  have hu : φ.toRingHom (u+u^2+u^4)=z+z^2+z^4 := by
    rw [map_add,map_add,map_pow,map_pow]; rfl
  have hs : Function.Surjective (ModN.mkQ (G:=G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  have hk : SmallKernel F (ModN.mkQ (G:=G) 2) := by
    refine small_kernel localRestrict (fun σ => (s σ).label) hz hv restrict_norm (chartOf L)
      (pointMap_injective φ) hF he ?_ ?_ _ two
    · intro g
      change Fixed localRestrict _ (embedPeriod φ (F g))
      rw [hg]
      exact ((hG _).mp g.property).2
    · intro Y hY hy
      exact ⟨⟨Y,(hG _).mpr ⟨hY,hy⟩⟩,hg _⟩
  refine ⟨finite_image F _ hs hk,?_⟩
  have h := geometric_bound F hγ (chartOf L).norm hz.pow_eq_one (hz.ne_one (by decide))
    hu (fun _ : Fin 1 => 0) (fun X hx ht =>
      ⟨0,(no_boundary hz p hv s G hG h₂ hg X hx ht).symm⟩) _ hs two hk
  simpa using h
end FctCubeSeven.KleinTangent.Deep

/-!
With orbit partition one plus seven, every invariant two-torsion
class vanishes: the seven moving signs agree, then parity enforces
the same sign at the fixed label.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent
open Cyclic Cyclic.Special Cyclic.Seven Octic Octic.Flex
open scoped Classical

variable {K Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {z j : K} {v : Fin 3 → K}

theorem seven_trivial (hz : IsPrimitiveRoot z 7) (hv : Above v j)
    (ρ : Γ → Gal(K/ℚ)) (o : Γ → Idx → Idx)
    (ho : ∃ a : Idx, (∀ σ, o σ a=a) ∧ ∀ i l:Idx, i≠a → l≠a → ∃ σ, o σ i=l)
    (X : Period K) (hx : effective z X)
    (ha : ∀ σ i l, action (ρ σ) (X i l)=X (o σ i) (o σ l))
    (ht : (2:ℕ) • X=0) : X=0 := by
  obtain ⟨a,hf,hs⟩ := ho
  obtain ⟨m,hm,hp,he⟩ := hx.signs ht hz hv
  obtain ⟨b,hb⟩ := exists_ne a
  have hn : m a≠0 := by
    intro h
    have H := hm a
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at H
    exact zero_ne_one H
  have hh (σ : Γ) (i : Idx) : ρ σ (m i)=m i := by
    rcases sq_eq_one_iff.mp (hm i) with h|h <;> simp [h]
  have hc (i : Idx) (hi : i≠a) : m i=m b := by
    obtain ⟨σ,hσ⟩ := hs b i hb hi
    have h := on_character (ρ σ) (X a b)
    rw [ha,hf,hσ,he,he,map_mul,hh,hh] at h
    exact mul_left_cancel₀ hn h
  have hn' : m a=m b := by
    have hu : (Finset.univ.erase a).card=7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide +kernel
    have hp' : (∏ i ∈ Finset.univ.erase a, m i) = m b^7 := by
      calc
        _ = ∏ _i ∈ Finset.univ.erase a, m b :=
          Finset.prod_congr rfl fun i hi => hc i (Finset.mem_erase.mp hi).1
        _ = _ := by rw [Finset.prod_const,hu]
    have h7 : m b^7=m b := by
      rw [show (7:ℕ)=2*3+1 by rfl,pow_succ,pow_mul,hm,one_pow,one_mul]
    rw [←Finset.prod_erase_mul _ m (Finset.mem_univ a),hp',h7] at hp
    calc
      m a = m b^2*m a := by rw [hm,one_mul]
      _ = m b := by rw [sq,mul_assoc,hp,mul_one]
  have heq (i : Idx) : m i=m b := by
    by_cases hi : i=a
    · rw [hi,hn']
    exact hc i hi
  apply hx.detect ht hz hv
  intro i l
  rw [he,heq i,heq l,←sq,hm]

end FctCubeSeven.KleinTangent

noncomputable section
namespace FctCubeSeven.KleinTangent.Deep
open Cyclic Cyclic.Special Cyclic.Seven Matrix Octic Octic.Flex TripleTrace
open scoped Classical

variable {K : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[2] K]
    [IsAlgClosure ℚ_[2] K] [IsUltrametricDist K] {z j : K} {N : Pull.M K}

theorem seven_index (hz : IsPrimitiveRoot z 7)
    (hN : N.det≠0) (p : Pull.V ℚ) (hv : Above (N *ᵥ Pull.incl p) j)
    (s : LabelChoice z N)
    (ho : ∃ a : Idx, (∀ σ, (s σ).label a=a) ∧ ∀ i l:Idx, i≠a → l≠a → ∃ σ, (s σ).label i=l)
    (G : AddSubgroup (Period K))
    (hG : ∀ X, X∈G ↔ effective z X ∧ Fixed localRestrict (fun σ => (s σ).label) X) :
    Finite (ModN G 2) ∧ Nat.card (ModN G 2) ≤ 8 := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ_[2]
  refine local_odd_index hz hN p hv s G ?_ hG
  intro X hX
  obtain ⟨he,ha⟩ := (hG _).mp hX
  exact seven_trivial hz hv localRestrict (fun σ => (s σ).label) ho X he ha

end FctCubeSeven.KleinTangent.Deep

end
end
end
end
end
end
end
end
end
end
end
end
end
end

section

/-! The three C8 charts lie away from the flex contacts and the
scale denominator. Integer Bezout identities prove nonvanishing
on the entire three exact univariate zero loci. -/
namespace FctCubeSeven.C8.Dyadic

open FctCubeSeven.Octic FctCubeSeven.Octic.Pull Matrix Cyclic.Family KleinTensor
open scoped Classical

noncomputable section

variable {L : Type} [Field L] [CharZero L]

def hessian (x y z : L) : Pull.M L := sym (24*x^2 - 6*x*y - 24*y^2 + 6*z^2) (-24*x^2 - 30*x*y - 12*x*z - 24*y^2 + 36*y*z + 6*z^2) (6*x^2 + 12*x*z + 6*y^2 + 12*y*z) (-3*x^2 - 48*x*y - 15*y^2 - 12*y*z) (12*x*z - 6*y^2 + 6*z^2) (-12*x*y + 18*y^2 + 12*y*z + 6*z^2)

theorem curve_agrees (v : Pull.V L) :
    record8.form v=curve (v 0) (v 1) (v 2) := by
  norm_num [KleinTensor.Entry.form,Form4.val,record8,curve]
  ring

theorem hessian_pull {t : L} {N : Pull.M L} (hN : record8.Represents t N) (v : Pull.V L) :
    hessian (v 0) (v 1) (v 2)=Octic.Pull.mat N (D (N *ᵥ v)) 1 := by
  unfold hessian
  apply ext_m (symm _ _ _ _ _ _) (self_adjoint N _ 1 (symm _ _ _ _ _ _))
  intro q
  rw [form_mat,one_mul]
  change form (sym _ _ _ _ _ _) (incl q)=form (D (N *ᵥ v)) (N *ᵥ incl q)
  rw [D_formula,←mulVec_add,←mulVec_sub]
  simp only [hN.quartic,curve_agrees,Pi.add_apply,Pi.sub_apply,form_sym,curve]
  ring

theorem away_at {t : L} {N : Pull.M L} (hN : record8.Represents t N)
    (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    Pull.H (N *ᵥ ![(chartX j : L),(chartY j : L),z]) ≠ 0 := by
  intro hh
  have hr := congrArg (fun A : Pull.M L => six A)
    (hessian_pull hN ![(chartX j : L),(chartY j : L),z])
  simp only [six_mat,six_D,one_pow,one_mul,hh,mul_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hr
  have he : (hessian (chartX j : L) (chartY j : L) z).det=0 := by
    unfold six at hr
    simpa using (div_eq_iff (by norm_num : (54:L)≠0)).mp hr
  fin_cases j <;> norm_num [chartX,chartY,curve,hessian,det_fin_three,sym] at hq he
  · have h0 : (5137105536 : L)=0 := by linear_combination (35856*z^5 + 427140*z^4 + 16416*z^3 + 3678912*z^2 + 17749152*z - 37541664)*hq+(332*z^2 + 967*z + 4397)*he
    norm_num at h0
  · have h0 : (2667281243424246 : L)=0 := by linear_combination (43049860992*z^5 - 354618813456*z^4 - 817097582016*z^3 - 3037251447936*z^2 + 29466795873456*z + 5396271381864)*hq+(199304912*z^2 + 1048862546*z - 5617433993)*he
    norm_num at h0
  · have h0 : (409985024204001456 : L)=0 := by linear_combination (-72653011776*z^5 + 1322866742904*z^4 + 2930669158752*z^3 + 8830637048016*z^2 - 42335394160608*z - 612716674758696)*hq+(672713072*z^2 - 5185278882*z + 37993494743)*he
    norm_num at h0

theorem scale_at (j : Fin 3) {z : L} (hq : curve (chartX j : L) (chartY j : L) z=0) :
    record8.scale ![(chartX j : L),(chartY j : L),z] ≠ 0 := by
  intro he
  fin_cases j <;> norm_num [chartX,chartY,curve,KleinTensor.Entry.scale,Form3.val,record8] at hq he
  · have h0 : (2499333476965377488684740706422075659547838540755903566336749235403038178269468557855151091837856368249405063799065754276403166904019959102624941555580928 : L)=0 := by linear_combination (17356482478926232560310699350153303191304434310804885877338536356965542904649087207327438137762891446176424054160178849141688659055694160434895427469312*z - 17356482478926232560310699350153303191304434310804885877338536356965542904649087207327438137762891446176424054160178849141688659055694160434895427469312)*hq+(z^2 - z - 2)*he
    norm_num at h0
  · have h0 : (27770371966281972096497118960245285106087094897287817403741658171144868647438539531723901020420626313882278486656286158626701854489110656695832683950899200 : L)=0 := by linear_combination (885180606425237860575845666857818462756526149851049179744265354205242688137103447573699345025907463754997626762169121306226121611840402182179666800934912 - 34712964957852465120621398700306606382608868621609771754677072713931085809298174414654876275525782892352848108320357698283377318111388320869790854938624*z)*hq+(-2*z^2 + 49*z + 50)*he
    norm_num at h0
  · have h0 : (6074768867624181396108744772553656116956552008781710057068487724937940016627180522564603348217012006161748418956062597199591030669492956152213399614259200 : L)=0 := by linear_combination (112817136113020511642019545775996470743478823020231758202700486320276028880219066847628347895458794400146756352041162519420976283862012042826820278550528 - 17356482478926232560310699350153303191304434310804885877338536356965542904649087207327438137762891446176424054160178849141688659055694160434895427469312*z)*hq+(-z^2 + 6*z + 5)*he
    norm_num at h0

end
end FctCubeSeven.C8.Dyadic

end

section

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

end
