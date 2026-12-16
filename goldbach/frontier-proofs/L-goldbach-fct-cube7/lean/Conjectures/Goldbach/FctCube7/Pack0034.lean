import Conjectures.Goldbach.FctCube7.C5Projection13
import Conjectures.Goldbach.FctCube7.C5Projection97
import Conjectures.Goldbach.FctCube7.Pack0033
import Conjectures.Goldbach.FctCube7.Pack0030

section

/-!
Transfer actual elliptic points, not abstract labels, into a local residue
field. At 13 all the unrotated quotient points descend to the prime field.
-/
namespace FctCubeSeven.C5.Realization

open Matrix FctCubeSeven.Octic FctCubeSeven.Octic.Flex Cyclic WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L)

theorem extension_point :
    ∃ f : (E K).Point →+ (E L).Point, Function.Injective f ∧
      ∀ x y : K, ∀ p : (E K).Nonsingular x y,
        ∃ q : (E L).Nonsingular (φ x) (φ y), f (.some _ _ p) = .some _ _ q := by
  have hf (F : Type) [Field F] [Algebra R F] : (E R).baseChange F = E F := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      E,map_zero,map_neg,map_ofNat]
  rw [←hf K,←hf L]
  exact ⟨Point.map (W':=E R) φ,Point.map_injective _,fun _ _ p => ⟨_,Point.map_some _ p⟩⟩

def extensionHom : (E K).Point →+ (E L).Point := (extension_point φ).choose

theorem extensionHom_injective : Function.Injective (extensionHom φ) :=
  (extension_point φ).choose_spec.1

theorem extensionHom_some {x y : K} (p : (E K).Nonsingular x y) :
    ∃ q : (E L).Nonsingular (φ x) (φ y), extensionHom φ (.some _ _ p) = .some _ _ q :=
  (extension_point φ).choose_spec.2 _ _ p

theorem extensionHom_finite (h₂ : (2:K) ≠ 0) (h₇ : (7:K) ≠ 0)
    (h₂' : (2:L) ≠ 0) (h₇' : (7:L) ≠ 0) (x y z : K) :
    extensionHom φ (Good.finite x y z h₂ h₇) =
      Good.finite (φ x) (φ y) (φ z) h₂' h₇' := by
  have hEq : klein (φ x) (φ y) (φ z) = 0 ↔ klein x y z = 0 := by
    rw [← map_zero φ]
    simpa only [klein, map_add,map_mul,map_pow] using
      (show φ (klein x y z) = φ 0 ↔ klein x y z = 0 from φ.injective.eq_iff)
  have hNZ : φ x * φ y * φ z ≠ 0 ↔ x*y*z ≠ 0 := by
    rw [← map_mul,← map_mul,← map_zero φ]
    exact not_congr φ.injective.eq_iff
  by_cases h : klein x y z = 0 ∧ x*y*z ≠ 0
  · have h' : klein (φ x) (φ y) (φ z) = 0 ∧ φ x * φ y * φ z ≠ 0 :=
      ⟨hEq.mpr h.1,hNZ.mpr h.2⟩
    rw [Good.finite,Good.finite,dite_eq_left h,dite_eq_left h']
    obtain ⟨_, he⟩ := extensionHom_some φ (Good.nonsingular x y z h₂ h₇ h.1 h.2)
    rw [he,Point.some.injEq]
    simp only [Cyclic.X,Cyclic.Y,Cyclic.W,Cyclic.U,Cyclic.V,map_add,map_mul,map_pow,
      map_sub,map_div₀,map_neg,map_ofNat,and_self]
  · have h' : ¬ (klein (φ x) (φ y) (φ z) = 0 ∧ φ x * φ y * φ z ≠ 0) :=
      fun hz => h ⟨hEq.mp hz.1,hNZ.mp hz.2⟩
    simp only [Good.finite,dite_eq_right h,dite_eq_right h',map_zero]

theorem extensionHom_model (h₂ : (2:K) ≠ 0) (h₇ : (7:K) ≠ 0)
    (h₂' : (2:L) ≠ 0) (h₇' : (7:L) ≠ 0) (η : K) (v : Fin 3 → K) (s : Bool) :
    extensionHom φ (Good.model η v h₂ h₇ s) =
      Good.model (φ η) (φ ∘ v) h₂' h₇' s := by
  have h (t : K) : (rawM t).map φ.toRingHom = rawM (φ t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rawM]
  have hm : φ ∘ (rawM (η+η^6) *ᵥ v) =
      rawM (φ η+(φ η)^6) *ᵥ (φ ∘ v) := by
    change (⇑φ.toRingHom ∘ (rawM (η+η^6) *ᵥ v)) =
      rawM (φ η+(φ η)^6) *ᵥ (⇑φ.toRingHom ∘ v)
    have hv := funext (φ.toRingHom.map_mulVec (rawM (η+η^6)) v)
    change (⇑φ.toRingHom ∘ (rawM (η+η^6) *ᵥ v)) =
      (rawM (η+η^6)).map φ.toRingHom *ᵥ (⇑φ.toRingHom ∘ v) at hv
    simpa only [h,map_add,map_pow] using hv
  cases s
  · simp only [Good.model,Bool.false_eq_true,ite_false,Good.cross,
        extensionHom_finite φ h₂ h₇ h₂' h₇',map_mul,map_pow,Function.comp_apply]
  · let w := rawM (η+η^6) *ᵥ v
    have he (i : Fin 3) : φ (w i) = (rawM (φ η+(φ η)^6) *ᵥ (φ ∘ v)) i := congrFun hm i
    have ht := extensionHom_finite φ h₂ h₇ h₂' h₇' (η*w 0) (η^4*w 1) (η^2*w 2)
    simpa only [Good.model,ite_true,Good.cross,map_mul,map_pow,he,w] using ht

end
end FctCubeSeven.C5.Realization

namespace FctCubeSeven.C5.Local13

open Matrix FctCubeSeven.Octic Cyclic WeierstrassCurve.Affine

abbrev P := (E F₁₃).Point

theorem two_ne : (2:F₁₃) ≠ 0 := by decide +kernel
theorem seven_ne : (7:F₁₃) ≠ 0 := by decide +kernel

theorem pointns {x y : F₁₃} (h : y^2 = x^3 - 35*x - 98) :
    (E F₁₃).Nonsingular x y := by
  apply (equation_iff_nonsingular_of_Δ_ne_zero (Good.smooth two_ne seven_ne)).mp
  rw [equation_iff]
  change y^2+0*x*y+0*y = x^3+0*x^2+(-35)*x+ -98
  simpa only [zero_mul,add_zero,neg_mul,sub_eq_add_neg] using h

def makePoint (x y : F₁₃) : P :=
  if h : y^2 = x^3-35*x-98 then .some _ _ (pointns h) else 0

def point13 (i : Fin 14) : P := makePoint (data13 i).1.1 (data13 i).1.2

def e13 : P := makePoint 2 10

def code13 : P → Option (F₁₃ × F₁₃)
  | .zero => none
  | .some x y _ => some (x,y)

theorem code13_injective : Function.Injective code13 := by
  intro a b h
  cases a <;> cases b <;> simp_all [code13]

def label13 (i : Fin 14) : ZMod 14 := (full13.getD i.val 0).val

set_option maxHeartbeats 6000000 in
theorem point13Data : ∀ i : Fin 14,
    (data13 i).1.2^2 = (data13 i).1.1^3 - 35*(data13 i).1.1 - 98 ∧
    code13 (point13 i-point13 0) = code13 ((label13 i).val • e13) := by
  decide +kernel

theorem point13Label (i : Fin 14) : point13 i-point13 0 = (label13 i).val • e13 :=
  code13_injective (point13Data i).2

theorem kill14 : (14 : ℕ) • e13 = 0 := by
  apply code13_injective
  decide +kernel

def hom14 : ZMod 14 →+ P :=
  ZMod.lift 14 ⟨
    { toFun := fun z : ℤ => z • e13
      map_zero' := zero_zsmul e13
      map_add' := fun a b => add_zsmul e13 a b },
    by change ((14:ℕ):ℤ) • e13 = 0; simpa only [natCast_zsmul] using kill14⟩

theorem hom14_apply (a : ZMod 14) : hom14 a = a.val • e13 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  change ZMod.lift 14 _ ((a.val : ℤ) : ZMod 14) = _
  rw [ZMod.lift_coe]
  change ((a.val:ℕ):ℤ) • e13 = a.val • e13
  simp only [natCast_zsmul]

private theorem check14 : ∀ a : ZMod 14, code13 (a.val • e13) = none → a = 0 := by
  decide +kernel

theorem hom14_injective : Function.Injective hom14 := by
  intro a b h
  apply sub_eq_zero.mp
  apply check14
  rw [←hom14_apply,map_sub,h,sub_self]
  rfl

theorem finite13_transfer {L : Type} [Field L] [Algebra F₁₃ L]
    (h₂ : (2:L) ≠ 0) (h₇ : (7:L) ≠ 0) {r : L} (hr : r^3 = r^2+8*r+10)
    (i : Fin 14) :
    let f := algebraMap F₁₃ L
    let q := chart13 i
    let v := D f r *ᵥ ![(q.1:L),(q.2.1:L),(q.2.2:L)]
    Good.finite (v 0) (v 1) (v 2) h₂ h₇ =
      Realization.extensionHom (Algebra.ofId F₁₃ L) (point13 i) := by
  dsimp only
  let f := algebraMap F₁₃ L
  obtain ⟨hk,hn,hx,hy⟩ := actual_coords f hr i
  rw [Good.finite,dite_eq_left (And.intro hk hn)]
  unfold point13 makePoint
  rw [dite_eq_left (point13Data i).1]
  obtain ⟨_,he⟩ := Realization.extensionHom_some (Algebra.ofId F₁₃ L) (pointns (point13Data i).1)
  rw [he,Point.some.injEq]
  exact ⟨hx,hy⟩

end FctCubeSeven.C5.Local13

end

section

/-! The complete finite C5 contradiction from a single integer-tuple
relation evaluated at the two good primes and the specified bad characters. -/
namespace FctCubeSeven.C5.Realization

def reduce14two : ZMod 14 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)).toAddMonoidHom

def reduce14seven : ZMod 14 →+ ZMod 7 :=
  (ZMod.castHom (by decide : 7 ∣ 14) (ZMod 7)).toAddMonoidHom

private def rawFirst : C5.V →+ ZMod 98 :=
  AddMonoidHom.fst _ _

private def rawSecond : C5.V →+ ZMod 98 :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)

private def rawThird : C5.V →+ ZMod 98 :=
  (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)

private def two98 : ZMod 98 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 98) (ZMod 2)).toAddMonoidHom

private def seven98 : ZMod 98 →+ ZMod 7 :=
  (ZMod.castHom (by decide : 7 ∣ 98) (ZMod 7)).toAddMonoidHom

def d97 : C5.V →+ ZMod 2 :=
  two98.comp rawFirst + two98.comp rawSecond + two98.comp rawThird

def c97 : C5.V →+ ZMod 2 := two98.comp rawSecond

def e97 : C5.V →+ ZMod 7 :=
  seven98.comp rawFirst - seven98.comp rawSecond

def ψ97 : C5.V →+ ZMod 7 :=
  5 • (seven98.comp rawFirst) - seven98.comp rawThird

def γ97 : C5.V →+ ZMod 7 :=
  5 • (seven98.comp rawFirst) + 6 • ψ97

def label97 (i : Fin 98) : C5.V := full97.getD i.val 0

set_option maxHeartbeats 6000000 in
theorem rowsVia13 :
    ∀ i : Fin 14,
    (Local13.chart13 i, reduce14two (Local13.label13 i), reduce14seven (Local13.label13 i)) ∈ rows13 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem rowsVia97 :
    ∀ i : Fin 98,
    (Local97.coords97 i, d97 (label97 i), e97 (label97 i), ψ97 (label97 i)) ∈ rows97 := by
  decide +kernel

theorem finite_finish {m x y z : ℤ}
    (h₂ : ¬ ((2:ℤ) ∣ m ∧ (2:ℤ) ∣ x ∧ (2:ℤ) ∣ y ∧ (2:ℤ) ∣ z))
    (h₇ : ¬ ((7:ℤ) ∣ m ∧ (7:ℤ) ∣ x ∧ (7:ℤ) ∣ y ∧ (7:ℤ) ∣ z))
    (a₂ : (coeff 2 m x y z).vanishes 0 1 1 0)
    (b : ZMod 2) (b₂ : (coeff 2 m x y z).vanishes b 0 0 1)
    (d₇ : (coeff 7 m x y z).vanishes 1 1 0 3)
    (i13 : Fin 14)
    (h13 : m • Local13.label13 i13 + x • Local13.label13 10 + y • Local13.label13 13 +
      z • Local13.label13 1 = 0)
    (i97 : Fin 98)
    (h97 : m • label97 i97 + x • label97 94 + y • label97 97 + z • label97 3 = 0) :
    False := by
  have a := coeff_vanishing reduce14two h13
  have a' := coeff_vanishing reduce14seven h13
  have b' := coeff_vanishing c97 h97
  have c := coeff_vanishing d97 h97
  have c' := coeff_vanishing e97 h97
  have g := coeff_vanishing γ97 h97
  have g' := coeff_vanishing ψ97 h97
  refine C5.sieve_principal _ _ (coeff_nonzero h₂) (coeff_nonzero h₇) b
    (c97 (label97 i97)) (reduce14two (Local13.label13 i13)) (d97 (label97 i97))
    (ψ97 (label97 i97)) (γ97 (label97 i97)) (reduce14seven (Local13.label13 i13))
    (e97 (label97 i97)) a₂ b₂ ?_ d₇ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · convert b' using 1 <;> decide +kernel
  · convert g' using 1 <;> decide +kernel
  · convert g using 1 <;> decide +kernel
  · convert a using 1 <;> decide +kernel
  · convert a' using 1 <;> decide +kernel
  · convert c using 1 <;> decide +kernel
  · convert c' using 1 <;> decide +kernel
  · exact ⟨Local13.chart13 i13, rowsVia13 i13⟩
  · exact ⟨Local97.coords97 i97, rowsVia97 i97⟩

end FctCubeSeven.C5.Realization

end

section

/-! Actual regular-prime relations on the same coefficients as the global
C5 signed-divisor relation. -/
namespace FctCubeSeven.C5.Realization

open Matrix IsLocalRing Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor Cyclic Cyclic.Family
open Cyclic.Special
open scoped Classical
noncomputable section

def regularOrigin : V0 := ![1,0,0]
def regularA : V0 := ![0,1,0]
def regularB : V0 := ![0,0,1]
def regularC : V0 := ![1,1,1]
def regularP (X Y Z : ℤ) : V0 := ![(X:ℚ),Y,Z]

def markVectors (X Y Z : ℤ) : Fin 5 → Fin 3 → ℤ :=
  ![![1,0,0],![X,Y,Z],![0,1,0],![0,0,1],![1,1,1]]

def markPoints (X Y Z : ℤ) : Fin 5 → V0 :=
  ![regularOrigin,regularP X Y Z,regularA,regularB,regularC]

theorem marks_int_eq (X Y Z : ℤ) (i : Fin 5) :
    markPoints X Y Z i = (fun j : Fin 3 => (markVectors X Y Z i j : ℚ)) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [markPoints,markVectors,regularOrigin,regularA,regularB,regularC,regularP]

theorem marks_on_curve {X Y Z : ℤ} (hP : Quartic 4 X Y Z = 0) (i : Fin 5) :
    Pull.fi 4 (markPoints X Y Z i) = 0 := by
  fin_cases i
  · norm_num [markPoints,regularOrigin,Pull.fi,Quartic]
  · simpa [markPoints,regularP,Pull.fi] using hP
  · norm_num [markPoints,regularA,Pull.fi,Quartic]
  · norm_num [markPoints,regularB,Pull.fi,Quartic]
  · norm_num [markPoints,regularC,Pull.fi,Quartic]

def tripleVec {L : Type*} [Field L] (q : C5.Pt) : Fin 3 → L :=
  ![(q.1:L),(q.2.1:L),(q.2.2:L)]

theorem index13 {q : C5.Pt} (h : q ∈ C5.chart 13) :
    ∃ i : Fin 14, Local13.chart13 i = q := by
  rw [← C5.chart_certificate.1] at h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,hiv⟩ := List.getElem_of_mem hv
  refine ⟨⟨i,by simpa only [C5.chart_certificate.2.1] using hi⟩,?_⟩
  change (rows13.getD i _).1 = v.1
  rw [List.getD_eq_getElem?_getD,getElem?_pos rows13 i hi,Option.getD_some,hiv]

theorem index97 {q : C5.Pt} (h : q ∈ C5.chart 97) :
    ∃ i : Fin 98, Local97.coords97 i = q := by
  rw [← C5.chart_certificate.2.2.1] at h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,hiv⟩ := List.getElem_of_mem hv
  refine ⟨⟨i,by simpa only [C5.chart_certificate.2.2.2] using hi⟩,?_⟩
  change (rows97.getD i _).1 = v.1
  rw [List.getD_eq_getElem?_getD,getElem?_pos rows97 i hi,Option.getD_some,hiv]

theorem selected13 :
    Local13.chart13 0 = (1,0,0) ∧ Local13.chart13 10 = (0,1,0) ∧
    Local13.chart13 13 = (0,0,1) ∧ Local13.chart13 1 = (1,1,1) := by decide +kernel

theorem selected97 :
    Local97.coords97 0 = (1,0,0) ∧ Local97.coords97 94 = (0,1,0) ∧
    Local97.coords97 97 = (0,0,1) ∧ Local97.coords97 3 = (1,1,1) := by decide +kernel

theorem equal_cast_vector {p : ℕ} {F : Type*} [Field F]
    (f : ZMod p →+* F) {a : ZMod p} {q : C5.Pt} {X Y Z : ℤ}
    (h₁ : (q.1 : ZMod p) = a*X) (h₂ : (q.2.1 : ZMod p) = a*Y)
    (h₃ : (q.2.2 : ZMod p) = a*Z) (j : Fin 3) :
    tripleVec q j = f a * (![X,Y,Z] j : ℤ) := by
  fin_cases j
  · simpa [tripleVec] using congrArg f h₁
  · simpa [tripleVec] using congrArg f h₂
  · simpa [tripleVec] using congrArg f h₃

private def pointAddUsing {F : Type} [Field F] (de : DecidableEq F)
    (a b : (E F).Point) : (E F).Point :=
  letI := de
  a + b

private theorem extensionHom_zero_plain {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    extensionHom φ (0 : (E K).Point) = (0 : (E L).Point) :=
  (extensionHom φ).map_zero'

private theorem extensionHom_add_plain {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) (a b : (E K).Point) :
    extensionHom φ (pointAddUsing (Classical.decEq K) a b) =
      pointAddUsing (Classical.decEq L) (extensionHom φ a) (extensionHom φ b) :=
  (extensionHom φ).map_add' a b

/-- The same point map with the chosen residue-field addition instances.
The point law is independent of the decision procedure for equality. -/
def regularExtension {R K L : Type} [Field R] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    (E K).Point →+ (E L).Point where
  toFun := fun p => extensionHom φ p
  map_zero' := by
    change extensionHom φ (0 : (E K).Point) = (0 : (E L).Point)
    exact extensionHom_zero_plain φ
  map_add' a b := by
    have h := extensionHom_add_plain φ a b
    change extensionHom φ (pointAddUsing (inferInstance : DecidableEq K) a b) =
      pointAddUsing (inferInstance : DecidableEq L) (extensionHom φ a) (extensionHom φ b)
    have hk : (inferInstance : DecidableEq K) = Classical.decEq K := Subsingleton.elim _ _
    have hl : (inferInstance : DecidableEq L) = Classical.decEq L := Subsingleton.elim _ _
    simpa only [←hk,←hl] using h

theorem regularExtension_injective {R K L : Type} [Field R] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) :
    Function.Injective (regularExtension φ) :=
  extensionHom_injective φ

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 5000000 in
theorem actual_relation13 {ζ : k} {N : Pull.M k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    {X Y Z : ℤ} (hprim : PrimitiveRep X Y Z) (hP : Quartic 4 X Y Z = 0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks regularOrigin (regularP X Y Z) regularA regularB regularC m x y z))=0) :
    ∃ i13 : Fin 14, m • Local13.label13 i13 + x • Local13.label13 10 +
      y • Local13.label13 13 + z • Local13.label13 1 = 0 := by
  have hF : Two.F X Y Z = 0 := by
    rw [← Two.original] at hP
    unfold Two.F Two.A Two.B Two.D at hP ⊢
    exact_mod_cast hP
  obtain ⟨s,hs,q,hq,hsx,hsy,hsz⟩ := int_chart_rep (p:=13) hF hprim
  obtain ⟨i13,hi⟩ := index13 hq
  obtain ⟨V,hV⟩ := Good.over_prime k 13 (by decide)
  let _ := hV
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hρ : Function.Surjective ρ := residue_surjective
  let _ : IsAlgClosed F := Good.closed (ρ:=ρ) hρ
  let f : ZMod 13 →+* F := ZMod.castHom dvd_rfl F
  let _ : Algebra (ZMod 13) F := f.toAlgebra
  have hf : algebraMap (ZMod 13) F = f := rfl
  have h₂ : (2:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using f.injective.ne Local13.two_ne
  have h₇ : (7:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using f.injective.ne Local13.seven_ne
  let g : F[X] := Polynomial.X^3 - (Polynomial.X^2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 10)
  have hgd : g.natDegree = 3 := by unfold g; compute_degree!
  have hg₀ : g.degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne (by rw [hgd]; decide)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero F g hg₀
  have hr' : r^3 = r^2+8*r+10 := by
    apply sub_eq_zero.mp
    simpa [g,Polynomial.aeval_def,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C] using hr
  obtain ⟨t,A,d,hd,hrep,hA⟩ := Local13.residue_seed f r ρ hr'
  let M : Pull.M k := d • A.map V.subtype
  have hb : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  obtain ⟨a,b,hg⟩ := unmarked_reduction ρ hρ h₂ h₇ hz hN
    (hrep.compatible record5_base.1) hrep.unit record5.anchor hbase hb
  let ix : Fin 5 → Fin 14 := ![0,i13,10,13,1]
  let α : Fin 5 → F := ![1,f s,1,1,1]
  have hfs : f s ≠ 0 := by simpa only [map_zero] using f.injective.ne hs
  have hα (j : Fin 5) : α j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact hfs
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have hp (j : Fin 5) (l : Fin 3) :
      tripleVec (Local13.chart13 (ix j)) l = α j * (markVectors X Y Z j l : F) := by
    fin_cases j
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.1]
    · simpa [ix,α,hi,markVectors] using equal_cast_vector f hsx hsy hsz l
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected13.2.2.2]
  let R := Good.red ρ hρ h₂ h₇
  let H := regularExtension (Algebra.ofId (ZMod 13) F)
  let valueAt (j : Fin 5) := R (projection ζ (N *ᵥ Pull.incl (markPoints X Y Z j)) a b)
  have eq (j : Fin 5) : valueAt j = H (Local13.point13 (ix j)) := by
    let qv := Local13.D f r *ᵥ tripleVec (Local13.chart13 (ix j))
    have hv : qv ≠ 0 := by
      have hn := (Local13.actual_coords f hr' (ix j)).2.1
      intro e
      change qv 0 * qv 1 * qv 2 ≠ 0 at hn
      exact hn (by simp [e])
    obtain ⟨e,he,hnear⟩ := near_scaled_integral_matrix ρ hρ A (Local13.D f r) hA hd
      (markVectors X Y Z j) (hα j) (tripleVec (Local13.chart13 (ix j))) (hp j)
    rw [← marks_int_eq] at hnear
    have hgood := hg (markPoints X Y Z j) (marks_on_curve hP j) e he qv hv hnear
    have hfinite := Local13.finite13_transfer h₂ h₇ hr' (ix j)
    change
      Good.finite
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 0)
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 1)
        ((Local13.D (algebraMap (ZMod 13) F) r *ᵥ tripleVec (Local13.chart13 (ix j))) 2)
        h₂ h₇ = extensionHom (Algebra.ofId (ZMod 13) F) (Local13.point13 (ix j)) at hfinite
    rw [hf] at hfinite
    exact hgood.trans hfinite
  have hc := local_map_marks ζ (fun q => N *ᵥ Pull.incl q) regularOrigin (regularP X Y Z)
    regularA regularB regularC m x y z hrel a b R
  change m • (valueAt 1-valueAt 0) + x • (valueAt 2-valueAt 0) +
    y • (valueAt 3-valueAt 0) + z • (valueAt 4-valueAt 0) = 0 at hc
  have ed (j : Fin 5) :
      valueAt j-valueAt 0 = H (Local13.hom14 (Local13.label13 (ix j))) := by
    rw [eq j,eq 0,←map_sub H]
    change H (Local13.point13 (ix j) - Local13.point13 0) = _
    rw [Local13.point13Label,Local13.hom14_apply]
  rw [ed,ed,ed,ed] at hc
  have hi₁ : ix 1 = i13 := rfl
  have hi₂ : ix 2 = 10 := rfl
  have hi₃ : ix 3 = 13 := rfl
  have hi₄ : ix 4 = 1 := rfl
  rw [hi₁,hi₂,hi₃,hi₄] at hc
  let C := H.comp Local13.hom14
  have hC : Function.Injective C :=
    (regularExtension_injective (Algebra.ofId (ZMod 13) F)).comp Local13.hom14_injective
  refine ⟨i13,hC ?_⟩
  simpa only [C,AddMonoidHom.comp_apply,map_add,map_zsmul,map_zero] using hc

end
end FctCubeSeven.C5.Realization

end

section

/-! Recover the two simultaneous prime-97 projections of the common C5
signed-divisor relation, after establishing the exact prime-13 formula. -/
namespace FctCubeSeven.C5.Realization

open Matrix IsLocalRing Polynomial FctCubeSeven.Octic FctCubeSeven.Octic.Flex KleinTensor
open Cyclic Cyclic.Family Cyclic.Special

private theorem seed97_small : ∀ i j : Fin 3,
    Local97.D i j = (seed97Matrix i j : Local97.K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem nonzero97 (i : Fin 98) :
    Local97.D *ᵥ Local97.vec (Local97.coords97 i) ≠ 0 := by
  have h : ∀ j : Fin 98, ∃ t : Fin 3,
      (Local97.D *ᵥ Local97.vec (Local97.coords97 j)) t ≠ 0 := by
    decide +kernel
  obtain ⟨t,ht⟩ := h i
  exact fun e => ht (congrFun e t)

private theorem eta97_data :
    Local97.eta = 61 + 29 * QuadraticAlgebra.omega := by decide +kernel

open scoped Classical
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 6000000 in
theorem actual_relation97 {ζ : k} {N : Pull.M k}
    (hz : IsPrimitiveRoot ζ 7) (hN : Pull.Compatible 4 N 1)
    (hbase : Above (N *ᵥ Pull.incl record5.anchor) (97336/81:k))
    {X Y Z : ℤ} (hprim : PrimitiveRep X Y Z) (hP : Quartic 4 X Y Z = 0) {m x y z : ℤ}
    (hrel : periods ζ (push (fun q => N *ᵥ Pull.incl q)
      (marks regularOrigin (regularP X Y Z) regularA regularB regularC m x y z))=0) :
    ∃ i97 : Fin 98, m • label97 i97 + x • label97 94 + y • label97 97 + z • label97 3 = 0 := by
  have hF : Two.F X Y Z = 0 := by
    rw [← Two.original] at hP
    unfold Two.F Two.A Two.B Two.D at hP ⊢
    exact_mod_cast hP
  obtain ⟨s,hs,q,hq,hsx,hsy,hsz⟩ := int_chart_rep (p:=97) hF hprim
  obtain ⟨i97,hi⟩ := index97 hq
  obtain ⟨V,hV⟩ := Good.over_prime k 97 (by decide)
  let _ := hV
  let F := ResidueField V
  let ρ : V →+* F := residue V
  have hρ : Function.Surjective ρ := residue_surjective
  let _ : IsAlgClosed F := Good.closed (ρ:=ρ) hρ
  let f : ZMod 97 →+* F := ZMod.castHom dvd_rfl F
  let _ : Algebra (ZMod 97) F := f.toAlgebra
  obtain ⟨I,hI⟩ := IsAlgClosed.exists_pow_nat_eq (5:F) (by decide : 0<(2:ℕ))
  have hQuad : I*I = (5:ZMod 97) • (1:F) + (0:ZMod 97) • I := by
    rw [Algebra.smul_def,Algebra.smul_def,map_ofNat,map_zero,zero_mul,add_zero,mul_one,←pow_two,hI]
  let φ : Local97.K →ₐ[ZMod 97] F := QuadraticAlgebra.lift ⟨I,hQuad⟩
  have hφI : φ QuadraticAlgebra.omega = I := by
    simp [φ,QuadraticAlgebra.lift,QuadraticAlgebra.omega]
  have hη : φ Local97.eta=61+29*I := by
    rw [eta97_data]
    rw [map_add,map_mul,map_ofNat,map_ofNat,hφI]
  have hη' : IsPrimitiveRoot (φ Local97.eta) 7 := by
    rw [hη]
    exact Good.Seeds.root97 hI
  have h₂ : (2:F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using φ.injective.ne Local97.two_ne
  have h₇ : (7:F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using φ.injective.ne Local97.seven_ne
  obtain ⟨_,A,d,hd,hrep,hA⟩ := model97 ρ
  let M : Pull.M k := d • A.map V.subtype
  have hb : Above (M *ᵥ Pull.incl record5.anchor) (97336/81:k) := by
    rw [anchor_eq]
    exact above hrep
  obtain ⟨J,hJ⟩ := Good.reduce_models hρ h₂ h₇ hz hη' hN (hrep.compatible record5_base.1)
    hrep.unit record5.anchor hbase hb
  let D : Pull.M F := Local97.D.map φ.toRingHom
  have hD (i j : Fin 3) : ρ (A i j) = D i j := by
    simp only [D,Matrix.map_apply,AlgHom.toRingHom_eq_coe,seed97_small,map_intCast]
    exact hA i j
  let ix : Fin 5 → Fin 98 := ![0,i97,94,97,3]
  let α : Fin 5 → F := ![1,f s,1,1,1]
  have hfs : f s ≠ 0 := by simpa only [map_zero] using f.injective.ne hs
  have hα (j : Fin 5) : α j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact hfs
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have hp (j : Fin 5) (l : Fin 3) :
      tripleVec (Local97.coords97 (ix j)) l = α j * (markVectors X Y Z j l : F) := by
    fin_cases j
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.1]
    · simpa [ix,α,hi,markVectors] using equal_cast_vector f hsx hsy hsz l
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.2.1]
    · fin_cases l <;> norm_num [ix,α,markVectors,tripleVec,selected97.2.2.2]
  let R := Good.red ρ hρ h₂ h₇
  let H := regularExtension φ
  let H₂ : (E Local97.K).Point × (E Local97.K).Point →+ (E F).Point × (E F).Point :=
    (H.comp (AddMonoidHom.fst _ _)).prod (H.comp (AddMonoidHom.snd _ _))
  have hH2 : Function.Injective H₂ := by
    intro p q h
    exact Prod.ext (regularExtension_injective φ (congrArg Prod.fst h))
      (regularExtension_injective φ (congrArg Prod.snd h))
  let values (s : Bool) (j : Fin 5) :=
    R (projection ζ (N *ᵥ Pull.incl (markPoints X Y Z j)) (J false s).1 (J false s).2)
  have eq (s : Bool) (j : Fin 5) :
      values s j = H (Local97.rawProject s (Local97.coords97 (ix j))) := by
    let q := Local97.coords97 (ix j)
    let qv := D *ᵥ tripleVec q
    have hm : φ ∘ (Local97.D *ᵥ Local97.vec q) = qv := by
      have hvec : (⇑φ.toRingHom ∘ Local97.vec q) = tripleVec q := by
        funext j
        fin_cases j <;> simp [Local97.vec,tripleVec]
      calc
        _ = D *ᵥ (⇑φ.toRingHom ∘ Local97.vec q) := by
          funext i
          exact φ.toRingHom.map_mulVec Local97.D (Local97.vec q) i
        _ = _ := by rw [hvec]
    have hne : qv ≠ 0 := by
      intro e
      apply nonzero97 (ix j)
      funext l
      apply φ.injective
      have hi : φ ((Local97.D *ᵥ Local97.vec q) l) = 0 := congrFun (hm.trans e) l
      change φ ((Local97.D *ᵥ Local97.vec q) l) = φ 0
      rw [map_zero]
      exact hi
    obtain ⟨e,he,hnear⟩ := near_scaled_integral_matrix ρ hρ A D hD hd
      (markVectors X Y Z j) (hα j) (tripleVec q) (hp j)
    rw [← marks_int_eq] at hnear
    have hgood := hJ false s (markPoints X Y Z j) (marks_on_curve hP j) e he qv hne hnear
    have hfinite := extensionHom_model φ Local97.two_ne Local97.seven_ne h₂ h₇
      Local97.eta (Local97.D *ᵥ Local97.vec q) s
    have hv' : values s j = Good.model (φ Local97.eta) qv h₂ h₇ s := by
      simpa only [Good.sign,Bool.false_eq_true,ite_false] using hgood
    rw [Local97.rawProject_eq]
    change H (Good.model Local97.eta (Local97.D *ᵥ Local97.vec q)
        Local97.two_ne Local97.seven_ne s) =
      Good.model (φ Local97.eta) (φ ∘ (Local97.D *ᵥ Local97.vec q)) h₂ h₇ s at hfinite
    rw [hm] at hfinite
    exact hv'.trans hfinite.symm
  have hsum (s : Bool) :
      m • (values s 1-values s 0) + x • (values s 2-values s 0) +
      y • (values s 3-values s 0) + z • (values s 4-values s 0) = 0 := by
    exact local_map_marks ζ (fun q => N *ᵥ Pull.incl q) regularOrigin (regularP X Y Z)
      regularA regularB regularC m x y z hrel (J false s).1 (J false s).2 R
  let pairs (j : Fin 5) := (values false j-values false 0,values true j-values true 0)
  have hd' (j : Fin 5) : pairs j = H₂ (Local97.hom (label97 (ix j))) := by
    change pairs j = H₂ (Local97.hom (full97.getD (ix j).val 0))
    rw [← Local97.actual_projection97 (ix j)]
    change (values false j-values false 0,values true j-values true 0) = _
    rw [eq false j,eq false 0,eq true j,eq true 0]
    have h0 : Local97.coords97 (ix 0) = (1,0,0) := selected97.1
    rw [h0]
    let P := Local97.coords97 (ix j)
    let O : C5.Pt := (1,0,0)
    change (H (Local97.rawProject false P) - H (Local97.rawProject false O),
      H (Local97.rawProject true P) - H (Local97.rawProject true O)) =
      (H (Local97.rawProject false P - Local97.rawProject false O),
        H (Local97.rawProject true P - Local97.rawProject true O))
    simp only [map_sub]
  have hpairs : m • pairs 1+x • pairs 2 + y • pairs 3+z • pairs 4 = 0 := by
    apply Prod.ext
    · simpa only [pairs,Prod.fst_add,Prod.smul_fst,Prod.fst_zero] using hsum false
    · simpa only [pairs,Prod.snd_add,Prod.smul_snd,Prod.snd_zero] using hsum true
  rw [hd',hd',hd',hd'] at hpairs
  have hi₁ : ix 1 = i97 := rfl
  have hi₂ : ix 2 = 94 := rfl
  have hi₃ : ix 3 = 97 := rfl
  have hi₄ : ix 4 = 3 := rfl
  rw [hi₁,hi₂,hi₃,hi₄] at hpairs
  let C := H₂.comp Local97.hom
  have hC : Function.Injective C := hH2.comp Local97.injective_hom
  refine ⟨i97,hC ?_⟩
  simpa only [C,AddMonoidHom.comp_apply,map_add,map_zsmul,map_zero] using hpairs

end
end FctCubeSeven.C5.Realization

end
