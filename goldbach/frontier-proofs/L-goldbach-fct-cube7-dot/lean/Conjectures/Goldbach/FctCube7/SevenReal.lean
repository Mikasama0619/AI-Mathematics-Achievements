import Conjectures.Goldbach.FctCube7.SevenAction
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.Goldbach.FctCube7.NoStable
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FctCube7.Points
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/- Source: the odd representation step of Poonen, Schaefer and Stoll,
section 6. This elementary real division polynomial argument detects
both conjugation signs without assuming the Weil pairing. The auxiliary
formulas for the torsion points are from FnsTwistsAtTwo.TorsionCount. -/

namespace FctCubeSeven.SevenAction

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux

private theorem root_on_side {f p : ℝ → ℝ} (hf : Continuous f) (hp : Continuous p)
    (hn : ∀ x, f x = 0 → p x < 0) {a b : ℝ} (ha : f a < 0)
    (hb : 0 < f b) (hc : 0 < p b) : ∃ x, p x = 0 ∧ 0 < f x := by
  obtain ⟨x,hx⟩ := intermediate_value_univ a b (hf.min hp)
    (show (0 : ℝ) ∈ Set.Icc (min (f a) (p a)) (min (f b) (p b)) from
      ⟨(min_le_left _ _).trans ha.le, le_min hb.le hc.le⟩)
  change min (f x) (p x) = 0 at hx
  rcases min_eq_iff.mp hx with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact ((hn x h).not_ge (h ▸ h')).elim
  · refine ⟨x,h,lt_of_le_of_ne (h ▸ h') ?_⟩
    intro hz
    exact (hn x hz.symm).ne h

private theorem at_two_torsion (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (r : ℝ) (h : W.Ψ₂Sq.eval r = 0) :
    (W.preΨ 7).eval r < 0 := by
  have h₀ : W.toAffine.Equation r 0 := by
    rw [Affine.equation_iff, h₁, h₃]
    rw [TorsionCount.Ψ₂Sq_eval h₁ h₃] at h
    rw [(mul_eq_zero.mp h).resolve_left (by norm_num)]
    ring
  have hn := (Affine.nonsingular_iff _ _).mp (Affine.equation_iff_nonsingular.mp h₀)
  have hd : 3*r^2 + 2*W.a₂*r + W.a₄ ≠ 0 := by
    apply Ne.symm
    simpa [h₁,h₃] using hn.2
  have e₃ : W.Ψ₃.eval r = -(3*r^2 + 2*W.a₂*r + W.a₄)^2 := by
    rw [TorsionCount.Ψ₂Sq_eval h₁ h₃] at h
    simp only [Ψ₃,b₂,b₄,b₆,b₈,h₁,h₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat]
    linear_combination (3*r+W.a₂)*h
  have e₅ : (W.preΨ 5).eval r = -(W.Ψ₃.eval r)^3 := by
    rw [show (5:ℤ) = 2*2+1 by decide, preΨ_odd]
    norm_num [eval_mul,eval_pow,eval_sub,h,preΨ_three,preΨ_one]
  have e₇ : (W.preΨ 7).eval r = -(W.Ψ₃.eval r)^6 := by
    rw [show (7:ℤ) = 2*3+1 by decide, preΨ_odd]
    norm_num [eval_mul,eval_pow,eval_sub,h,e₅,preΨ_three,show ¬Even (3:ℤ) by decide]
    ring
  rw [e₇,e₃]
  exact neg_neg_of_pos (Even.pow_pos (by decide : Even 6)
    (neg_ne_zero.mpr (pow_ne_zero _ hd)))

theorem division_signs (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    (∃ r : ℝ, (W.preΨ 7).eval r = 0 ∧ 0 < W.Ψ₂Sq.eval r) ∧
    (∃ r : ℝ, (W.preΨ 7).eval r = 0 ∧ W.Ψ₂Sq.eval r < 0) := by
  have h₄ : (4 : ℝ) ≠ 0 := by norm_num
  have h₇ : ((7:ℤ) : ℝ) ≠ 0 := by norm_num
  have d := natDegree_pos_iff_degree_pos.mp (W.natDegree_Ψ₂Sq_pos h₄)
  have e := natDegree_pos_iff_degree_pos.mp (W.natDegree_preΨ_pos (by decide) h₇)
  have u := W.leadingCoeff_Ψ₂Sq h₄
  have v : (W.preΨ 7).leadingCoeff = 7 := by
    rw [leadingCoeff_preΨ _ h₇, ite_eq_right (by decide : ¬ Even (7:ℤ))]
    norm_num
  have w : (W.preΨ 7).natDegree = 24 :=
    (W.natDegree_preΨ h₇).trans (by decide)
  have hfp : Tendsto W.Ψ₂Sq.eval atTop atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg d (by rw [u]; norm_num)
  have hpp : Tendsto (W.preΨ 7).eval atTop atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg e (by rw [v]; norm_num)
  have hfn : Tendsto (W.Ψ₂Sq.comp (-X)).eval atTop atBot :=
    tendsto_atBot_of_leadingCoeff_nonpos (by rwa [degree_comp_neg_X])
      (by rw [comp_neg_X_leadingCoeff_eq,u,W.natDegree_Ψ₂Sq h₄]; norm_num)
  have hpn : Tendsto ((W.preΨ 7).comp (-X)).eval atTop atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg (by rwa [degree_comp_neg_X])
      (by rw [comp_neg_X_leadingCoeff_eq,v,w]; norm_num)
  obtain ⟨a,ha,ha'⟩ := ((hfn.eventually_lt_atBot 0).and (hpn.eventually_gt_atTop 0)).exists
  obtain ⟨b,hb,hb'⟩ := ((hfp.eventually_gt_atTop 0).and (hpp.eventually_gt_atTop 0)).exists
  rw [eval_comp,eval_neg,eval_X] at ha ha'
  have hn := at_two_torsion W h₁ h₃
  refine ⟨root_on_side W.Ψ₂Sq.continuous (W.preΨ 7).continuous hn ha hb hb',?_⟩
  obtain ⟨x,hx,hx'⟩ := root_on_side W.Ψ₂Sq.continuous.neg (W.preΨ 7).continuous
    (fun r hr => hn r (neg_eq_zero.mp hr)) (neg_neg_of_pos hb) (neg_pos.mpr ha) ha'
  exact ⟨x,hx,neg_pos.mp hx'⟩

end FctCubeSeven.SevenAction

/- Source: Poonen, Schaefer and Stoll, section 6. This proves oddness
for actual elliptic curve torsion by lifting both signs from SevenReal
through the splitting of the seventh division polynomial. -/

namespace FctCubeSeven.SevenAction

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open CubeSeven.XSeven Conjectures.Goldbach.FnsTwistsAtTwoAux Matrix
open scoped Classical ComplexConjugate

theorem conjugation_exists :
    ∃ c : Gal, ∃ j : Kbar →ₐ[ℚ] ℂ, ∀ x : Kbar, j (c x) = conj (j x) := by
  let j : Kbar →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := Kbar) (M := ℂ)
  let _ : Algebra Kbar ℂ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ Kbar ℂ :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let s := Complex.conjAe.restrictScalars ℚ
  exact ⟨s.restrictNormal Kbar, j, fun x => s.restrictNormal_commutes Kbar x⟩

private theorem real_eval (r : ℝ) (p : ℚ[X]) :
    aeval (r : ℂ) p = ((aeval r p : ℝ) : ℂ) :=
  aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) r p

set_option maxHeartbeats 1600000 in
private theorem lift_root (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (j : Kbar →ₐ[ℚ] ℂ) (r : ℝ)
    (hr : ((W.map (algebraMap ℚ ℝ)).preΨ 7).eval r = 0) :
    ∃ x y : Kbar, ∃ h : (EC W).Nonsingular x y,
      (7 : ℕ) • Point.some x y h = 0 ∧
        (2 * j y)^2 = (((W.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval r : ℝ) : ℂ) := by
  rw [map_preΨ,eval_map_algebraMap] at hr
  have hm : (r:ℂ) ∈ (W.preΨ 7).rootSet ℂ := by
    apply mem_rootSet.mpr
    exact ⟨W.preΨ_ne_zero (by norm_num : ((7:ℤ) : ℚ) ≠ 0),
      by rw [real_eval,hr,Complex.ofReal_zero]⟩
  have hs := IsAlgClosed.splits ((W.preΨ 7).map (algebraMap ℚ Kbar))
  rw [← hs.image_rootSet j] at hm
  obtain ⟨x,hx,hjx⟩ := hm
  have h₀ : aeval x (W.preΨ 7) = 0 := (mem_rootSet.mp hx).2
  have e₁ : (EC W).a₁ = 0 := by
    change algebraMap ℚ Kbar W.a₁ = 0
    rw [h₁,map_zero]
  have e₃ : (EC W).a₃ = 0 := by
    change algebraMap ℚ Kbar W.a₃ = 0
    rw [h₃,map_zero]
  let : (EC W).IsElliptic := show (W.map (algebraMap ℚ Kbar)).IsElliptic from inferInstance
  obtain ⟨y,hy⟩ := TorsionCount.exists_point e₁ e₃ x
  refine ⟨x,y,hy,(TorsionCount.smul_eq_zero_iff_ΨSq e₁ e₃ hy 7).mpr ?_,?_⟩
  · change ((W.map (algebraMap ℚ Kbar)).ΨSq 7).eval x = 0
    rw [ΨSq,ite_eq_right (by decide : ¬Even (7:ℤ)),mul_one,map_preΨ,eval_pow,
      eval_map_algebraMap,h₀,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · have h₂ := TorsionCount.Ψ₂Sq_eval_eq e₁ e₃ hy
    change (W.map (algebraMap ℚ Kbar)).Ψ₂Sq.eval x = _ at h₂
    rw [map_Ψ₂Sq,eval_map_algebraMap] at h₂
    rw [map_Ψ₂Sq,eval_map_algebraMap,← real_eval,← hjx,aeval_algHom_apply,h₂,
      map_pow,map_mul,map_ofNat]

private theorem involution_shape (M : OddTrace.Mat (ZMod 7)) (hm : M*M=1)
    (hp : M ≠ 1) (hn : M ≠ -1) : M.trace = 0 ∧ M.det = -1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h₁ := congrFun₂ hm 0 0
  have h₂ := congrFun₂ hm 0 1
  have h₃ := congrFun₂ hm 1 0
  have h₄ := congrFun₂ hm 1 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃ h₄
  have ht : M 0 0 + M 1 1 = 0 := by
    by_contra h
    have b := (mul_eq_zero.mp (show M 0 1 * (M 0 0 + M 1 1) = 0 by
      linear_combination h₂)).resolve_right h
    have c := (mul_eq_zero.mp (show M 1 0 * (M 0 0 + M 1 1) = 0 by
      linear_combination h₃)).resolve_right h
    rw [b,zero_mul,add_zero] at h₁
    rw [c,zero_mul,zero_add] at h₄
    rcases sq_eq_one_iff.mp ((pow_two _).trans h₁) with a|a <;>
      rcases sq_eq_one_iff.mp ((pow_two _).trans h₄) with d|d
    · apply hp
      ext i k
      fin_cases i <;> fin_cases k <;> simp [a,b,c,d]
    · exact h (by rw [a,d,add_neg_cancel])
    · exact h (by rw [a,d,neg_add_cancel])
    · apply hn
      ext i k
      fin_cases i <;> fin_cases k <;> simp [a,b,c,d]
  refine ⟨by rw [trace_fin_two,ht],?_⟩
  rw [det_fin_two]
  linear_combination M 0 0 * ht - h₁

private theorem positive_norm {z : ℂ} {t : ℝ}
    (ht : z^2 = (t:ℂ)) (hz : conj z = z) : 0 ≤ t := by
  have h := Complex.mul_conj z
  rw [hz,← sq,ht] at h
  exact (Complex.ofReal_injective h).symm ▸ Complex.normSq_nonneg _

private theorem negative_norm {z : ℂ} {t : ℝ}
    (ht : z^2 = (t:ℂ)) (hz : conj z = -z) : t ≤ 0 := by
  have h := Complex.mul_conj z
  rw [hz,mul_neg,← sq,ht,← Complex.ofReal_neg] at h
  exact neg_nonneg.mp ((Complex.ofReal_injective h).symm ▸ Complex.normSq_nonneg _)

set_option maxHeartbeats 1600000 in
theorem Realizes.odd {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {ρ : Gal →* OddTrace.Mat (ZMod 7)} (hr : Realizes W ρ)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (c : Gal) (j : Kbar →ₐ[ℚ] ℂ)
    (hc : ∀ x : Kbar, j (c x) = conj (j x)) :
    (ρ c).trace = 0 ∧ (ρ c).det = -1 := by
  have hi : c*c=1 := by
    ext x
    apply j.injective
    change j (c (c x)) = j x
    rw [hc,hc,starRingEnd_self_apply]
  have e₁ : (W.map (algebraMap ℚ ℝ)).a₁ = 0 := by
    change algebraMap ℚ ℝ W.a₁ = 0
    rw [h₁,map_zero]
  have e₃ : (W.map (algebraMap ℚ ℝ)).a₃ = 0 := by
    change algebraMap ℚ ℝ W.a₃ = 0
    rw [h₃,map_zero]
  obtain ⟨⟨a,ha,hpa⟩,⟨b,hb,hnb⟩⟩ := division_signs _ e₁ e₃
  obtain ⟨e,he⟩ := hr
  apply involution_shape _ (by rw [← map_mul,hi,map_one])
  · intro h
    obtain ⟨x,y,hy,ht,hu⟩ := lift_root W h₁ h₃ j b hb
    obtain ⟨v,hv⟩ := e.surjective ⟨Point.some x y hy,ht⟩
    have H := he c v
    rw [h,one_mulVec,hv] at H
    have hy' : y = c y := (Point.some.inj H).2
    exact hnb.not_ge (positive_norm hu (by rw [map_mul,map_ofNat,← hc,← hy']))
  · intro h
    obtain ⟨x,y,hy,ht,hu⟩ := lift_root W h₁ h₃ j a ha
    obtain ⟨v,hv⟩ := e.surjective ⟨Point.some x y hy,ht⟩
    have H := he c v
    rw [h,neg_mulVec,one_mulVec,map_neg,hv] at H
    change -Point.some x y hy = Point.map (W' := W.toAffine) c.toAlgHom (Point.some x y hy) at H
    rw [Point.neg_some,Point.map_some] at H
    have hy' : (EC W).negY x y = c y := (Point.some.inj H).2
    have hcy : c y = -y := by
      rw [← hy',Affine.negY]
      change -y - algebraMap ℚ Kbar W.a₁ * x - algebraMap ℚ Kbar W.a₃ = -y
      rw [h₁,h₃,map_zero,zero_mul,sub_zero,sub_zero]
    exact hpa.not_ge (negative_norm hu (by rw [map_mul,map_ofNat,← hc,hcy,map_neg,mul_neg]))

end FctCubeSeven.SevenAction

/-!
Poonen, Schaefer and Stoll, sections 4 and 6. We pass from equal
traces on a dense set to an isomorphism on the actual geometric
seven torsion. The determinant sign is with respect to the supplied
bases. Interpreting it as a pairing sign requires compatible bases.
-/
namespace FctCubeSeven.SevenAction

open CubeSeven.XSeven WeierstrassCurve WeierstrassCurve.Affine Matrix
open scoped Classical

variable {W W' : WeierstrassCurve ℚ} {ρ σ : Gal →* OddTrace.Mat (ZMod 7)}

theorem normalized_intertwiner (hi : Irred ρ)
    (he : ∀ g, (ρ g).trace = (σ g).trace)
    (c : Gal) (ht : (ρ c).trace = 0) (hd : (ρ c).det = -1) (hd' : (σ c).det = -1) :
    ∃ T : OddTrace.Mat (ZMod 7), (T.det = 1 ∨ T.det = -1) ∧
      ∀ g, T * ρ g = σ g * T := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨U,hu,e⟩ := OddTrace.trace_intertwiner
    (by decide : (2 : ZMod 7) ≠ 0) (ρ := ρ) (σ := σ) hi he c ht hd hd'
  have units : ∀ d : ZMod 7, d ≠ 0 → ∃ x : ZMod 7,
      x^2 * d = 1 ∨ x^2 * d = -1 := by decide +kernel
  obtain ⟨x,hx⟩ := units U.det hu.ne_zero
  refine ⟨x • U,?_,?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact hx
  intro g
  rw [smul_mul_assoc, e, mul_smul_comm]

noncomputable def act (W : WeierstrassCurve ℚ) (g : Gal) (P : tors W) : tors W :=
  ⟨Point.map (W' := W.toAffine) g.toAlgHom P.val, by
    change (7 : ℕ) • Point.map (W' := W.toAffine) g.toAlgHom P.val = 0
    rw [← map_nsmul, show (7 : ℕ) • P.val = 0 from P.property, map_zero]⟩

theorem geometric_of_matrix (hr : Realizes W ρ) (hs : Realizes W' σ)
    (T : OddTrace.Mat (ZMod 7)) (ht : T.det = 1 ∨ T.det = -1)
    (hT : ∀ g, T * ρ g = σ g * T) :
    ∃ f : tors W ≃+ tors W', ∀ (g : Gal) (P : tors W),
      (f (act W g P)).val = Point.map (W' := W'.toAffine) g.toAlgHom (f P).val := by
  obtain ⟨e,he⟩ := hr
  obtain ⟨e',he'⟩ := hs
  have hu : IsUnit T := by
    apply (Matrix.isUnit_iff_isUnit_det T).mpr
    rcases ht with h | h
    · rw [h]; exact isUnit_one
    · rw [h]; exact isUnit_one.neg
  let t : V →+ V := (Matrix.toLin' T).toAddMonoidHom
  have hb : Function.Bijective t :=
    ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let u := AddEquiv.ofBijective t hb
  refine ⟨e.symm.trans (u.trans e'), ?_⟩
  intro g P
  obtain ⟨v,rfl⟩ := e.surjective P
  have hm : act W g (e v) = e (ρ g *ᵥ v) := Subtype.ext (he g v).symm
  rw [hm]
  simp only [AddEquiv.trans_apply, e.symm_apply_apply]
  change (e' (T *ᵥ (ρ g *ᵥ v))).val =
    Point.map (W' := W'.toAffine) g.toAlgHom (e' (T *ᵥ v)).val
  rw [mulVec_mulVec, hT, ← mulVec_mulVec, he']


theorem geometric_of_dense (hr : Realizes W ρ) (hs : Realizes W' σ)
    (hi : Irred ρ) {D : Set Gal} (hD : Dense D)
    (he : ∀ g ∈ D, (ρ g).trace = (σ g).trace)
    (c : Gal) (ht : (ρ c).trace = 0) (hd : (ρ c).det = -1) (hd' : (σ c).det = -1) :
    ∃ f : tors W ≃+ tors W', ∀ (g : Gal) (P : tors W),
      (f (act W g P)).val = Point.map (W' := W'.toAffine) g.toAlgHom (f P).val := by
  obtain ⟨T,hT,hg⟩ := normalized_intertwiner hi (trace_of_dense hr hs hD he) c ht hd hd'
  exact geometric_of_matrix hr hs T hT hg

theorem no_sqrt_thirteen {R : Type*} [Ring R] (x : R) (hx : x^2 = 13) :
    ¬Nonempty (R →+* ZMod 7) := by
  rintro ⟨f⟩
  have hf := congrArg f hx
  rw [map_pow,map_ofNat] at hf
  exact (show ∀ a : ZMod 7, a^2 ≠ 13 by decide +kernel) (f x) hf

end FctCubeSeven.SevenAction

/-!
Poonen, Schaefer and Stoll, section 6. The reference model need
not be short. Its trace determines its determinant at conjugation.
We identify the genuine groups of geometric points without imposing
an extra condition on the reference curve.
-/
namespace FctCubeSeven.SevenAction
open CubeSeven.XSeven WeierstrassCurve WeierstrassCurve.Affine Matrix
open scoped Classical ComplexConjugate

theorem det_neg_of_traceless_involution (M : OddTrace.Mat (ZMod 7))
    (hh : M * M = 1) (ht : M.trace = 0) : M.det = -1 := by
  have h := congrArg (fun N : OddTrace.Mat (ZMod 7) => N 0 0) hh
  change (M * M) 0 0 = (1 : OddTrace.Mat (ZMod 7)) 0 0 at h
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
  rw [trace, Fin.sum_univ_two] at ht
  change M 0 0 + M 1 1 = 0 at ht
  rw [det_fin_two]
  linear_combination M 0 0 * ht - h

theorem frey_iso_of_traces {a b c : ℤ} (h : Signed a b c)
    {W : WeierstrassCurve ℚ} {ρ σ : Gal →* OddTrace.Mat (ZMod 7)}
    (hr : Realizes (frey a b) ρ) (hs : Realizes W σ)
    (he : ∀ g, (ρ g).trace = (σ g).trace) :
    ∃ f : tors (frey a b) ≃+ tors W, ∀ (g : Gal) (P : tors (frey a b)),
      (f (act (frey a b) g P)).val = Point.map (W' := W.toAffine) g.toAlgHom (f P).val := by
  let := frey_good h
  obtain ⟨u,j,hj⟩ := conjugation_exists
  have huu : u * u = 1 := by
    ext x
    apply j.injective
    change j (u (u x)) = j x
    rw [hj,hj,starRingEnd_self_apply]
  have hi := noLine_of_realizes (frey a b) (no_stable h) hr
  obtain ⟨ht,hd⟩ := hr.odd rfl rfl u j hj
  have hd' := det_neg_of_traceless_involution (σ u)
    (by rw [← map_mul,huu,map_one]) ((he u).symm.trans ht)
  obtain ⟨T,hT,hg⟩ := normalized_intertwiner hi he u ht hd hd'
  exact geometric_of_matrix hr hs T hT hg

end FctCubeSeven.SevenAction

/- Poonen, Schaefer, Stoll, Twists of X(7) and primitive solutions to x²+y³=z⁷,
   Duke Math. J. 137 (2007), Lemma 4.6. An integral simultaneous construction
   of the small-prime models, without a conductor or modularity assumption. -/

namespace FctCubeSeven

private theorem small_scales (c : ℤ) :
    ∃ m r : ℤ, m * r = 12 ∧ m ∣ c ^ 2 ∧ IsCoprime r c ∧
      ((m = 1 ∨ m = 3) ∨ ((m = 4 ∨ m = 12) ∧ 2 ∣ c)) := by
  by_cases h2 : 2 ∣ c
  · have h4 : 4 ∣ c ^ 2 := by
      obtain ⟨k, hk⟩ := h2
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    by_cases h3 : 3 ∣ c
    · refine ⟨12, 1, by norm_num, ?_, isCoprime_one_left, .inr ⟨.inr rfl, h2⟩⟩
      have h43 : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
      exact h43.mul_dvd h4 (dvd_pow h3 (by decide : 2 ≠ 0))
    · have hp : Prime (3 : ℤ) := by norm_num
      exact ⟨4, 3, by norm_num, h4, hp.coprime_iff_not_dvd.mpr h3,
        .inr ⟨.inl rfl, h2⟩⟩
  · have hp : Prime (2 : ℤ) := by norm_num
    have h4 : IsCoprime (4 : ℤ) c :=
      show IsCoprime ((2 : ℤ) ^ 2) c from (hp.coprime_iff_not_dvd.mpr h2).pow_left
    by_cases h3 : 3 ∣ c
    · exact ⟨3, 4, by norm_num, dvd_pow h3 (by decide), h4, .inl (.inr rfl)⟩
    · have hq : Prime (3 : ℤ) := by norm_num
      exact ⟨1, 12, by norm_num, one_dvd _, h4.mul_left (hq.coprime_iff_not_dvd.mpr h3),
        .inl (.inl rfl)⟩

private theorem small_translation {a b c m : ℤ} (he : a ^ 2 + b ^ 3 = c ^ 7)
    (h : IsCoprime b c) (hd : m ^ 3 ∣ c ^ 7) :
    ∃ t : ℤ, m ^ 3 ∣ t ^ 2 + b ∧ m ^ 3 ∣ t ^ 3 + 3 * b * t - 2 * a := by
  have hb : IsCoprime b (m ^ 3) :=
    (show IsCoprime b (c ^ 7) from h.pow_right).of_isCoprime_of_dvd_right hd
  have hb2 : IsCoprime (m ^ 3) (b ^ 2) := hb.symm.pow_right
  obtain ⟨u, v, huv⟩ := hb
  let t := a * u
  have ht : m ^ 3 ∣ t * b - a := by
    refine ⟨-(a * v), ?_⟩
    dsimp [t]
    linear_combination a * huv
  have ht2 : m ^ 3 ∣ t ^ 2 + b := by
    apply hb2.dvd_of_dvd_mul_left
    rw [show b ^ 2 * (t ^ 2 + b) = (t * b - a) * (t * b + a) + c ^ 7 by
      linear_combination he]
    exact dvd_add (ht.mul_right _) hd
  refine ⟨t, ht2, ?_⟩
  rw [show t ^ 3 + 3 * b * t - 2 * a = t * (t ^ 2 + b) + 2 * (t * b - a) by ring]
  exact dvd_add (ht2.mul_left _) (ht.mul_left _)

private theorem small_linear {b c m t : ℤ} (h : IsCoprime b c)
    (hm : (m = 1 ∨ m = 3) ∨ ((m = 4 ∨ m = 12) ∧ 2 ∣ c))
    (ht : m ^ 3 ∣ t ^ 2 + b) :
    ∃ (s q d : ℤ), s ^ 2 = 1 ∧ m * (q ^ 2 + 4 * d) = 12 * (s * t) := by
  rcases hm with (rfl | rfl) | ⟨hm, h2⟩
  · exact ⟨1, 0, 3 * t, by norm_num, by ring⟩
  · exact ⟨1, 0, t, by norm_num, by ring⟩
  have hodd : ¬ 2 ∣ t := by
    intro h2t
    have h2m : (2 : ℤ) ∣ m := by omega
    have h2tb : (2 : ℤ) ∣ t ^ 2 + b :=
      dvd_trans (dvd_pow h2m (by decide : 3 ≠ 0)) ht
    have h2tt : (2 : ℤ) ∣ t ^ 2 := dvd_pow h2t (by decide)
    have h2b : (2 : ℤ) ∣ b := by omega
    have hp : Prime (2 : ℤ) := by norm_num
    exact hp.coprime_iff_not_dvd.mp (h.of_isCoprime_of_dvd_left h2b) h2
  rcases hm with rfl | rfl
  · rcases (show 4 ∣ 3 * t - 1 ∨ 4 ∣ -(3 * t) - 1 by omega) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨1, 1, k, by norm_num, by linear_combination -4 * hk⟩
    · exact ⟨-1, 1, k, by norm_num, by linear_combination -4 * hk⟩
  · rcases (show 4 ∣ t - 1 ∨ 4 ∣ -t - 1 by omega) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨1, 1, k, by norm_num, by linear_combination -12 * hk⟩
    · exact ⟨-1, 1, k, by norm_num, by linear_combination -12 * hk⟩

private theorem small_invariants {a b m r s t : ℤ} {E : WeierstrassCurve ℤ}
    (hm : m * r = 12) (hs : s ^ 2 = 1)
    (h2 : m * E.b₂ = 12 * (s * t))
    (h4 : m ^ 2 * E.b₄ = 6 * (t ^ 2 + b))
    (h6 : m ^ 3 * E.b₆ = 4 * s * (t ^ 3 + 3 * b * t - 2 * a)) :
    E.c₄ = -(r ^ 2) * b ∧ E.c₆ = s * r ^ 3 * a := by
  have hm0 : m ≠ 0 := by intro e; rw [e, zero_mul] at hm; norm_num at hm
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hm0)
    rw [WeierstrassCurve.c₄, show m ^ 2 * (E.b₂ ^ 2 - 24 * E.b₄) =
      (m * E.b₂) ^ 2 - 24 * (m ^ 2 * E.b₄) by ring,
      show m ^ 2 * (-(r ^ 2) * b) = -((m * r) ^ 2) * b by ring, h2, h4, hm]
    linear_combination 144 * t ^ 2 * hs
  · apply mul_left_cancel₀ (pow_ne_zero 3 hm0)
    rw [WeierstrassCurve.c₆,
      show m ^ 3 * (-E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆) =
        -(m * E.b₂) ^ 3 + 36 * (m * E.b₂) * (m ^ 2 * E.b₄) -
          216 * (m ^ 3 * E.b₆) by ring,
      show m ^ 3 * (s * r ^ 3 * a) = s * (m * r) ^ 3 * a by ring, h2, h4, h6, hm]
    linear_combination -1728 * s * t ^ 3 * hs

theorem small_prime_model (a b c : ℤ) (he : a ^ 2 + b ^ 3 = c ^ 7)
    (h : Nat.Coprime b.natAbs c.natAbs) (hc : c ≠ 0) :
    ∃ (m r s : ℤ) (E : WeierstrassCurve ℤ), m * r = 12 ∧ m ∣ c ^ 2 ∧ s ^ 2 = 1 ∧
      E.c₄ = -(r ^ 2) * b ∧ E.c₆ = s * r ^ 3 * a ∧
      m ^ 3 * E.Δ = -(r ^ 3) * c ^ 7 ∧ c ∣ E.Δ ∧ E.Δ ≠ 0 ∧ IsCoprime E.c₄ c ∧
      ∃ hE : (E.map (Int.castRingHom ℚ)).IsElliptic,
        letI := hE
        (E.map (Int.castRingHom ℚ)).j = 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 := by
  have hb : IsCoprime b c := Int.isCoprime_iff_nat_coprime.mpr h
  obtain ⟨m, r, hm, hmc, hr, hcases⟩ := small_scales c
  have hm0 : m ≠ 0 := by intro e; rw [e, zero_mul] at hm; norm_num at hm
  have hr0 : r ≠ 0 := by intro e; rw [e, mul_zero] at hm; norm_num at hm
  have hd6 : m ^ 3 ∣ c ^ 6 := by
    rw [show c ^ 6 = (c ^ 2) ^ 3 by ring]
    exact pow_dvd_pow_of_dvd hmc _
  have hd7 : m ^ 3 ∣ c ^ 7 := by
    rw [show c ^ 7 = c ^ 6 * c by ring]
    exact hd6.mul_right _
  obtain ⟨t, ht2, ht3⟩ := small_translation he hb hd7
  obtain ⟨s, q, d, hs, h2⟩ := small_linear hb hcases ht2
  obtain ⟨u, hu⟩ := ht2
  obtain ⟨v, hv⟩ := ht3
  let E : WeierstrassCurve ℤ := ⟨q, d, 0, 3 * m * u, s * v⟩
  have h4 : m ^ 2 * E.b₄ = 6 * (t ^ 2 + b) := by
    simp only [WeierstrassCurve.b₄, E]
    linear_combination -6 * hu
  have h6 : m ^ 3 * E.b₆ = 4 * s * (t ^ 3 + 3 * b * t - 2 * a) := by
    simp only [WeierstrassCurve.b₆, E]
    linear_combination -4 * s * hv
  obtain ⟨hc4, hc6⟩ := small_invariants hm hs (E := E) h2 h4 h6
  have hD : 1728 * E.Δ = -(r ^ 6) * c ^ 7 := by
    rw [E.c_relation, hc4, hc6]
    linear_combination -r ^ 6 * he - r ^ 6 * a ^ 2 * hs
  have hD' : m ^ 3 * E.Δ = -(r ^ 3) * c ^ 7 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hr0)
    rw [show r ^ 3 * (m ^ 3 * E.Δ) = (m * r) ^ 3 * E.Δ by ring, hm]
    linear_combination hD
  have hd : c ∣ E.Δ := by
    obtain ⟨k, hk⟩ := hd6
    refine ⟨-(r ^ 3) * k, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hm0)
    rw [hD']
    linear_combination -(r ^ 3) * c * hk
  have hD0 : E.Δ ≠ 0 := by
    intro e
    have hn := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hr0)) (pow_ne_zero 7 hc)
    exact hn (by rw [← hD', e, mul_zero])
  have hcop : IsCoprime E.c₄ c := by
    rw [hc4]
    exact (show IsCoprime (r ^ 2) c from hr.pow_left).neg_left.mul_left hb
  have hE : (E.map (Int.castRingHom ℚ)).IsElliptic := by
    constructor
    rw [WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
    change (E.Δ : ℚ) ≠ 0
    exact_mod_cast hD0
  refine ⟨m, r, s, E, hm, hmc, hs, hc4, hc6, hD', hd, hD0, hcop, hE, ?_⟩
  have hj : E.c₄ ^ 3 * c ^ 7 = 1728 * b ^ 3 * E.Δ := by
    rw [hc4]
    linear_combination -b ^ 3 * hD
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄]
  change (E.Δ : ℚ)⁻¹ * (E.c₄ : ℚ) ^ 3 = 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7
  have hdq : (E.Δ : ℚ) ≠ 0 := by exact_mod_cast hD0
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [inv_mul_eq_div]
  exact (div_eq_div_iff hdq (pow_ne_zero _ hcq)).mpr (by exact_mod_cast hj)

end FctCubeSeven

/-!
Explicit elliptic covers of the fourth and sixth plane quartics from
Poonen, Schaefer and Stoll, Table 2. The exceptional fibres are computed
over the rationals. The open parts are equivalent to a cube condition
and a pair of square conditions, not to unconstrained elliptic points.
-/
namespace FctCubeSeven

private theorem no_cube_seven (a : ℚ) : a^3 ≠ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  have e := congrArg (padicValRat 7) h
  rw [padicValRat.pow, show padicValRat 7 7 = 1 by
    simpa using padicValRat.self (p := 7) (by decide)] at e
  norm_num at e
  omega

private theorem no_square_three (a : ℚ) : a^2 ≠ 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  have e := congrArg (padicValRat 3) h
  rw [padicValRat.pow, show padicValRat 3 3 = 1 by
    simpa using padicValRat.self (p := 3) (by decide)] at e
  norm_num at e
  omega

def E4 (X Y : ℚ) : Prop := Y^2 = X^3 - 315*X + 2646
def E6 (X Y : ℚ) : Prop := Y^2 = X^3 + 42*X^2 - 7*X

def Fibre4 : Prop :=
  ∃ X Y w : ℚ, X ≠ 7 ∧ w ≠ 0 ∧ E4 X Y ∧ Y - 3*X + 49 = 56*w^3

def Fibre6 : Prop :=
  ∃ T Y w : ℚ, T ≠ 0 ∧ T^2 ≠ 1 ∧ E6 (T^2) Y ∧ Y = T*(12*w^2 - 6*T)

theorem open_four :
    (∃ x y z : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Quartic 3 x y z = 0) ↔ Fibre4 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    change 7*x^3*z + 3*x^2*y^2 - 3*x*y*z^2 + y^3*z - z^4 = 0 at h
    refine ⟨7+28*x*z/y^2, 28*(-1+3*x*z/y^2+2*(z/y)^3), z/y, ?_, div_ne_zero hz hy, ?_, ?_⟩
    · intro e
      have e' : 28*x*z/y^2 = 0 := by linarith
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hx) hz) (pow_ne_zero 2 hy) e'
    · unfold E4
      field_simp
      linear_combination -3136*z^2*h
    · ring
  · rintro ⟨X,Y,w,hX,hw,h,hY⟩
    refine ⟨(X-7)/(28*w),1,w,div_ne_zero (sub_ne_zero.mpr hX)
      (mul_ne_zero (by decide) hw),one_ne_zero,hw,?_⟩
    change 7*((X-7)/(28*w))^3*w + 3*((X-7)/(28*w))^2*1^2 -
      3*((X-7)/(28*w))*1*w^2 + 1^3*w - w^4 = 0
    unfold E4 at h
    rw [show Y = 3*X-49+56*w^3 by linarith only [hY]] at h
    field_simp
    linear_combination -7*h

theorem open_six :
    (∃ x y z : ℚ, y ≠ 0 ∧ x ≠ 0 ∧ x+y ≠ 0 ∧ Quartic 5 x y z = 0) ↔ Fibre6 := by
  constructor
  · rintro ⟨x,y,z,hy,hx,hxy,h⟩
    change x^4+2*x^3*y+3*x^2*y^2+2*x*y^3+18*x*y*z^2+9*y^2*z^2-9*z^4 = 0 at h
    let T := (2*x+y)/y
    let w := z/y
    have e : (12*w^2-6*T)^2 = T^4+42*T^2-7 := by
      unfold w T
      field_simp
      linear_combination -16*h
    refine ⟨T,T*(12*w^2-6*T),w,?_,?_,?_,rfl⟩
    · intro ht
      rw [ht] at e
      nlinarith [sq_nonneg (12*w^2)]
    · intro ht
      unfold T at ht
      field_simp at ht
      apply mul_ne_zero hx hxy
      linear_combination ht / 4
    · unfold E6
      linear_combination T^2*e
  · rintro ⟨T,Y,w,hT,ht,h,rfl⟩
    have e : (12*w^2-6*T)^2 = T^4+42*T^2-7 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hT)
      unfold E6 at h
      linear_combination h
    refine ⟨(T-1)/2,1,w,one_ne_zero,?_,?_,?_⟩
    · intro h0
      apply ht
      rw [show T = 1 by linarith only [h0]]
      norm_num
    · intro h0
      apply ht
      rw [show T = -1 by linarith only [h0]]
      norm_num
    · change ((T-1)/2)^4+2*((T-1)/2)^3*1+3*((T-1)/2)^2*1^2+2*((T-1)/2)*1^3+
        18*((T-1)/2)*1*w^2+9*1^2*w^2-9*w^4 = 0
      linear_combination -e / 16

theorem fourth_fibres {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : Quartic 3 x y z = 0) : KnownPoint 3 x y z ∨ Fibre4 := by
  have he : 7*x^3*z + 3*x^2*y^2 - 3*x*y*z^2 + y^3*z - z^4 = 0 := h
  by_cases hz : z = 0
  · subst z
    have hm : x^2*y^2 = 0 := by linarith
    rcases mul_eq_zero.mp hm with hx | hy
    · have hx' := eq_zero_of_pow_eq_zero hx
      subst x
      have hy : y ≠ 0 := by simpa using hn
      exact Or.inl ⟨0,1,0,(0,1),by decide +kernel,y,hy,by ring,by ring,by ring⟩
    · have hy' := eq_zero_of_pow_eq_zero hy
      subst y
      have hx : x ≠ 0 := by simpa using hn
      exact Or.inl ⟨1,0,0,(0,1),by decide +kernel,x,hx,by ring,by ring,by ring⟩
  by_cases hx : x = 0
  · subst x
    have hyz : y = z := by
      apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
      apply mul_right_cancel₀ hz
      linear_combination he
    subst y
    exact Or.inl ⟨0,1,1,(-64000,9),by decide +kernel,z,hz,by ring,by ring,by ring⟩
  by_cases hy : y = 0
  · subst y
    exfalso
    apply no_cube_seven (z/x)
    field_simp
    apply mul_right_cancel₀ hz
    linear_combination -he
  exact Or.inr (open_four.mp ⟨x,y,z,hx,hy,hz,h⟩)

theorem sixth_fibres {x y z : ℚ} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : Quartic 5 x y z = 0) : KnownPoint 5 x y z ∨ Fibre6 := by
  have he : x^4+2*x^3*y+3*x^2*y^2+2*x*y^3+18*x*y*z^2+9*y^2*z^2-9*z^4 = 0 := h
  have hy : y ≠ 0 := by
    intro hy
    subst y
    have hp : (x^2-3*z^2)*(x^2+3*z^2) = 0 := by linear_combination he
    have hq : x^2+3*z^2 ≠ 0 := by
      intro hq
      have hx : x = 0 := by nlinarith [sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg x]
      simp [hx,hz] at hn
    have hx := (mul_eq_zero.mp hp).resolve_right hq
    have hz : z ≠ 0 := fun e => hq (by rw [e] at hx ⊢; linarith)
    apply no_square_three (x/z)
    field_simp
    linear_combination hx
  by_cases hx : x = 0
  · subst x
    have e : z^2 * ((y-z)*(y+z)) = 0 := by linear_combination he / 9
    rcases mul_eq_zero.mp e with hz | hz
    · have hz' := eq_zero_of_pow_eq_zero hz
      subst z
      exact Or.inl ⟨0,1,0,(1,1),by decide +kernel,y,hy,by ring,by ring,by ring⟩
    rcases mul_eq_zero.mp hz with e | e
    · have e' : z = y := by linarith
      subst z
      exact Or.inl ⟨0,1,1,(794537372728,235260548044817),by decide +kernel,y,hy,by ring,by ring,by ring⟩
    · have e' : z = -y := by linarith
      subst z
      exact Or.inl ⟨0,1,-1,(794537372728,235260548044817),by decide +kernel,y,hy,by ring,by ring,by ring⟩
  by_cases hxy : x+y = 0
  · have ey : y = -x := by linarith
    subst y
    have e : z^2 * (x^2+z^2) = 0 := by linear_combination -he / 9
    have hz : z = 0 := by
      rcases mul_eq_zero.mp e with h | h
      · exact eq_zero_of_pow_eq_zero h
      · nlinarith [sq_nonneg x]
    subst z
    exact Or.inl ⟨1,-1,0,(1,1),by decide +kernel,x,hx,by ring,by ring,by ring⟩
  exact Or.inr (open_six.mp ⟨x,y,z,hy,hx,hxy,h⟩)

end FctCubeSeven

/-!
Disc estimates for the Chabauty step in Poonen, Schaefer and Stoll,
§12. The integral of a differential with a unit constant term has
exactly the norm of the local parameter in an odd prime residue disc.
A difference of two primitives with equal reduced derivatives cannot
cancel an offset of valuation one. No Jacobian rank assertion is used.
-/
namespace FctCubeSeven.Coleman

variable {p : ℕ} [hp : Fact p.Prime]

theorem den_bound (hp3 : 2 < p) (n : ℕ) :
    ‖((n+2 : ℕ) : ℚ_[p])‖⁻¹ ≤ (p : ℝ)^n := by
  have hm : multiplicity p (n+2) ≤ n := by
    rcases lt_trichotomy p (n+2) with h | h | h
    · have := multiplicity_add_le_self h
      omega
    · rw [← h, Nat.Prime.multiplicity_self]
      omega
    · rw [multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) h)]
      exact Nat.zero_le _
  have hz : ((n+2 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← Rat.cast_natCast,Padic.eq_padicNorm,padicNorm.eq_zpow_of_ne_zero hz,
      padicValRat.of_nat,zpow_neg,zpow_natCast,Rat.cast_inv,Rat.cast_pow,
      Rat.cast_natCast,inv_inv]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hm

noncomputable def term (a : ℕ → ℚ_[p]) (t : ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  a n * t^(n+1) / ((n+1 : ℕ) : ℚ_[p])

theorem disc_bound {t : ℚ_[p]} (ht : ‖t‖ < 1) : ‖t‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one t 0).mp (by simpa using ht)

theorem tail_bound (hp3 : 2 < p) {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ 1)
    {t : ℚ_[p]} (ht : ‖t‖ < 1) :
    ‖∑' n : ℕ, term a t (n+1)‖ ≤ ‖t‖^2 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have het : ‖t‖ * (p : ℝ) ≤ 1 := by
    simpa only [one_div] using (le_div_iff₀ hp0).mp (by simpa only [one_div] using disc_bound ht)
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  change ‖a (n+1) * t^(n+2) / ((n+2 : ℕ) : ℚ_[p])‖ ≤ _
  rw [norm_div,norm_mul,norm_pow,div_eq_mul_inv]
  calc
    _ ≤ 1 * ‖t‖^(n+2) * (p : ℝ)^n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (ha _) (by positivity))
        (den_bound hp3 n) (by positivity) (by positivity)
    _ = ‖t‖^2 * (‖t‖ * (p : ℝ))^n := by rw [pow_add,mul_pow]; ring
    _ ≤ ‖t‖^2 := mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (by positivity) het)

theorem primitive_norm (hp3 : 2 < p) {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ 1)
    (h₀ : ‖a 0‖ = 1) {t u : ℚ_[p]} (ht : ‖t‖ < 1) (hs : HasSum (term a t) u) :
    ‖u‖ = ‖t‖ := by
  by_cases ht0 : t = 0
  · subst t
    have hu : u = 0 := by simpa [term] using hs.tsum_eq.symm
    rw [hu]
  have he : term a t 0 + ∑' n : ℕ, term a t (n+1) = u :=
    hs.summable.tsum_eq_zero_add.symm.trans hs.tsum_eq
  have h0 : ‖term a t 0‖ = ‖t‖ := by simp [term,norm_mul,h₀]
  have hsmall : ‖u - term a t 0‖ < ‖term a t 0‖ := by
    rw [← he,add_sub_cancel_left,h0]
    exact (tail_bound hp3 ha ht).trans_lt (by
      rw [sq]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ht0) ht)
  exact (Padic.norm_eq_of_norm_sub_lt_right hsmall).trans h0

theorem unique_zero (hp3 : 2 < p) {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ 1)
    (h₀ : ‖a 0‖ = 1) {t : ℚ_[p]} (ht : ‖t‖ < 1) (hs : HasSum (term a t) 0) :
    t = 0 := by
  exact norm_eq_zero.mp ((primitive_norm hp3 ha h₀ ht hs).symm.trans norm_zero)

theorem offset_excluded (hp3 : 2 < p) {a : ℕ → ℚ_[p]} (ha : ∀ n, ‖a n‖ ≤ 1)
    (h₀ : ‖a 0‖ < 1) {t u : ℚ_[p]} (ht : ‖t‖ < 1) (hu : ‖u‖ = (p : ℝ)⁻¹)
    (hs : HasSum (term a t) u) : False := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hi : 0 < (p : ℝ)⁻¹ := by positivity
  have he : term a t 0 + ∑' n : ℕ, term a t (n+1) = u :=
    hs.summable.tsum_eq_zero_add.symm.trans hs.tsum_eq
  have hfirst : ‖term a t 0‖ < (p : ℝ)⁻¹ := by
    simp only [term,Nat.zero_add,pow_one,Nat.cast_one,div_one,norm_mul]
    exact (mul_le_mul_of_nonneg_left (disc_bound ht) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hi h₀)
  have hrest : ‖∑' n : ℕ, term a t (n+1)‖ < (p : ℝ)⁻¹ := by
    refine (tail_bound hp3 ha ht).trans_lt ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (disc_bound ht) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hi ht)
  have hlt := (Padic.nonarchimedean (term a t 0) (∑' n : ℕ, term a t (n+1))).trans_lt
    (max_lt hfirst hrest)
  rw [he,hu] at hlt
  exact (lt_irrefl _ hlt)

end FctCubeSeven.Coleman

/- The three dimensional Minkowski convex body estimate used to shorten
a column of an integral model of a twist of the Klein quartic. This
uses a ball and does not require the optimal Hermite constant. -/

namespace FctCubeSeven.HK

open Matrix MeasureTheory Set
open scoped ENNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem radius_volume {d r : ℝ} (hd : |d|^4 = 432)
    (hr : 0 < r) (hr4 : r^4 = 18) : |d| * 8 < r^3*(Real.pi*4/3) := by
  have hp : 96 < Real.pi^4 := calc
    _ < (3.14:ℝ)^4 := by norm_num
    _ < _ := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide)
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  calc
    (|d| * 8)^4 = 432*8^4 := by rw [mul_pow,hd]
    _ = (18:ℝ)^3*(4/3)^4*96 := by norm_num
    _ < (18:ℝ)^3*(4/3)^4*Real.pi^4 := mul_lt_mul_of_pos_left hp (by positivity)
    _ = (18:ℝ)^3*(Real.pi*4/3)^4 := by ring
    _ = (r^3*(Real.pi*4/3))^4 := by
      rw [mul_pow,← pow_mul,show (3*4:ℕ)=4*3 by decide,pow_mul,hr4]

theorem short_lattice (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.det^4=432) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ (∑ i, ((M *ᵥ (fun j => (v j : ℝ))) i)^2)^2 < 18 := by
  classical
  have hd : M.det ≠ 0 := by
    intro e
    rw [e] at h
    norm_num at h
  let O := EuclideanSpace.basisFun (Fin 3) ℝ
  let b0 : Module.Basis (Fin 3) ℝ E3 := O.toBasis
  let U := M.toLinearEquiv b0 (isUnit_iff_ne_zero.mpr hd)
  let b := b0.map U
  have hdet : b0.det b = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change b0.repr (M.toLin b0 b0 (b0 j)) i = M i j
    rw [← LinearMap.toMatrix_apply,LinearMap.toMatrix_toLin]
  have h0 : volume (ZSpan.fundamentalDomain b0) = 1 := calc
    _ = volume (parallelepiped b0) := measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b0 volume)
    _ = 1 := O.volume_parallelepiped
  have hvol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |M.det| := by
    rw [ZSpan.measure_fundamentalDomain b volume b0,hdet,h0,mul_one]
  let r := Real.sqrt (Real.sqrt 18)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = Real.sqrt 18 := Real.sq_sqrt (Real.sqrt_nonneg 18)
  have hr4 : r^4=18 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hr2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)]
  have hv : volume (ZSpan.fundamentalDomain b) * 2^Module.finrank ℝ E3 <
      volume (Metric.ball (0:E3) r) := by
    rw [hvol,finrank_euclideanSpace_fin,EuclideanSpace.volume_ball_fin_three,
      show (2:ℝ≥0∞)^3=ENNReal.ofReal (8:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    apply radius_volume _ hr hr4
    rw [← abs_pow,h]
    norm_num
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    (b.restrictScalars ℤ).repr.injective.countable
  obtain ⟨x,hx0,hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume)
    (fun z hz => by simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hz)
    (convex_ball (0:E3) r) hv
  choose v hv using (b.mem_span_iff_repr_mem ℤ (x:E3)).mp x.property
  have hv' (j : Fin 3) : (v j : ℝ) = b.repr (x:E3) j := hv j
  have hv0 : v ≠ 0 := by
    intro e
    apply hx0
    apply Subtype.ext
    apply b.repr.injective
    ext i
    rw [← hv' i,e]
    simp
  have hrp : (fun j => (v j:ℝ)) = (b0.repr (U.symm (x:E3)) : Fin 3 → ℝ) := by
    funext j
    simpa only [b,Module.Basis.map_repr,LinearEquiv.trans_apply] using hv' j
  have hxx : (b0.repr (x:E3) : Fin 3 → ℝ) = M *ᵥ (fun j => (v j:ℝ)) := by
    rw [hrp,← Matrix.repr_toLin b0 b0 M]
    change (b0.repr (x:E3) : Fin 3 → ℝ) = b0.repr (U (U.symm (x:E3)))
    rw [U.apply_symm_apply]
  have he (j : Fin 3) : (x:E3) j = (M *ᵥ (fun i => (v i:ℝ))) j := by
    simpa only [b0,O,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr] using congrFun hxx j
  have hh : ‖(x:E3)‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have hb := pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)
  rw [hr4,show ‖(x:E3)‖^4 = (‖(x:E3)‖^2)^2 by ring,EuclideanSpace.real_norm_sq_eq] at hb
  exact ⟨v,hv0,by simpa only [he] using hb⟩

theorem short_lattice_five (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.det^4=432)
    (value : (Fin 3 → ℤ) → ℤ)
    (hv : ∀ v : Fin 3 → ℤ, (3:ℝ) * |(value v : ℝ)| ≤
      (∑ i, ((M *ᵥ (fun j => (v j : ℝ))) i)^2)^2) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ |value v| ≤ 5 := by
  obtain ⟨v,hv0,hs⟩ := short_lattice M h
  have hh : |(value v : ℝ)| < 6 := by linarith [hv v]
  rw [← Int.cast_abs] at hh
  have hi : |value v| < (6:ℤ) := by exact_mod_cast hh
  exact ⟨v,hv0,by omega⟩

end FctCubeSeven.HK
