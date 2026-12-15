import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/- Adapted with changed modules for 5p17 from mt0-svg/furio-lombardo-quartic
at revision 3de560554b6c666e290e57d13402f3fac6395e1f, Apache-2.0.
AINTLIB: Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open LinearMap.BilinForm MeasureTheory Matrix
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in

theorem innerₗ_nondegenerate : Nondegenerate (innerₗ V) :=
  ⟨fun x hx => inner_self_eq_zero.mp (by have h := hx x; rwa [innerₗ_apply_apply] at h),
   fun x hx => inner_self_eq_zero.mp (by have h := hx x; rwa [innerₗ_apply_apply] at h)⟩

noncomputable def dualZLattice (L : Submodule ℤ V) : Submodule ℤ V :=
  dualSubmodule (innerₗ V) L

omit [FiniteDimensional ℝ V] in

theorem mem_dualZLattice {L : Submodule ℤ V} {y : V} :
    y ∈ dualZLattice L ↔ ∀ x ∈ L, innerₗ V y x ∈ (1 : Submodule ℤ ℝ) :=
  Iff.rfl

theorem dualZLattice_eq_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) :
    dualZLattice L =
      Submodule.span ℤ (Set.range (dualBasis (innerₗ V) innerₗ_nondegenerate
        (b.ofZLatticeBasis ℝ))) := by
  unfold dualZLattice
  conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
  exact dualSubmodule_span_of_basis (innerₗ V) innerₗ_nondegenerate (b.ofZLatticeBasis ℝ)

instance instDiscreteTopologyDualZLattice (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (dualZLattice L) := by
  classical
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  rw [dualZLattice_eq_span L (Module.Free.chooseBasis ℤ L)]
  infer_instance

instance instIsZLatticeDualZLattice (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dualZLattice L) where
  span_top := by
    classical
    have := ZLattice.module_finite ℝ L
    have := ZLattice.module_free ℝ L
    rw [dualZLattice_eq_span L (Module.Free.chooseBasis ℤ L)]
    exact ZSpan.span_top _

theorem volumeReal_fundamentalDomain_orthonormal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (volume : Measure (EuclideanSpace ℝ ι)).real (ZSpan.fundamentalDomain b.toBasis) = 1 := by
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume),
    measureReal_def, ← OrthonormalBasis.addHaar_eq_volume b, Module.Basis.addHaar_self,
    ENNReal.toReal_one]

theorem covolume_dualZLattice_mul {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (dualZLattice L) * ZLattice.covolume L = 1 := by
  classical
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥L) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace]
  set b : Module.Basis ι ℤ ↥L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard) with hb
  set b₀ := EuclideanSpace.basisFun ι ℝ with hb₀
  set c : Module.Basis ι ℝ (EuclideanSpace ℝ ι) := b.ofZLatticeBasis ℝ with hc
  set cstar := dualBasis (innerₗ (EuclideanSpace ℝ ι)) innerₗ_nondegenerate c with hcstar
  have hlinind : LinearIndependent ℤ ⇑cstar :=
    cstar.linearIndependent.restrict_scalars (by simpa using Int.cast_injective)

  have hcb : (Subtype.val ∘ ⇑b) = ⇑c := by ext i; simp [hc]
  have hcbs : (Subtype.val ∘ ⇑(Module.Basis.span hlinind)) = ⇑cstar := by ext i; simp
  have hcovL : ZLattice.covolume L
      = |b₀.toBasis.det ⇑c| * (volume : Measure (EuclideanSpace ℝ ι)).real
          (ZSpan.fundamentalDomain b₀.toBasis) := by
    rw [ZLattice.covolume_eq_det_mul_measureReal (μ := volume) (b := b) (b₀ := b₀.toBasis), hcb]
  have hcovLstar : ZLattice.covolume (dualZLattice L)
      = |b₀.toBasis.det ⇑cstar| * (volume : Measure (EuclideanSpace ℝ ι)).real
          (ZSpan.fundamentalDomain b₀.toBasis) := by
    rw [dualZLattice_eq_span L b, ← hc, ← hcstar,
      ZLattice.covolume_eq_det_mul_measureReal (μ := volume)
        (b := Module.Basis.span hlinind) (b₀ := b₀.toBasis), hcbs]

  have hP : ∀ (v : Module.Basis ι ℝ (EuclideanSpace ℝ ι)) (m k : ι),
      b₀.toBasis.toMatrix ⇑v k m = ⟪b₀ k, v m⟫ := fun v m k => by
    rw [Module.Basis.toMatrix_apply, b₀.coe_toBasis_repr_apply, b₀.repr_apply_apply]

  have hmat : (b₀.toBasis.toMatrix ⇑c)ᵀ * b₀.toBasis.toMatrix ⇑cstar = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hP]
    have hpar : ∑ k, ⟪b₀ k, c i⟫ * ⟪b₀ k, cstar j⟫ = ⟪c i, cstar j⟫ := by
      rw [← b₀.sum_inner_mul_inner (c i) (cstar j)]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (c i) (b₀ k)]
    rw [hpar, hcstar, real_inner_comm, ← innerₗ_apply_apply,
      apply_dualBasis_left innerₗ_nondegenerate c j i]
  have hdet : b₀.toBasis.det ⇑c * b₀.toBasis.det ⇑cstar = 1 := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.det_transpose (b₀.toBasis.toMatrix ⇑c), ← Matrix.det_mul, hmat, Matrix.det_one]
  rw [hcovLstar, hcovL, volumeReal_fundamentalDomain_orthonormal, mul_one, mul_one,
    ← abs_mul, mul_comm (b₀.toBasis.det ⇑cstar) (b₀.toBasis.det ⇑c), hdet, abs_one]

theorem eq_of_le_of_covolume_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L' L : Submodule ℤ E) [DiscreteTopology L'] [IsZLattice ℝ L']
    [DiscreteTopology L] [IsZLattice ℝ L]
    (h : L' ≤ L)
    (hc : ZLattice.covolume L' volume = ZLattice.covolume L volume) : L' = L := by
  have h1 : ((L'.toAddSubgroup.relIndex L.toAddSubgroup : ℕ) : ℝ) = 1 := by
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' L' L h, hc,
      div_self (ZLattice.covolume_ne_zero L volume)]
  have h2 : L'.toAddSubgroup.relIndex L.toAddSubgroup = 1 := by exact_mod_cast h1
  have h3 : L.toAddSubgroup ≤ L'.toAddSubgroup := AddSubgroup.relIndex_eq_one.mp h2
  exact le_antisymm h (fun x hx => h3 hx)

theorem covolume_zlattice_comap {ι : Type*} [Fintype ι] (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) volume
      = |LinearMap.det (e.symm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|
        * ZLattice.covolume L volume := by
  classical
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥L) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace]
  set b : Module.Basis ι ℤ ↥L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard) with hb
  set bc : Module.Basis ι ℤ (ZLattice.comap ℝ L e.toLinearMap) :=
    Module.Basis.ofZLatticeComap ℝ L e.toLinearEquiv b with hbc
  set b₀ := (EuclideanSpace.basisFun ι ℝ) with hb₀
  have hcoe : (Subtype.val ∘ ⇑bc)
      = ⇑((e.symm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) ∘ (Subtype.val ∘ ⇑b) := by
    funext i
    change ((bc i : EuclideanSpace ℝ ι)) = e.symm ((b i : EuclideanSpace ℝ ι))
    rw [hbc, Module.Basis.ofZLatticeComap_apply]
    rfl
  rw [ZLattice.covolume_eq_det_mul_measureReal (μ := volume) (b := bc) (b₀ := b₀.toBasis),
    ZLattice.covolume_eq_det_mul_measureReal (μ := volume) (b := b) (b₀ := b₀.toBasis),
    volumeReal_fundamentalDomain_orthonormal, mul_one, mul_one, hcoe,
    Module.Basis.det_comp, abs_mul]

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open MeasureTheory Filter TopologicalSpace
open scoped Real FourierTransform

variable {ι : Type*} [Fintype ι]

noncomputable def zpoint (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm (fun i => (n i : ℝ))

omit [Fintype ι] in

theorem zpoint_add (m n : ι → ℤ) : zpoint (m + n) = zpoint m + zpoint n := by
  ext i
  simp only [zpoint, PiLp.add_apply, Pi.add_apply, WithLp.equiv_symm_apply, WithLp.ofLp_toLp]
  push_cast; ring

theorem mFourier_neg_coe (m : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-m) (fun i => ((x i : ℝ) : AddCircle (1 : ℝ)))
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ∑ i, (m i : ℂ) * (x i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

noncomputable def intEquivSpanBasisFun :
    (ι → ℤ) ≃ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) :=
  Equiv.ofBijective
    (fun n => ⟨fun i => (n i : ℝ), by
      classical
      have : (fun i => (n i : ℝ)) = ∑ i, (n i : ℤ) • (Pi.basisFun ℝ ι i) := by
        ext j
        simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, mul_ite]
      rw [this]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩))⟩)
    ⟨fun a b hab => by
      funext i
      have h2 : (a i : ℝ) = (b i : ℝ) := congrFun (congrArg Subtype.val hab) i
      exact_mod_cast h2,
     fun v => by
      classical
      have hcoords : ∀ i, ∃ n : ℤ, (v : ι → ℝ) i = n := by
        intro i
        refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
        · rintro x ⟨j, rfl⟩
          by_cases h : i = j
          · exact ⟨1, by simp [Pi.basisFun_apply, h]⟩
          · exact ⟨0, by simp [Pi.basisFun_apply, h]⟩
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨nx, hx⟩ ⟨ny, hy⟩
          exact ⟨nx + ny, by simp [hx, hy]⟩
        · rintro c x _ ⟨nx, hx⟩
          exact ⟨c * nx, by simp [Pi.smul_apply, hx, zsmul_eq_mul]⟩
      choose k hk using hcoords
      exact ⟨k, Subtype.ext (funext (fun i => (hk i).symm))⟩⟩

theorem intEquivSpanBasisFun_coe (n : ι → ℤ) :
    ((intEquivSpanBasisFun n : Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : ι → ℝ)
      = fun i => (n i : ℝ) := rfl

theorem volume_pi_hyperplane (i : ι) (c : ℝ) :
    (volume : Measure (ι → ℝ)) {x | x i = c} = 0 := by
  classical
  have h0 : (volume : Measure (ι → ℝ)) {x | x i = 0} = 0 := by
    have hker : {x : ι → ℝ | x i = 0}
        = (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) : Set (ι → ℝ)) := by
      ext x; simp [LinearMap.mem_ker]
    rw [hker]
    refine Measure.addHaar_submodule _ _ (fun htop => ?_)
    have h1 : (Pi.single i 1 : ι → ℝ)
        ∈ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) := by
      rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    simp [LinearMap.proj_apply] at h1
  have hshift : {x : ι → ℝ | x i = c}
      = (fun x : ι → ℝ => x + (Pi.single i (-c) : ι → ℝ)) ⁻¹' {x | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, Pi.single_eq_same]
    constructor <;> intro h <;> linarith
  rw [hshift, measure_preimage_add_right]
  exact h0

theorem iocBox_ae_icoBox :
    ({x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} : Set (ι → ℝ))
      =ᵐ[(volume : Measure (ι → ℝ))] {x : ι → ℝ | ∀ i, x i ∈ Set.Ico (0:ℝ) 1} := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null (fun i => volume_pi_hyperplane i 1))
    obtain ⟨hs, ht⟩ := hx
    simp only [Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨i, hi⟩ := ht
    have h1 := hs i
    rw [Set.mem_Ioc] at h1
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hi
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rcases hi with h | h
    · linarith
    · linarith
  · refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null (fun i => volume_pi_hyperplane i 0))
    obtain ⟨hs, ht⟩ := hx
    simp only [Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨i, hi⟩ := ht
    have h1 := hs i
    rw [Set.mem_Ico] at h1
    rw [Set.mem_Ioc, not_and_or, not_le, not_lt] at hi
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rcases hi with h | h
    · linarith
    · linarith

theorem fundamentalDomain_basisFun_eq :
    ZSpan.fundamentalDomain (Pi.basisFun ℝ ι)
      = {x : ι → ℝ | ∀ i, x i ∈ Set.Ico (0:ℝ) 1} := by
  ext x
  simp [ZSpan.fundamentalDomain, Pi.basisFun_repr]

private theorem neg_intEquivSpanBasisFun_add (n : ι → ℤ) (x : ι → ℝ) :
    -((intEquivSpanBasisFun (-n) : ι → ℝ)) + x = x + fun i => (n i : ℝ) := by
  rw [intEquivSpanBasisFun_coe]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply]
  push_cast
  ring

theorem integral_eq_tsum_integral_iocBox (f : (ι → ℝ) → ℂ) (hf : Integrable f) :
    ∫ x, f x = ∑' n : ι → ℤ, ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
      f (x + fun i => (n i : ℝ)) := by
  classical
  have : VAddInvariantMeasure
      (↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))) (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup (ι → ℝ) volume)
  have h1 := (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι)
    (volume : Measure (ι → ℝ))).integral_eq_tsum' f hf
  rw [h1, ← ((Equiv.neg (ι → ℤ)).trans intEquivSpanBasisFun).tsum_eq]
  refine tsum_congr (fun n => ?_)
  rw [fundamentalDomain_basisFun_eq, setIntegral_congr_set iocBox_ae_icoBox]
  refine setIntegral_congr_fun ?_ (fun x _ => ?_)
  · exact measurableSet_setOfPred.mpr (by measurability)
  · congr 1
    exact neg_intEquivSpanBasisFun_add n x

theorem lintegral_eq_tsum_lintegral_iocBox (f : (ι → ℝ) → ENNReal) :
    ∫⁻ x, f x = ∑' n : ι → ℤ, ∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
      f (x + fun i => (n i : ℝ)) := by
  classical
  have : VAddInvariantMeasure
      (↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))) (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup (ι → ℝ) volume)
  have h1 := (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι)
    (volume : Measure (ι → ℝ))).lintegral_eq_tsum' f
  rw [h1, ← ((Equiv.neg (ι → ℤ)).trans intEquivSpanBasisFun).tsum_eq]
  refine tsum_congr (fun n => ?_)
  rw [fundamentalDomain_basisFun_eq, setLIntegral_congr iocBox_ae_icoBox]
  refine lintegral_congr (fun x => ?_)
  congr 1
  exact neg_intEquivSpanBasisFun_add n x

theorem norm_mFourier_apply (n : ι → ℤ) (q : UnitAddTorus ι) :
    ‖UnitAddTorus.mFourier n q‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod]
  refine Finset.prod_eq_one (fun i _ => ?_)
  simp [fourier_apply, Circle.norm_coe]

theorem volume_iocBox :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} = 1 := by
  have hset : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1}
      = Set.pi Set.univ (fun _ => Set.Ioc (0:ℝ) 1) := by
    ext x; simp [Set.mem_pi]
  rw [hset, volume_pi_pi]
  simp [Real.volume_Ioc]

noncomputable def unitBoxCompacts : Compacts (EuclideanSpace ℝ ι) :=
  ⟨WithLp.toLp 2 '' {y : ι → ℝ | ∀ i, y i ∈ Set.Icc (0:ℝ) 1}, by
    have hbox : IsCompact {y : ι → ℝ | ∀ i, y i ∈ Set.Icc (0:ℝ) 1} := by
      have : {y : ι → ℝ | ∀ i, y i ∈ Set.Icc (0:ℝ) 1}
          = Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
        ext y; simp [Pi.le_def, forall_and]
      rw [this]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    exact hbox.image (PiLp.continuous_toLp 2 _)⟩

omit [Fintype ι] in

theorem toLp_add_intCast (x : ι → ℝ) (n : ι → ℤ) :
    WithLp.toLp 2 (x + fun i => (n i : ℝ)) = WithLp.toLp 2 x + zpoint n := by
  ext i
  simp only [zpoint, PiLp.add_apply, Pi.add_apply, WithLp.equiv_symm_apply]

theorem norm_apply_le_restrict_unitBox (g : C(EuclideanSpace ℝ ι, ℂ)) (n : ι → ℤ) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ‖g (WithLp.toLp 2 x + zpoint n)‖
      ≤ ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
          (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ := by
  have hmem : WithLp.toLp 2 x ∈ (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι)) :=
    ⟨x, hx, rfl⟩
  exact ContinuousMap.norm_coe_le_norm
    ((g.comp (ContinuousMap.addRight (zpoint n))).restrict
      (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))) ⟨_, hmem⟩

theorem integrable_mFourier_smul_comp_toLp (g : C(EuclideanSpace ℝ ι, ℂ)) (m : ι → ℤ)
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
      Summable fun n : ι → ℤ => ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict K‖) :
    Integrable (fun y : ι → ℝ =>
      UnitAddTorus.mFourier (-m) (fun i => ((y i : ℝ) : AddCircle (1 : ℝ)))
        • g (WithLp.toLp 2 y)) := by
  have hchar : Continuous (fun y : ι → ℝ =>
      UnitAddTorus.mFourier (-m) (fun i => ((y i : ℝ) : AddCircle (1 : ℝ)))) :=
    (map_continuous (UnitAddTorus.mFourier (-m))).comp
      (continuous_pi (fun i => continuous_quotient_mk'.comp (continuous_apply i)))
  have hcont : Continuous (fun y : ι → ℝ =>
      UnitAddTorus.mFourier (-m) (fun i => ((y i : ℝ) : AddCircle (1 : ℝ)))
        • g (WithLp.toLp 2 y)) :=
    hchar.smul ((map_continuous g).comp (PiLp.continuous_toLp 2 _))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_eq_tsum_lintegral_iocBox]
  have hbound : ∀ n : ι → ℤ,
      (∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖UnitAddTorus.mFourier (-m)
            (fun i => (((x + fun i => (n i : ℝ)) i : ℝ) : AddCircle (1 : ℝ)))
          • g (WithLp.toLp 2 (x + fun i => (n i : ℝ)))‖ₑ)
      ≤ ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
          (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ := by
    intro n
    have hle : ∀ x ∈ {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖UnitAddTorus.mFourier (-m)
            (fun i => (((x + fun i => (n i : ℝ)) i : ℝ) : AddCircle (1 : ℝ)))
          • g (WithLp.toLp 2 (x + fun i => (n i : ℝ)))‖ₑ
        ≤ ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
            (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ := by
      intro x hx
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, norm_mFourier_apply, one_mul, toLp_add_intCast]
      exact norm_apply_le_restrict_unitBox g n (fun i => ⟨(hx i).1.le, (hx i).2⟩)
    calc ∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖UnitAddTorus.mFourier (-m)
            (fun i => (((x + fun i => (n i : ℝ)) i : ℝ) : AddCircle (1 : ℝ)))
          • g (WithLp.toLp 2 (x + fun i => (n i : ℝ)))‖ₑ
        ≤ ∫⁻ _x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
          ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
            (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ :=
        setLIntegral_mono measurable_const hle
      _ = _ := by rw [setLIntegral_const, volume_iocBox, mul_one]
  refine lt_of_le_of_lt (tsum_le_tsum hbound) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) (h_norm _)]
  exact ENNReal.ofReal_lt_top

theorem fourierIntegral_zpoint_eq (g : EuclideanSpace ℝ ι → ℂ) (m : ι → ℤ) :
    𝓕 g (zpoint m) = ∫ x : ι → ℝ,
      UnitAddTorus.mFourier (-m) (fun i => ((x i : ℝ) : AddCircle (1 : ℝ)))
        • g ((WithLp.equiv 2 (ι → ℝ)).symm x) := by
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp (ι := ι)).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  rw [mFourier_neg_coe]
  refine congr_arg₂ (· • ·) ?_ rfl
  have hinner : (inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (zpoint m)) =
      ∑ i, x i * (m i : ℝ) := by
    simp only [zpoint, PiLp.inner_apply, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hs : (∑ i, (x i : ℂ) * (m i : ℂ)) = ∑ i, (m i : ℂ) * (x i : ℂ) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hinner]; push_cast; rw [hs]; congr 1; ring

noncomputable def periodization (g : EuclideanSpace ℝ ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  ∑' n : ι → ℤ, g (x + zpoint n)

omit [Fintype ι] in

theorem periodization_add_zpoint (g : EuclideanSpace ℝ ι → ℂ) (x : EuclideanSpace ℝ ι)
    (k : ι → ℤ) : periodization g (x + zpoint k) = periodization g x := by
  unfold periodization
  rw [← (Equiv.addLeft k).tsum_eq (fun n => g (x + zpoint n))]
  refine tsum_congr (fun n => ?_)
  rw [Equiv.coe_addLeft, zpoint_add, add_assoc]

theorem summable_gaussian_zlattice (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {a : ℝ} (ha : 0 < a) :
    Summable (fun z : L => Real.exp (-a * ‖(z : EuclideanSpace ℝ ι)‖ ^ 2)) := by
  classical
  have hfin : Module.finrank ℤ (↥L) = Fintype.card ι := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace]
  have hrlt : (-(Fintype.card ι : ℝ) - 1) < -(Module.finrank ℤ (↥L) : ℝ) := by
    rw [hfin]; linarith
  have hpow := ZLattice.summable_norm_rpow L (-(Fintype.card ι : ℝ) - 1) hrlt

  have hbound : ∀ᶠ t : ℝ in atTop,
      Real.exp (-a * t ^ 2) ≤ t ^ (-(Fintype.card ι : ℝ) - 1) := by
    have h := rexp_neg_quadratic_isLittleO_rpow_atTop (a := -a) (by linarith) 0
      (-(Fintype.card ι : ℝ) - 1)
    simp only [neg_mul, zero_mul, add_zero] at h
    filter_upwards [h.eventuallyLE, eventually_gt_atTop (0 : ℝ)] with t ht htpos
    calc Real.exp (-a * t ^ 2) = ‖Real.exp (-(a * t ^ 2))‖ := by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring_nf
      _ ≤ ‖t ^ (-(Fintype.card ι : ℝ) - 1)‖ := ht
      _ = t ^ (-(Fintype.card ι : ℝ) - 1) := by
            rw [Real.norm_rpow_of_nonneg htpos.le, Real.norm_eq_abs, abs_of_pos htpos]
  obtain ⟨R, hR⟩ := eventually_atTop.mp hbound

  have hcl : IsClosed (L : Set (EuclideanSpace ℝ ι)) := by
    rw [← Submodule.coe_toAddSubgroup]; exact AddSubgroup.isClosed_of_discreteTopology
  have hlevel : {z : L | ‖(z : EuclideanSpace ℝ ι)‖ ≤ R}.Finite := by
    have hfb : (Metric.closedBall 0 R ∩ (L : Set (EuclideanSpace ℝ ι))).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall hcl
    refine Set.Finite.of_finite_image (hfb.subset ?_) (Subtype.val_injective.injOn)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by simpa using hz, z.2⟩
  refine Summable.of_norm_bounded_eventually hpow ?_
  rw [Filter.eventually_cofinite]
  refine hlevel.subset (fun z hz => ?_)
  simp only [Set.mem_ofPred_eq]
  by_contra hlt
  rw [not_le] at hlt
  exact hz (by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hR _ hlt.le)

theorem coe_tsum_comp_addRight_zpoint (g : C(EuclideanSpace ℝ ι, ℂ))
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
      Summable fun n : ι → ℤ => ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict K‖)
    (x : EuclideanSpace ℝ ι) :
    (∑' n : ι → ℤ, g.comp (ContinuousMap.addRight (zpoint n))) x = periodization (⇑g) x := by
  rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm h_norm)]
  exact tsum_congr (fun n => rfl)

omit [Fintype ι] in

theorem periodization_toLp_congr (g : EuclideanSpace ℝ ι → ℂ) {x y : ι → ℝ}
    (h : ∀ i, ((x i : ℝ) : AddCircle (1 : ℝ)) = (y i : ℝ)) :
    periodization g (WithLp.toLp 2 x) = periodization g (WithLp.toLp 2 y) := by
  have hi : ∀ i, ∃ n : ℤ, x i - y i = n := by
    intro i
    have h2 := h i
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    push_cast
    linarith
  choose k hk using hi
  have hxy : x = y + (fun i => (k i : ℝ)) := funext fun i => by
    have := hk i; simp only [Pi.add_apply]; linarith
  have hadd : WithLp.toLp 2 (y + fun i => (k i : ℝ)) = WithLp.toLp 2 y + zpoint k := by
    ext i
    simp only [zpoint, PiLp.add_apply, Pi.add_apply, WithLp.equiv_symm_apply]
  rw [hxy, hadd, periodization_add_zpoint]

noncomputable def torusPeriodizationFun (g : EuclideanSpace ℝ ι → ℂ) (q : UnitAddTorus ι) : ℂ :=
  periodization g (WithLp.toLp 2 (fun i => ((AddCircle.equivIoc 1 0 (q i) : ℝ))))

omit [Fintype ι] in

theorem torusPeriodizationFun_coe (g : EuclideanSpace ℝ ι → ℂ) (x : ι → ℝ) :
    torusPeriodizationFun g (fun i => ((x i : ℝ) : AddCircle (1 : ℝ)))
      = periodization g (WithLp.toLp 2 x) :=
  periodization_toLp_congr g (fun _ => AddCircle.coe_equivIoc)

theorem continuous_torusPeriodizationFun (g : C(EuclideanSpace ℝ ι, ℂ))
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
      Summable fun n : ι → ℤ => ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict K‖) :
    Continuous (torusPeriodizationFun ⇑g) := by
  have hq : IsOpenQuotientMap
      (fun (x : ι → ℝ) => ((fun i => ((x i : ℝ) : AddCircle (1 : ℝ))) : UnitAddTorus ι)) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  rw [hq.isQuotientMap.continuous_iff]
  have heq : (torusPeriodizationFun ⇑g)
      ∘ (fun (x : ι → ℝ) => ((fun i => ((x i : ℝ) : AddCircle (1 : ℝ))) : UnitAddTorus ι))
      = ⇑(∑' n : ι → ℤ, g.comp (ContinuousMap.addRight (zpoint n))) ∘ (WithLp.toLp 2) := by
    funext x
    simp only [Function.comp_apply]
    rw [coe_tsum_comp_addRight_zpoint g h_norm, torusPeriodizationFun_coe]
  rw [heq]
  exact (map_continuous _).comp (PiLp.continuous_toLp 2 _)

omit [Fintype ι] in

theorem coe_add_intCast_eq (x : ι → ℝ) (n : ι → ℤ) :
    (fun i => (((x + fun i => (n i : ℝ)) i : ℝ) : AddCircle (1 : ℝ)))
      = (fun i => ((x i : ℝ) : AddCircle (1 : ℝ))) := by
  funext i
  simp only [Pi.add_apply]
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(n i), ?_⟩
  simp [zsmul_eq_mul]

theorem mFourierCoeff_torusPeriodizationFun (g : C(EuclideanSpace ℝ ι, ℂ)) (m : ι → ℤ)
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
      Summable fun n : ι → ℤ => ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict K‖) :
    UnitAddTorus.mFourierCoeff (torusPeriodizationFun ⇑g) m = 𝓕 (⇑g) (zpoint m) := by
  classical
  have hmeas : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} :=
    measurableSet_setOfPred.mpr (by measurability)
  have hchar : Continuous (fun x : ι → ℝ =>
      UnitAddTorus.mFourier (-m) (fun i => ((x i : ℝ) : AddCircle (1 : ℝ)))) :=
    (map_continuous (UnitAddTorus.mFourier (-m))).comp
      (continuous_pi (fun i => continuous_quotient_mk'.comp (continuous_apply i)))
  have haesm : ∀ n : ι → ℤ, AEStronglyMeasurable
      (fun x : ι → ℝ => (UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
        • g (WithLp.toLp 2 x + zpoint n))
      ((volume : Measure (ι → ℝ)).restrict {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1}) :=
    fun n => (Continuous.aestronglyMeasurable (hchar.smul
      (((map_continuous g).comp (continuous_add_const (zpoint n))).comp
        (PiLp.continuous_toLp 2 _)))).restrict
  have hlintbound : ∀ n : ι → ℤ,
      (∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖(UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
          • g (WithLp.toLp 2 x + zpoint n)‖ₑ)
      ≤ ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
          (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ := by
    intro n
    have hle : ∀ x ∈ {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖(UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
          • g (WithLp.toLp 2 x + zpoint n)‖ₑ
        ≤ ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
            (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ := by
      intro x hx
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, norm_mFourier_apply, one_mul]
      exact norm_apply_le_restrict_unitBox g n (fun i => ⟨(hx i).1.le, (hx i).2⟩)
    calc (∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
          ‖(UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
            • g (WithLp.toLp 2 x + zpoint n)‖ₑ)
        ≤ ∫⁻ _x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
            ENNReal.ofReal ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict
              (unitBoxCompacts (ι := ι) : Set (EuclideanSpace ℝ ι))‖ :=
          setLIntegral_mono measurable_const hle
      _ = _ := by rw [setLIntegral_const, volume_iocBox, mul_one]
  have hlint : (∑' n : ι → ℤ,
      ∫⁻ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        ‖(UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
          • g (WithLp.toLp 2 x + zpoint n)‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlintbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _)
      (h_norm (unitBoxCompacts (ι := ι)))]
    exact ENNReal.ofReal_lt_top.ne
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusPeriodizationFun ⇑g) m (fun _ => 0)]
  simp only [zero_add]
  rw [setIntegral_congr_fun hmeas (g := fun x : ι → ℝ =>
      ∑' n : ι → ℤ, (UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
        • g (WithLp.toLp 2 x + zpoint n))
    (fun x _ => by
      rw [torusPeriodizationFun_coe]
      show (UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
          • ∑' n : ι → ℤ, g (WithLp.toLp 2 x + zpoint n) = _
      rw [smul_eq_mul, ← tsum_mul_left]
      rfl)]
  rw [MeasureTheory.integral_tsum haesm hlint]
  have hterm : ∀ n : ι → ℤ,
      (∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
        (UnitAddTorus.mFourier (-m) fun i => ((x i : ℝ) : AddCircle (1:ℝ)))
          • g (WithLp.toLp 2 x + zpoint n))
      = ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1},
          (fun y : ι → ℝ => (UnitAddTorus.mFourier (-m) fun i => ((y i : ℝ) : AddCircle (1:ℝ)))
            • g (WithLp.toLp 2 y)) (x + fun i => (n i : ℝ)) := by
    intro n
    refine setIntegral_congr_fun hmeas (fun x _ => ?_)
    show _ = (UnitAddTorus.mFourier (-m) fun i =>
        (((x + fun i => (n i : ℝ)) i : ℝ) : AddCircle (1:ℝ)))
      • g (WithLp.toLp 2 (x + fun i => (n i : ℝ)))
    rw [coe_add_intCast_eq, toLp_add_intCast]
  rw [tsum_congr hterm,
    ← integral_eq_tsum_integral_iocBox _ (integrable_mFourier_smul_comp_toLp g m h_norm)]
  rw [fourierIntegral_zpoint_eq]
  rfl

theorem tsum_eq_tsum_fourier_zpoint {g : C(EuclideanSpace ℝ ι, ℂ)}
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
        Summable fun n : ι → ℤ =>
          ‖(g.comp (ContinuousMap.addRight (zpoint n))).restrict K‖)
    (h_sum : Summable fun m : ι → ℤ => 𝓕 (⇑g) (zpoint m)) :
    ∑' n : ι → ℤ, g (zpoint n) = ∑' m : ι → ℤ, 𝓕 (⇑g) (zpoint m) := by
  classical
  set G : C(UnitAddTorus ι, ℂ) :=
    ⟨torusPeriodizationFun ⇑g, continuous_torusPeriodizationFun g h_norm⟩ with hG
  have hcoeff : ∀ m : ι → ℤ, UnitAddTorus.mFourierCoeff (⇑G) m = 𝓕 (⇑g) (zpoint m) :=
    fun m => mFourierCoeff_torusPeriodizationFun g m h_norm
  have hsummable : Summable (UnitAddTorus.mFourierCoeff (⇑G)) :=
    h_sum.congr (fun m => (hcoeff m).symm)
  have hone : ∀ m : ι → ℤ, UnitAddTorus.mFourier m (0 : UnitAddTorus ι) = 1 := by
    intro m
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    refine Finset.prod_eq_one (fun i _ => ?_)
    show fourier (m i) ((0 : UnitAddTorus ι) i) = 1
    rw [Pi.zero_apply, fourier_eval_zero]
  have hG0 : G (0 : UnitAddTorus ι) = ∑' n : ι → ℤ, g (zpoint n) := by
    have h0 : (0 : UnitAddTorus ι) = (fun i => (((0 : ι → ℝ) i : ℝ) : AddCircle (1:ℝ))) := by
      funext i
      simp
    show torusPeriodizationFun ⇑g (0 : UnitAddTorus ι) = _
    rw [h0, torusPeriodizationFun_coe]
    unfold periodization
    have htl : WithLp.toLp 2 (0 : ι → ℝ) = (0 : EuclideanSpace ℝ ι) := by
      ext i; simp
    rw [htl]
    exact tsum_congr (fun n => by rw [zero_add])
  have hhs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsummable
    (0 : UnitAddTorus ι)
  have heq : (fun m : ι → ℤ =>
      UnitAddTorus.mFourierCoeff (⇑G) m • UnitAddTorus.mFourier m (0 : UnitAddTorus ι))
      = fun m => 𝓕 (⇑g) (zpoint m) :=
    funext (fun m => by rw [hcoeff, hone, smul_eq_mul, mul_one])
  rw [heq, hG0] at hhs
  exact hhs.tsum_eq.symm

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open MeasureTheory Complex TopologicalSpace
open scoped FourierTransform

variable {ι : Type*} [Fintype ι]

/- Separated change of variables for the Zimmert Gaussian proof.
   Adapted under Apache 2.0 from AINTLIB via FurioLombardo at 3de560554b6c. -/
set_option maxHeartbeats 480000 in
private theorem integral_comp_linearEquiv_volume {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] (T : V ≃ₗ[ℝ] V) (f : V → ℂ) :
    (∫ v, f (T v)) = |LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹ • ∫ y, f y := by
  let e : V ≃ᵐ V := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hnonzero : LinearMap.det (T : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' T).ne_zero
  have hmap : Measure.map (⇑e) (volume : Measure V) =
      ENNReal.ofReal |(LinearMap.det (T : V →ₗ[ℝ] V))⁻¹| • volume := by
    change Measure.map (⇑(T : V →ₗ[ℝ] V)) (volume : Measure V) = _
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hnonzero
  calc
    (∫ v, f (T v)) = ∫ y, f y ∂Measure.map (⇑e) (volume : Measure V) :=
      (MeasureTheory.integral_map_equiv (μ := (volume : Measure V)) e f).symm
    _ = _ := by
      rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

set_option maxHeartbeats 480000 in
theorem fourier_comp_linearEquiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (T : V ≃ₗ[ℝ] V) (g : V → ℂ) (w : V) :
    𝓕 (fun v => g (T v)) w =
      |LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹ •
        𝓕 g (LinearMap.adjoint (T.symm : V →ₗ[ℝ] V) w) := by
  let w' : V := LinearMap.adjoint (T.symm : V →ₗ[ℝ] V) w
  let a : ℝ := |LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹
  let F : V → ℂ := fun y => 𝐞 (-inner ℝ y w') • g y
  have hw (v : V) : inner ℝ (T v) w' = inner ℝ v w := by
    dsimp only [w']
    rw [LinearMap.adjoint_inner_right]
    exact congrArg (fun z : V => inner ℝ z w) (T.symm_apply_apply v)
  have hf : (fun y => 𝐞 (-inner ℝ y w) • g (T y)) = fun v => F (T v) := by
    funext v
    dsimp only [F]
    rw [hw]
  calc
    𝓕 (fun v => g (T v)) w =
        ∫ v, 𝐞 (-inner ℝ v w) • g (T v) := Real.fourier_eq _ _
    _ = ∫ v, F (T v) := congrArg (fun H : V → ℂ => ∫ v, H v) hf
    _ = a • ∫ y, F y := integral_comp_linearEquiv_volume T F
    _ = a • 𝓕 g w' := congrArg (fun z : ℂ => a • z) (Real.fourier_eq g w').symm

open LinearMap.BilinForm
open scoped RealInnerProductSpace

theorem eq_of_inner_basis_eq {x y : EuclideanSpace ℝ ι}
    (c : Module.Basis ι ℝ (EuclideanSpace ℝ ι)) (h : ∀ j, ⟪x, c j⟫ = ⟪y, c j⟫) : x = y := by
  have hz : x - y = 0 := by
    refine (innerₗ_nondegenerate (V := EuclideanSpace ℝ ι)).1 _ (fun z => ?_)
    have hzexp : z = ∑ i, c.repr z i • c i := (c.sum_repr z).symm
    rw [innerₗ_apply_apply, hzexp, inner_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [real_inner_smul_right, inner_sub_left, h i, sub_self, mul_zero]
  exact sub_eq_zero.mp hz

theorem latticeEquiv_zpoint (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) (n : ι → ℤ) :
    ((EuclideanSpace.basisFun ι ℝ).toBasis.equiv (b.ofZLatticeBasis ℝ) (Equiv.refl ι))
        (zpoint n)
      = ((b.equivFun.symm n : L) : EuclideanSpace ℝ ι) := by
  classical
  set b₀ := (EuclideanSpace.basisFun ι ℝ) with hb₀
  set c := b.ofZLatticeBasis ℝ with hc
  set T := (b₀.toBasis.equiv c (Equiv.refl ι)) with hT
  have hTb : ∀ i, T (b₀.toBasis i) = c i := fun i => by
    rw [hT, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hz : zpoint n = ∑ i, (n i : ℝ) • b₀.toBasis i := by
    ext j
    simp [zpoint, Finset.sum_apply, WithLp.equiv_symm_apply,
      hb₀, EuclideanSpace.basisFun_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq]
  have hRHS : ((b.equivFun.symm n : L) : EuclideanSpace ℝ ι) = ∑ i, (n i : ℝ) • c i := by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [AddSubgroupClass.coe_zsmul, Int.cast_smul_eq_zsmul ℝ,
      ← Module.Basis.ofZLatticeBasis_apply ℝ L b]
  rw [hz, map_sum, hRHS]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, hTb]

theorem adjoint_symm_latticeEquiv_zpoint [DecidableEq ι]
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) (m : ι → ℤ) :
    LinearMap.adjoint
        ((((EuclideanSpace.basisFun ι ℝ).toBasis.equiv (b.ofZLatticeBasis ℝ)
          (Equiv.refl ι)).symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (zpoint m)
      = ∑ i, (m i : ℝ) • dualBasis (innerₗ (EuclideanSpace ℝ ι)) innerₗ_nondegenerate
          (b.ofZLatticeBasis ℝ) i := by
  classical
  set b₀ := (EuclideanSpace.basisFun ι ℝ) with hb₀
  set c := b.ofZLatticeBasis ℝ with hc
  set T := (b₀.toBasis.equiv c (Equiv.refl ι)) with hT
  set d := dualBasis (innerₗ (EuclideanSpace ℝ ι)) innerₗ_nondegenerate c with hd
  have hTb : ∀ i, T (b₀.toBasis i) = c i := fun i => by
    rw [hT, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hTsymm : ∀ j, T.symm (c j) = b₀.toBasis j := fun j => by
    rw [← hTb j, T.symm_apply_apply]
  refine eq_of_inner_basis_eq c (fun j => ?_)
  have hLHS : ⟪LinearMap.adjoint ((T.symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (zpoint m), c j⟫ = (m j : ℝ) := by
    rw [LinearMap.adjoint_inner_left]
    have : ((T.symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (c j) = b₀.toBasis j := hTsymm j
    rw [this]
    show ⟪zpoint m, b₀.toBasis j⟫ = (m j : ℝ)
    simp [zpoint, PiLp.inner_apply, WithLp.equiv_symm_apply, hb₀,
      EuclideanSpace.basisFun_apply]
  have hRHS : ⟪∑ i, (m i : ℝ) • d i, c j⟫ = (m j : ℝ) := by
    rw [sum_inner]
    have : ∀ i, ⟪(m i : ℝ) • d i, c j⟫ = (m i : ℝ) * if j = i then 1 else 0 := fun i => by
      rw [real_inner_smul_left]
      congr 1
      have := apply_dualBasis_left (B := innerₗ (EuclideanSpace ℝ ι))
        innerₗ_nondegenerate c i j
      rw [← innerₗ_apply_apply]
      exact this
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hLHS, hRHS]

theorem abs_det_latticeEquiv (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) :
    |LinearMap.det (((EuclideanSpace.basisFun ι ℝ).toBasis.equiv
        (b.ofZLatticeBasis ℝ) (Equiv.refl ι) :
        EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|
      = ZLattice.covolume L volume := by
  classical
  set b₀ := (EuclideanSpace.basisFun ι ℝ) with hb₀
  set c := b.ofZLatticeBasis ℝ with hc
  set T := (b₀.toBasis.equiv c (Equiv.refl ι)) with hT
  have hTc : ⇑(T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ∘ ⇑b₀.toBasis = ⇑c := by
    funext i
    show (b₀.toBasis.equiv c (Equiv.refl ι)) (b₀.toBasis i) = c i
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
  have hdet : LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      = b₀.toBasis.det ⇑c := by
    have := Module.Basis.det_comp b₀.toBasis
      (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ⇑b₀.toBasis
    rw [hTc, Module.Basis.det_self, mul_one] at this
    exact this.symm
  have hcb : (Subtype.val ∘ ⇑b) = ⇑c := by ext i; simp [hc]
  rw [hdet, ZLattice.covolume_eq_det_mul_measureReal (μ := volume) (b := b)
    (b₀ := b₀.toBasis), volumeReal_fundamentalDomain_orthonormal, mul_one, hcb]

theorem norm_restrict_comp_linearEquiv (g : C(EuclideanSpace ℝ ι, ℂ))
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hTcont : Continuous ⇑T)
    (K : Compacts (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) :
    ‖((g.comp ⟨⇑T, hTcont⟩).comp (ContinuousMap.addRight (T.symm v))).restrict (K : Set _)‖
      = ‖(g.comp (ContinuousMap.addRight v)).restrict
          ((K.map ⇑T hTcont : Compacts _) : Set _)‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x => ?_)
    have hmem : T x ∈ (K.map ⇑T hTcont : Compacts (EuclideanSpace ℝ ι)) := ⟨x, x.2, rfl⟩
    have h2 := ContinuousMap.norm_coe_le_norm
      ((g.comp (ContinuousMap.addRight v)).restrict
        ((K.map ⇑T hTcont : Compacts (EuclideanSpace ℝ ι)) : Set _)) ⟨T x, hmem⟩
    have hTx : T (x + T.symm v) = T x + v := by rw [map_add, T.apply_symm_apply]
    calc ‖g (T (x + T.symm v))‖ = ‖g (T x + v)‖ := by rw [hTx]
      _ ≤ _ := h2
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun y => ?_)
    obtain ⟨x, hxK, hxy⟩ := y.2
    have h2 := ContinuousMap.norm_coe_le_norm
      (((g.comp ⟨⇑T, hTcont⟩).comp (ContinuousMap.addRight (T.symm v))).restrict
        (K : Set _)) ⟨x, hxK⟩
    have hTx : T (x + T.symm v) = T x + v := by rw [map_add, T.apply_symm_apply]
    calc ‖g ((y : EuclideanSpace ℝ ι) + v)‖ = ‖g (T (x + T.symm v))‖ := by rw [hTx, hxy]
      _ ≤ _ := h2

theorem summable_norm_comp_addRight_zpoint {L : Submodule ℤ (EuclideanSpace ℝ ι)}
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hTcont : Continuous ⇑T)
    (eL : (ι → ℤ) ≃ L)
    (hTz : ∀ n, T (zpoint n) = ((eL n : L) : EuclideanSpace ℝ ι))
    {g : C(EuclideanSpace ℝ ι, ℂ)}
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι), Summable fun v : L =>
      ‖(g.comp (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict (K : Set _)‖)
    (K : Compacts (EuclideanSpace ℝ ι)) :
    Summable fun n : ι → ℤ =>
      ‖((g.comp ⟨⇑T, hTcont⟩).comp (ContinuousMap.addRight (zpoint n))).restrict
        (K : Set _)‖ := by
  have hTsz : ∀ n, T.symm ((eL n : L) : EuclideanSpace ℝ ι) = zpoint n :=
    fun n => by rw [← hTz n, T.symm_apply_apply]
  have heq : ∀ n : ι → ℤ,
      ‖((g.comp ⟨⇑T, hTcont⟩).comp (ContinuousMap.addRight (zpoint n))).restrict (K : Set _)‖
      = ‖(g.comp (ContinuousMap.addRight ((eL n : L) : EuclideanSpace ℝ ι))).restrict
          ((K.map ⇑T hTcont : Compacts _) : Set _)‖ := fun n => by
    rw [← hTsz n]
    exact norm_restrict_comp_linearEquiv g T hTcont K _
  have hsummable := (h_norm (K.map ⇑T hTcont)).comp_injective eL.injective
  exact hsummable.congr (fun n => (heq n).symm)

theorem summable_fourier_zpoint_of_equiv {L : Submodule ℤ (EuclideanSpace ℝ ι)}
    [DiscreteTopology L] [IsZLattice ℝ L]
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hTcont : Continuous ⇑T)
    (eD : (ι → ℤ) ≃ dualZLattice L)
    (hadj : ∀ m : ι → ℤ, LinearMap.adjoint
        ((T.symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (zpoint m)
      = ((eD m : dualZLattice L) : EuclideanSpace ℝ ι))
    {g : C(EuclideanSpace ℝ ι, ℂ)}
    (h_sum : Summable fun w : dualZLattice L => 𝓕 (⇑g) (w : EuclideanSpace ℝ ι)) :
    Summable fun m : ι → ℤ => 𝓕 (⇑(g.comp ⟨⇑T, hTcont⟩)) (zpoint m) := by
  have h𝓕 : ∀ m : ι → ℤ, 𝓕 (⇑(g.comp ⟨⇑T, hTcont⟩)) (zpoint m)
      = |LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹
        • 𝓕 (⇑g) ((eD m : dualZLattice L) : EuclideanSpace ℝ ι) := by
    intro m
    have hcoe : (⇑(g.comp ⟨⇑T, hTcont⟩) : EuclideanSpace ℝ ι → ℂ) = fun v => g (T v) := rfl
    rw [hcoe, fourier_comp_linearEquiv T (⇑g) (zpoint m), hadj m]
  have h1 := (h_sum.comp_injective eD.injective).const_smul
    |LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹
  exact h1.congr (fun m => (h𝓕 m).symm)

omit [Fintype ι] in
theorem tsum_comp_zpoint_of_equiv {L : Submodule ℤ (EuclideanSpace ℝ ι)}
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hTcont : Continuous ⇑T)
    (eL : (ι → ℤ) ≃ L)
    (hTz : ∀ n : ι → ℤ, T (zpoint n) = ((eL n : L) : EuclideanSpace ℝ ι))
    (g : C(EuclideanSpace ℝ ι, ℂ)) :
    ∑' n : ι → ℤ, (g.comp ⟨⇑T, hTcont⟩) (zpoint n)
      = ∑' v : L, g (v : EuclideanSpace ℝ ι) := by
  rw [← eL.tsum_eq (f := fun v : L => g (v : EuclideanSpace ℝ ι))]
  exact tsum_congr (fun n => by
    show g (T (zpoint n)) = _
    rw [hTz n])

theorem tsum_fourier_zpoint_of_equiv {L : Submodule ℤ (EuclideanSpace ℝ ι)}
    [DiscreteTopology L] [IsZLattice ℝ L]
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hTcont : Continuous ⇑T)
    (eD : (ι → ℤ) ≃ dualZLattice L)
    (hadj : ∀ m : ι → ℤ, LinearMap.adjoint
        ((T.symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (zpoint m)
      = ((eD m : dualZLattice L) : EuclideanSpace ℝ ι))
    (g : C(EuclideanSpace ℝ ι, ℂ)) :
    ∑' m : ι → ℤ, 𝓕 (⇑(g.comp ⟨⇑T, hTcont⟩)) (zpoint m)
      = |LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹
        • ∑' w : dualZLattice L, 𝓕 (⇑g) (w : EuclideanSpace ℝ ι) := by
  have h𝓕 : ∀ m : ι → ℤ, 𝓕 (⇑(g.comp ⟨⇑T, hTcont⟩)) (zpoint m)
      = |LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹
        • 𝓕 (⇑g) ((eD m : dualZLattice L) : EuclideanSpace ℝ ι) := by
    intro m
    have hcoe : (⇑(g.comp ⟨⇑T, hTcont⟩) : EuclideanSpace ℝ ι → ℂ) = fun v => g (T v) := rfl
    rw [hcoe, fourier_comp_linearEquiv T (⇑g) (zpoint m), hadj m]
  rw [tsum_congr h𝓕, tsum_const_smul'',
    eD.tsum_eq (f := fun w : dualZLattice L => 𝓕 (⇑g) (w : EuclideanSpace ℝ ι))]

open LinearMap.BilinForm in

theorem tsum_eq_tsum_fourier_zlattice (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {g : C(EuclideanSpace ℝ ι, ℂ)}
    (h_norm : ∀ K : Compacts (EuclideanSpace ℝ ι),
        Summable fun v : L =>
          ‖(g.comp (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict (K : Set _)‖)
    (h_sum : Summable fun w : dualZLattice L => 𝓕 (⇑g) (w : EuclideanSpace ℝ ι)) :
    ∑' v : L, g (v : EuclideanSpace ℝ ι)
      = (ZLattice.covolume L volume)⁻¹
        • ∑' w : dualZLattice L, 𝓕 (⇑g) (w : EuclideanSpace ℝ ι) := by
  classical
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥L) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace]
  set b : Module.Basis ι ℤ ↥L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq hcard) with hb
  set c : Module.Basis ι ℝ (EuclideanSpace ℝ ι) := b.ofZLatticeBasis ℝ with hc
  set d := dualBasis (innerₗ (EuclideanSpace ℝ ι)) innerₗ_nondegenerate c with hd
  set T := ((EuclideanSpace.basisFun ι ℝ).toBasis.equiv c (Equiv.refl ι)) with hT
  have hTcont : Continuous ⇑T :=
    LinearMap.continuous_of_finiteDimensional (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  set eL : (ι → ℤ) ≃ L := b.equivFun.symm.toEquiv with heL
  have hTz : ∀ n : ι → ℤ, T (zpoint n) = ((eL n : L) : EuclideanSpace ℝ ι) :=
    fun n => latticeEquiv_zpoint L b n
  have hlinind : LinearIndependent ℤ ⇑d :=
    d.linearIndependent.restrict_scalars (by simpa using Int.cast_injective)
  have hspan : Submodule.span ℤ (Set.range ⇑d) = dualZLattice L :=
    (dualZLattice_eq_span L b).symm
  set bs : Module.Basis ι ℤ (Submodule.span ℤ (Set.range ⇑d)) :=
    Module.Basis.span hlinind with hbs
  set eD : (ι → ℤ) ≃ dualZLattice L :=
    (bs.equivFun.symm.toEquiv).trans (LinearEquiv.ofEq _ _ hspan).toEquiv with heD
  have hadj : ∀ m : ι → ℤ, LinearMap.adjoint
      ((T.symm : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (zpoint m)
      = ((eD m : dualZLattice L) : EuclideanSpace ℝ ι) := by
    intro m
    rw [adjoint_symm_latticeEquiv_zpoint L b m]
    show _ = ((LinearEquiv.ofEq _ _ hspan) (bs.equivFun.symm m) : EuclideanSpace ℝ ι)
    rw [LinearEquiv.coe_ofEq_apply, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).symm
    rw [AddSubgroupClass.coe_zsmul, hbs, Module.Basis.span_apply, Int.cast_smul_eq_zsmul ℝ]
  have h_norm' := fun K => summable_norm_comp_addRight_zpoint T hTcont eL hTz h_norm K
  have h_sum' := summable_fourier_zpoint_of_equiv T hTcont eD hadj h_sum
  have hmain := tsum_eq_tsum_fourier_zpoint (g := g.comp ⟨⇑T, hTcont⟩) h_norm' h_sum'
  rw [tsum_comp_zpoint_of_equiv T hTcont eL hTz g,
    tsum_fourier_zpoint_of_equiv T hTcont eD hadj g, abs_det_latticeEquiv L b] at hmain
  exact hmain

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open MeasureTheory
open scoped Real

variable {ι : Type*} [Fintype ι]

noncomputable def thetaLattice (L : Submodule ℤ (EuclideanSpace ℝ ι)) (t : ℝ) : ℝ :=
  ∑' v : L, Real.exp (-(π * t) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2)

theorem summable_thetaLattice (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t) :
    Summable (fun v : L => Real.exp (-(π * t) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2)) :=
  summable_gaussian_zlattice L (by positivity)

open TopologicalSpace

noncomputable def gaussianCM (t : ℝ) : C(EuclideanSpace ℝ ι, ℂ) :=
  ⟨fun x => Complex.exp (-(π * t : ℂ) * (‖x‖ : ℂ) ^ 2), by fun_prop⟩

theorem norm_gaussianCM_apply (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖gaussianCM t x‖ = Real.exp (-(π * t) * ‖x‖ ^ 2) := by
  simp only [gaussianCM, ContinuousMap.coe_mk]
  rw [Complex.norm_exp]
  have : (-(π * t : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(π * t) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

theorem finite_norm_le_zlattice (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] (R : ℝ) :
    {v : L | ‖(v : EuclideanSpace ℝ ι)‖ ≤ R}.Finite := by
  have hcl : IsClosed (L : Set (EuclideanSpace ℝ ι)) := by
    rw [← Submodule.coe_toAddSubgroup]; exact AddSubgroup.isClosed_of_discreteTopology
  have hfb : (Metric.closedBall 0 R ∩ (L : Set (EuclideanSpace ℝ ι))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hcl
  refine Set.Finite.of_finite_image (hfb.subset ?_) (Subtype.val_injective.injOn)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨by simpa using hz, z.2⟩

theorem summable_norm_restrict_gaussianCM (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t)
    (K : Compacts (EuclideanSpace ℝ ι)) :
    Summable fun v : L =>
      ‖((gaussianCM t).comp (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict
        (K : Set (EuclideanSpace ℝ ι))‖ := by
  obtain ⟨R, hR⟩ := K.2.isBounded.subset_closedBall 0
  set R' := max R 0 with hR'
  have hKR : (K : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : (0 : ℝ) ≤ R' := le_max_right _ _
  refine Summable.of_norm_bounded_eventually
    (g := fun v : L => Real.exp (π * t * R' ^ 2)
      * Real.exp (-(π * t / 2) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2)) ?_ ?_
  · exact (summable_gaussian_zlattice L (by positivity)).mul_left _
  · rw [Filter.eventually_cofinite]
    refine (finite_norm_le_zlattice L R').subset (fun v hv => ?_)
    simp only [Set.mem_ofPred_eq] at hv ⊢
    by_contra hnotle
    rw [not_le] at hnotle
    refine hv ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [← Real.exp_add]
    refine (ContinuousMap.norm_le _ (Real.exp_nonneg _)).mpr (fun x => ?_)
    show ‖gaussianCM t ((x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι))‖ ≤ _
    rw [norm_gaussianCM_apply]
    refine Real.exp_le_exp.mpr ?_
    have hx : ‖(x : EuclideanSpace ℝ ι)‖ ≤ R' := by
      have := hKR x.2
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hvx : ‖(v : EuclideanSpace ℝ ι)‖ - R'
        ≤ ‖(x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι)‖ := by
      have h1 : ‖(v : EuclideanSpace ℝ ι)‖
          ≤ ‖(x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι)‖
            + ‖(x : EuclideanSpace ℝ ι)‖ := by
        calc ‖(v : EuclideanSpace ℝ ι)‖
            = ‖(x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι)
                - (x : EuclideanSpace ℝ ι)‖ := by rw [add_sub_cancel_left]
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hsq : (‖(v : EuclideanSpace ℝ ι)‖ - R') ^ 2
        ≤ ‖(x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι)‖ ^ 2 := by
      refine sq_le_sq' ?_ hvx
      have := norm_nonneg ((x : EuclideanSpace ℝ ι) + (v : EuclideanSpace ℝ ι))
      linarith
    nlinarith [Real.pi_pos, sq_nonneg (‖(v : EuclideanSpace ℝ ι)‖ - 2 * R'), ht.le,
      mul_pos Real.pi_pos ht]

open scoped FourierTransform

set_option maxHeartbeats 650000 in
theorem fourier_gaussian_abstract {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {t : ℝ} (ht : 0 < t) (w : V) :
    𝓕 (fun v : V => Complex.exp (-(π * t : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((t ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(π * ((t⁻¹ : ℝ) : ℂ) : ℂ) * (‖w‖ : ℂ) ^ 2) := by
  have hb : (0 : ℝ) < ((π * t : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re]
    norm_num [Real.pi_pos.le]
    positivity
  have h := fourier_gaussian_innerProductSpace (b := (π * t : ℂ)) hb w
  refine h.trans ?_
  congr 1
  ·
    have h1 : ((π : ℂ) / (π * t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      simp [one_div]
    rw [h1]
    have h2 : ((Module.finrank ℝ V : ℂ) / 2) = (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le)]
    congr 1
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]
  ·
    show _ = Complex.exp (-(π * ((t⁻¹ : ℝ) : ℂ) : ℂ) * (‖w‖ : ℂ) ^ 2)
    congr 1
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht0 : (t : ℂ) ≠ 0 := by
      simpa using ht.ne'
    push_cast
    field_simp

set_option maxHeartbeats 450000 in
theorem fourier_gaussianCM {t : ℝ} (ht : 0 < t) (w : EuclideanSpace ℝ ι) :
    𝓕 (⇑(gaussianCM (ι := ι) t)) w
      = ((t ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) * gaussianCM t⁻¹ w := by
  have h := fourier_gaussian_abstract ht w
  rw [finrank_euclideanSpace] at h
  exact h

theorem summable_fourier_gaussianCM (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t) :
    Summable fun w : dualZLattice L =>
      𝓕 (⇑(gaussianCM (ι := ι) t)) (w : EuclideanSpace ℝ ι) := by
  have h1 : Summable (fun w : dualZLattice L =>
      ((t ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ)
        * gaussianCM (ι := ι) t⁻¹ (w : EuclideanSpace ℝ ι)) := by
    refine Summable.of_norm ?_
    have heq : (fun w : dualZLattice L => ‖((t ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ)
        * gaussianCM (ι := ι) t⁻¹ (w : EuclideanSpace ℝ ι)‖)
        = fun w : dualZLattice L => |t ^ (-(Fintype.card ι : ℝ) / 2)|
            * Real.exp (-(π * t⁻¹) * ‖(w : EuclideanSpace ℝ ι)‖ ^ 2) := by
      funext w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gaussianCM_apply]
    rw [heq]
    exact (summable_gaussian_zlattice (dualZLattice L) (by positivity)).mul_left _
  exact h1.congr (fun w => (fourier_gaussianCM ht _).symm)

theorem ofReal_thetaLattice (M : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology M] [IsZLattice ℝ M] {s : ℝ} (hs : 0 < s) :
    ((thetaLattice M s : ℝ) : ℂ) = ∑' v : M, gaussianCM (ι := ι) s (v : EuclideanSpace ℝ ι) := by
  rw [thetaLattice]
  rw [show ((((∑' v : M, Real.exp (-(π * s) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2)) : ℝ)) : ℂ)
      = Complex.ofRealCLM (∑' v : M, Real.exp (-(π * s) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2))
    from rfl]
  rw [ContinuousLinearMap.map_tsum Complex.ofRealCLM (summable_thetaLattice M hs)]
  refine tsum_congr (fun v => ?_)
  show ((Real.exp (-(π * s) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2) : ℝ) : ℂ) = _
  rw [Complex.ofReal_exp]
  show Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  ring

theorem thetaLattice_transform (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t) :
    thetaLattice L t = (ZLattice.covolume L volume)⁻¹ * t ^ (-(Fintype.card ι : ℝ) / 2)
      * thetaLattice (dualZLattice L) t⁻¹ := by
  have hP := tsum_eq_tsum_fourier_zlattice L (g := gaussianCM t)
    (fun K => summable_norm_restrict_gaussianCM L ht K) (summable_fourier_gaussianCM L ht)
  have h3 : (∑' w : dualZLattice L, 𝓕 (⇑(gaussianCM (ι := ι) t)) (w : EuclideanSpace ℝ ι))
      = ((t ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ)
        * ∑' w : dualZLattice L, gaussianCM (ι := ι) t⁻¹ (w : EuclideanSpace ℝ ι) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun w => fourier_gaussianCM ht _)
  refine Complex.ofReal_injective ?_
  rw [ofReal_thetaLattice L ht, hP, h3, ← ofReal_thetaLattice (dualZLattice L) (inv_pos.mpr ht)]
  push_cast
  rw [Complex.real_smul]
  push_cast
  ring

open scoped RealInnerProductSpace

noncomputable def diagScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i => c i * x i)
  invFun x := WithLp.toLp 2 (fun i => (c i)⁻¹ * x i)
  map_add' x y := by ext i; simp; ring
  map_smul' r x := by ext i; simp; ring
  left_inv x := by
    ext i
    field_simp [hc i]
  right_inv x := by
    ext i
    field_simp [hc i]

omit [Fintype ι] in
theorem diagScale_apply (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (x : EuclideanSpace ℝ ι) (i : ι) :
    diagScale c hc x i = c i * x i := rfl

theorem adjoint_diagScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    LinearMap.adjoint ((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      = ((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr ?_).symm
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : (((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) x) i = c i * x i := rfl
  have h2 : (((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) y) i = c i * y i := rfl
  rw [h1, h2]
  ring

theorem det_diagScale (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    LinearMap.det ((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = ∏ i, c i := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis
      ((diagScale c hc : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [OrthonormalBasis.coe_toBasis]
    show diagScale c hc ((EuclideanSpace.basisFun ι ℝ).toBasis j) i = _
    rw [OrthonormalBasis.coe_toBasis, diagScale_apply]
    rw [EuclideanSpace.basisFun_apply]
    simp
  rw [this, Matrix.det_diagonal]

noncomputable def weightedGaussianCM (c : ι → ℝ) : C(EuclideanSpace ℝ ι, ℂ) :=
  ⟨fun x => Complex.exp (-(π : ℂ) * ∑ i, (c i : ℂ) * (x i : ℂ) ^ 2), by fun_prop⟩

theorem norm_diagScale_sqrt_sq (c : ι → ℝ) (hc : ∀ i, 0 < c i) (x : EuclideanSpace ℝ ι) :
    ‖diagScale (fun i => Real.sqrt (c i)) (fun i => Real.sqrt_ne_zero'.mpr (hc i)) x‖ ^ 2
      = ∑ i, c i * x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diagScale_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hc i).le]

theorem weightedGaussianCM_eq_comp (c : ι → ℝ) (hc : ∀ i, 0 < c i) (x : EuclideanSpace ℝ ι) :
    weightedGaussianCM c x
      = gaussianCM 1 ((diagScale (fun i => Real.sqrt (c i))
          (fun i => Real.sqrt_ne_zero'.mpr (hc i))) x) := by
  simp only [weightedGaussianCM, gaussianCM, ContinuousMap.coe_mk]
  congr 1
  have hn := norm_diagScale_sqrt_sq c hc x
  rw [show ((‖diagScale (fun i => Real.sqrt (c i))
      (fun i => Real.sqrt_ne_zero'.mpr (hc i)) x‖ : ℂ) ^ 2)
      = ((∑ i, c i * x i ^ 2 : ℝ) : ℂ) by rw [← hn]; push_cast; ring]
  push_cast
  ring

omit [Fintype ι] in

theorem diagScale_symm (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    (diagScale c hc).symm = diagScale (fun i => (c i)⁻¹) (fun i => inv_ne_zero (hc i)) := by
  ext x i
  rfl

omit [Fintype ι] in

theorem diagScale_congr {c c' : ι → ℝ} (h : c = c') (hc : ∀ i, c i ≠ 0) :
    diagScale c hc = diagScale c' (h ▸ hc) := by
  subst h
  rfl

theorem fourier_weightedGaussianCM {c : ι → ℝ} (hc : ∀ i, 0 < c i) (w : EuclideanSpace ℝ ι) :
    𝓕 (⇑(weightedGaussianCM (ι := ι) c)) w
      = (Real.sqrt (∏ i, c i))⁻¹ • weightedGaussianCM (fun i => (c i)⁻¹) w := by
  have hsc : ∀ i, Real.sqrt (c i) ≠ 0 := fun i => Real.sqrt_ne_zero'.mpr (hc i)
  have hcoe : (⇑(weightedGaussianCM (ι := ι) c))
      = fun v => (⇑(gaussianCM (ι := ι) 1))
          ((diagScale (fun i => Real.sqrt (c i)) hsc) v) :=
    funext (fun v => weightedGaussianCM_eq_comp c hc v)
  rw [hcoe, fourier_comp_linearEquiv (diagScale (fun i => Real.sqrt (c i)) hsc)
    (⇑(gaussianCM (ι := ι) 1)) w]

  have hdet : |LinearMap.det ((diagScale (fun i => Real.sqrt (c i)) hsc :
      EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹ = (Real.sqrt (∏ i, c i))⁻¹ := by
    rw [det_diagScale, ← Real.sqrt_prod Finset.univ (fun i _ => (hc i).le),
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hadj : LinearMap.adjoint (((diagScale (fun i => Real.sqrt (c i)) hsc).symm :
      EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) w
      = (diagScale (fun i => (Real.sqrt (c i))⁻¹) (fun i => inv_ne_zero (hsc i))) w := by
    rw [diagScale_symm, adjoint_diagScale]
    rfl
  rw [hdet, hadj, fourier_gaussianCM one_pos]
  simp only [inv_one]
  have h1 : ((1 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) = 1 := Real.one_rpow _
  rw [h1]
  push_cast
  rw [one_mul]
  congr 1

  have hw : (fun i => (Real.sqrt (c i))⁻¹) = fun i => Real.sqrt ((c i)⁻¹) := by
    funext i
    rw [Real.sqrt_inv]
  rw [diagScale_congr hw]
  exact (weightedGaussianCM_eq_comp (fun i => (c i)⁻¹) (fun i => inv_pos.mpr (hc i)) w).symm

theorem norm_weightedGaussianCM_apply (c : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ‖weightedGaussianCM c y‖ = Real.exp (-π * ∑ i, c i * y i ^ 2) := by
  simp only [weightedGaussianCM, ContinuousMap.coe_mk]
  rw [Complex.norm_exp]
  have : (-(π : ℂ) * ∑ i, (c i : ℂ) * (y i : ℂ) ^ 2)
      = ((-π * ∑ i, c i * y i ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_re]

theorem norm_sq_eq_sum (y : EuclideanSpace ℝ ι) : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])

theorem norm_weightedGaussianCM_le (c : ι → ℝ) {a : ℝ} (hca : ∀ i, a ≤ c i)
    (y : EuclideanSpace ℝ ι) :
    ‖weightedGaussianCM c y‖ ≤ ‖gaussianCM a y‖ := by
  rw [norm_weightedGaussianCM_apply, norm_gaussianCM_apply]
  refine Real.exp_le_exp.mpr ?_
  rw [norm_sq_eq_sum]
  have hle : a * ∑ i, y i ^ 2 ≤ ∑ i, c i * y i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := sq_nonneg (y i)
    nlinarith [hca i]
  nlinarith [Real.pi_pos]

theorem summable_norm_restrict_weightedGaussianCM (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hca : ∀ i, a ≤ c i) (K : Compacts (EuclideanSpace ℝ ι)) :
    Summable fun v : L =>
      ‖((weightedGaussianCM c).comp (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict
        (K : Set (EuclideanSpace ℝ ι))‖ := by
  refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => ?_)
    (summable_norm_restrict_gaussianCM L ha K)
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x => ?_)
  refine le_trans ?_ (ContinuousMap.norm_coe_le_norm
    (((gaussianCM a).comp (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict
      (K : Set (EuclideanSpace ℝ ι))) x)
  exact norm_weightedGaussianCM_le c hca _

theorem summable_fourier_weightedGaussianCM (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {B : ℝ} (hB : 0 < B) (hcB : ∀ i, c i ≤ B) :
    Summable fun w : dualZLattice L =>
      𝓕 (⇑(weightedGaussianCM (ι := ι) c)) (w : EuclideanSpace ℝ ι) := by
  have hb : ∀ i, B⁻¹ ≤ (c i)⁻¹ := fun i => (inv_le_inv₀ hB (hc i)).mpr (hcB i)
  have h1 : Summable (fun w : dualZLattice L =>
      (Real.sqrt (∏ i, c i))⁻¹
        • weightedGaussianCM (ι := ι) (fun i => (c i)⁻¹) (w : EuclideanSpace ℝ ι)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun w => norm_nonneg _) (fun w => ?_)
      ((summable_gaussian_zlattice (dualZLattice L)
        (show (0:ℝ) < π * B⁻¹ by positivity)).mul_left |(Real.sqrt (∏ i, c i))⁻¹|)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 := norm_weightedGaussianCM_le (fun i => (c i)⁻¹) hb
      ((w : EuclideanSpace ℝ ι))
    rw [norm_gaussianCM_apply] at h2
    exact h2
  exact h1.congr (fun w => (fourier_weightedGaussianCM hc _).symm)

theorem ofReal_weightedTheta (M : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology M] [IsZLattice ℝ M] {d : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (hdb : ∀ i, b ≤ d i) :
    ((∑' v : M, Real.exp (-π * ∑ i, d i * ((v : EuclideanSpace ℝ ι) i) ^ 2) : ℝ) : ℂ)
      = ∑' v : M, weightedGaussianCM (ι := ι) d (v : EuclideanSpace ℝ ι) := by
  have hsummable : Summable (fun v : M =>
      Real.exp (-π * ∑ i, d i * ((v : EuclideanSpace ℝ ι) i) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun v => (Real.exp_pos _).le) (fun v => ?_)
      (summable_gaussian_zlattice M (show (0:ℝ) < π * b by positivity))
    have h2 := norm_weightedGaussianCM_le d hdb ((v : EuclideanSpace ℝ ι))
    rw [norm_gaussianCM_apply, norm_weightedGaussianCM_apply] at h2
    exact h2
  rw [show ((((∑' v : M, Real.exp (-π * ∑ i, d i * ((v : EuclideanSpace ℝ ι) i) ^ 2)) : ℝ)) : ℂ)
      = Complex.ofRealCLM (∑' v : M,
          Real.exp (-π * ∑ i, d i * ((v : EuclideanSpace ℝ ι) i) ^ 2)) from rfl]
  rw [ContinuousLinearMap.map_tsum Complex.ofRealCLM hsummable]
  refine tsum_congr (fun v => ?_)
  show ((Real.exp (-π * ∑ i, d i * ((v : EuclideanSpace ℝ ι) i) ^ 2) : ℝ) : ℂ) = _
  rw [Complex.ofReal_exp]
  show Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  ring

theorem weightedThetaLattice_transform (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∑' v : L, Real.exp (-π * ∑ i, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2)
      = (ZLattice.covolume L volume)⁻¹ * (Real.sqrt (∏ i, c i))⁻¹
        * ∑' w : dualZLattice L,
            Real.exp (-π * ∑ i, (c i)⁻¹ * ((w : EuclideanSpace ℝ ι) i) ^ 2) := by
  obtain ⟨a, ha, hca⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ c i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty c, ?_,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
      rw [Finset.lt_inf'_iff]
      exact fun i _ => hc i
  obtain ⟨B, hB, hcB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, c i ≤ B := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty c, ?_,
        fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩
      obtain ⟨i⟩ := h
      exact lt_of_lt_of_le (hc i) (Finset.le_sup' _ (Finset.mem_univ i))
  have hbinv : ∀ i, B⁻¹ ≤ (c i)⁻¹ := fun i => (inv_le_inv₀ hB (hc i)).mpr (hcB i)
  have hP := tsum_eq_tsum_fourier_zlattice L (g := weightedGaussianCM c)
    (fun K => summable_norm_restrict_weightedGaussianCM L ha hca K)
    (summable_fourier_weightedGaussianCM L hc hB hcB)
  have h3 : (∑' w : dualZLattice L,
      𝓕 (⇑(weightedGaussianCM (ι := ι) c)) (w : EuclideanSpace ℝ ι))
      = (Real.sqrt (∏ i, c i))⁻¹
        • ∑' w : dualZLattice L,
            weightedGaussianCM (ι := ι) (fun i => (c i)⁻¹) (w : EuclideanSpace ℝ ι) := by
    rw [← tsum_const_smul'']
    exact tsum_congr (fun w => fourier_weightedGaussianCM hc _)
  refine Complex.ofReal_injective ?_
  rw [ofReal_weightedTheta L ha hca, hP, h3,
    ← ofReal_weightedTheta (dualZLattice L) (show (0:ℝ) < B⁻¹ by positivity) hbinv]
  push_cast
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end
