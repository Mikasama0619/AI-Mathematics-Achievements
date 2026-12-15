import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Conjectures.Goldbach.Anon16Fermat5p17.ZimOne

/- Adapted with changed modules for 5p17 from mt0-svg/furio-lombardo-quartic
at revision 3de560554b6c666e290e57d13402f3fac6395e1f, Apache-2.0.
AINTLIB: Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

noncomputable def euclideanIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I) (euclidean.toMixed K).toLinearMap

open scoped Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (euclideanIdealLattice K I) := by
  exact inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (euclidean.toMixed K).toLinearMap))

open scoped Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : IsZLattice ℝ (euclideanIdealLattice K I) := by
  exact inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (euclidean.toMixed K).toLinearMap))

open scoped Classical in

noncomputable def idealZLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  ZLattice.comap ℝ (euclideanIdealLattice K I)
    ((euclidean.stdOrthonormalBasis K).repr.symm.toContinuousLinearEquiv).toLinearMap

open scoped Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : DiscreteTopology (idealZLattice K I) := by
  exact inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ (euclideanIdealLattice K I)
    ((euclidean.stdOrthonormalBasis K).repr.symm.toContinuousLinearEquiv).toLinearMap))

open scoped Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : IsZLattice ℝ (idealZLattice K I) := by
  exact inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ (euclideanIdealLattice K I)
    ((euclidean.stdOrthonormalBasis K).repr.symm.toContinuousLinearEquiv).toLinearMap))

open scoped Classical in

theorem covolume_idealZLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (idealZLattice K I) volume
      = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K))
          * (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |discr K| := by
  unfold idealZLattice euclideanIdealLattice
  rw [ZLattice.covolume_comap _ _ _
      ((euclidean.stdOrthonormalBasis K).measurePreserving_repr_symm),
    ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
    covolume_idealLattice]

open scoped Real

open scoped Classical in

noncomputable def idealTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℝ :=
  thetaLattice (idealZLattice K I) t

open scoped Classical in

theorem idealTheta_transform (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    idealTheta K I t
      = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K))
            * (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |discr K|)⁻¹
          * t ^ (-(Fintype.card (index K) : ℝ) / 2)
          * thetaLattice (dualZLattice (idealZLattice K I)) t⁻¹ := by
  rw [idealTheta, thetaLattice_transform (idealZLattice K I) ht, covolume_idealZLattice]

open scoped Classical in

noncomputable def embeddingCoords (x : K) : EuclideanSpace ℝ (index K) :=
  (euclidean.stdOrthonormalBasis K).repr ((euclidean.toMixed K).symm (mixedEmbedding K x))

open scoped Classical in
theorem embeddingCoords_apply (x : K) (i : index K) :
    embeddingCoords K x i = (stdBasis K).repr (mixedEmbedding K x) i := by
  rw [embeddingCoords]
  have h2 : (euclidean.stdOrthonormalBasis K).toBasis.repr
      ((euclidean.toMixed K).symm (mixedEmbedding K x)) i
      = (stdBasis K).repr (mixedEmbedding K x) i := by
    rw [← euclidean.stdOrthonormalBasis_map_eq K, Module.Basis.map_repr]
    simp
  rw [← h2, OrthonormalBasis.coe_toBasis_repr_apply]

open scoped Classical in
theorem embeddingCoords_isReal (x : K) (w : {w : InfinitePlace K // IsReal w}) :
    embeddingCoords K x (Sum.inl w) = embedding_of_isReal w.2 x := by
  rw [embeddingCoords_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]

open scoped Classical in
theorem embeddingCoords_isComplex_fst (x : K) (w : {w : InfinitePlace K // IsComplex w}) :
    embeddingCoords K x (Sum.inr ⟨w, 0⟩) = ((w : InfinitePlace K).embedding x).re := by
  rw [embeddingCoords_apply, stdBasis_apply_isComplex_fst, mixedEmbedding_apply_isComplex]

open scoped Classical in
theorem embeddingCoords_isComplex_snd (x : K) (w : {w : InfinitePlace K // IsComplex w}) :
    embeddingCoords K x (Sum.inr ⟨w, 1⟩) = ((w : InfinitePlace K).embedding x).im := by
  rw [embeddingCoords_apply, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex]

noncomputable def dualityWeights : index K → ℝ :=
  Sum.elim (fun _ => 1) (fun p => if p.2 = 0 then 2 else -2)

omit [NumberField K] in
theorem dualityWeights_ne_zero : ∀ i, dualityWeights K i ≠ 0 := by
  rintro (w | ⟨w, j⟩)
  · norm_num [dualityWeights]
  · fin_cases j <;> norm_num [dualityWeights]

open scoped RealInnerProductSpace in
open scoped Classical in

set_option maxHeartbeats 550000 in
theorem inner_diagScale_embeddingCoords (a b : K) :
    ⟪(diagScale (dualityWeights K) (dualityWeights_ne_zero K)) (embeddingCoords K b),
      embeddingCoords K a⟫ = ((Algebra.trace ℚ K (b * a) : ℚ) : ℝ) := by
  have h1 : ((Algebra.trace ℚ K (b * a) : ℚ) : ℂ) = ∑ τ : K →+* ℂ, τ (b * a) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ,
      ← Equiv.sum_comp (RingHom.equivRatAlgHom (R := K) (S := ℂ))]
    rfl
  have h2 : ((Algebra.trace ℚ K (b * a) : ℚ) : ℝ) = ∑ τ : K →+* ℂ, (τ (b * a)).re := by
    have h := congrArg Complex.re h1
    simpa using h
  rw [h2, ← Equiv.sum_comp (indexEquiv K) (fun τ => (τ (b * a)).re)]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  ·
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hD : (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
        (embeddingCoords K b) (Sum.inl w) = embedding_of_isReal w.2 b := by
      rw [diagScale_apply, embeddingCoords_isReal]
      simp [dualityWeights]
    rw [hD, embeddingCoords_isReal, indexEquiv_apply_isReal]
    have hre : ((w : InfinitePlace K).embedding (b * a)).re
        = embedding_of_isReal w.2 (b * a) := by
      rw [← embedding_of_isReal_apply w.2, Complex.ofReal_re]
    rw [hre, map_mul]
    ring
  ·
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hD0 : (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
        (embeddingCoords K b) (Sum.inr (w, 0))
        = 2 * ((w : InfinitePlace K).embedding b).re := by
      rw [diagScale_apply, embeddingCoords_isComplex_fst]
      simp [dualityWeights]
    have hD1 : (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
        (embeddingCoords K b) (Sum.inr (w, 1))
        = -2 * ((w : InfinitePlace K).embedding b).im := by
      rw [diagScale_apply, embeddingCoords_isComplex_snd]
      simp [dualityWeights]
    rw [hD0, hD1, embeddingCoords_isComplex_fst, embeddingCoords_isComplex_snd,
      indexEquiv_apply_isComplex_fst, indexEquiv_apply_isComplex_snd,
      ComplexEmbedding.conjugate_coe_eq]
    simp only [map_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

open scoped Classical in

theorem mem_idealZLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : EuclideanSpace ℝ (index K)) :
    x ∈ idealZLattice K I
      ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), embeddingCoords K a = x := by
  rw [idealZLattice, euclideanIdealLattice]
  rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
    ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe, mem_idealLattice]
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [embeddingCoords]
    have h1 : (euclidean.toMixed K).symm (mixedEmbedding K a)
        = ((euclidean.stdOrthonormalBasis K).repr.symm.toContinuousLinearEquiv).toLinearMap x := by
      rw [hax]
      simp
    rw [h1]
    simp
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [embeddingCoords]
    simp

theorem fracAbsNorm_inv (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) :
    FractionalIdeal.absNorm J⁻¹ = (FractionalIdeal.absNorm J)⁻¹ := by
  have h1 : J * J⁻¹ = 1 := mul_inv_cancel₀ hJ
  have h2 := congrArg FractionalIdeal.absNorm h1
  rw [map_mul, FractionalIdeal.absNorm_one] at h2
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h2)

noncomputable def dualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

theorem absNorm_dualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm ((dualIdealUnit K I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)
      = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K))⁻¹
          * (((discr K).natAbs : ℚ))⁻¹ := by
  have hcoe : ((dualIdealUnit K I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    rfl
  rw [hcoe, FractionalIdeal.dual_eq_mul_inv, map_mul]
  have hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
      = ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  have hne : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  rw [hdual1, fracAbsNorm_inv K _ hne, fracAbsNorm_inv K _ (Units.ne_zero I),
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K (𝓞 K), mul_comm]

open scoped Classical in

theorem prod_dualityWeights :
    (∏ i : index K, dualityWeights K i) = (-4 : ℝ) ^ nrComplexPlaces K := by
  rw [Fintype.prod_sum_type]
  have h1 : (∏ w : {w : InfinitePlace K // IsReal w}, dualityWeights K (Sum.inl w)) = 1 := by
    refine Finset.prod_eq_one (fun w _ => ?_)
    simp [dualityWeights]
  rw [h1, one_mul, Fintype.prod_prod_type]
  have h2 : ∀ w : {w : InfinitePlace K // IsComplex w},
      (∏ j : Fin 2, dualityWeights K (Sum.inr (w, j))) = -4 := by
    intro w
    rw [Fin.prod_univ_two]
    simp [dualityWeights]
    norm_num
  rw [Finset.prod_congr rfl (fun w _ => h2 w), Finset.prod_const, nrComplexPlaces]
  simp

open scoped RealInnerProductSpace Classical in

set_option maxHeartbeats 550000 in
theorem comap_le_dualZLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.comap ℝ (idealZLattice K (dualIdealUnit K I))
        ((diagScale (dualityWeights K)
          (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv.toLinearMap)
      ≤ dualZLattice (idealZLattice K I) := by
  intro x hx
  rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    mem_idealZLattice] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hx' : x = (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
      (embeddingCoords K y) := by
    rw [hyx]
    show x = (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
      ((diagScale (dualityWeights K) (dualityWeights_ne_zero K)).symm x)
    rw [LinearEquiv.apply_symm_apply]
  rw [mem_dualZLattice]
  intro v hv
  rw [mem_idealZLattice] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  rw [innerₗ_apply_apply, hx', inner_diagScale_embeddingCoords]
  have htr : Algebra.trace ℚ K (y * a) ∈ (algebraMap ℤ ℚ).range := by
    have hmem := (FractionalIdeal.mem_dual (Units.ne_zero I)).mp hy a ha
    rwa [Algebra.traceForm_apply] at hmem
  obtain ⟨n, hn⟩ := htr
  rw [Submodule.mem_one]
  refine ⟨n, ?_⟩
  rw [← hn]
  rfl

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem dualZLattice_idealZLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    dualZLattice (idealZLattice K I)
      = ZLattice.comap ℝ (idealZLattice K (dualIdealUnit K I))
          ((diagScale (dualityWeights K)
            (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv.toLinearMap) := by
  refine (eq_of_le_of_covolume_eq _ _ (comap_le_dualZLattice K I) ?_).symm
  rw [covolume_zlattice_comap, covolume_idealZLattice]
  have hdet : |LinearMap.det ((((diagScale (dualityWeights K)
      (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv).symm :
        EuclideanSpace ℝ (index K) →ₗ[ℝ] EuclideanSpace ℝ (index K)))|
      = 4 ^ nrComplexPlaces K := by
    have heq : ((((diagScale (dualityWeights K)
        (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv).symm :
          EuclideanSpace ℝ (index K) →ₗ[ℝ] EuclideanSpace ℝ (index K)))
        = ((diagScale (dualityWeights K) (dualityWeights_ne_zero K) :
            EuclideanSpace ℝ (index K) ≃ₗ[ℝ] EuclideanSpace ℝ (index K)) :
          EuclideanSpace ℝ (index K) →ₗ[ℝ] EuclideanSpace ℝ (index K)) := rfl
    rw [heq, det_diagScale, prod_dualityWeights, abs_pow]
    norm_num
  rw [hdet]

  have hrec := covolume_dualZLattice_mul (idealZLattice K I)
  have hLI := covolume_idealZLattice K I
  have hposq : (0:ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [lt_iff_le_and_ne]
    refine ⟨FractionalIdeal.absNorm_nonneg _, ?_⟩
    symm
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
    exact Units.ne_zero I
  have hpos : (0:ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast hposq
  have hdisc : (0:ℝ) < Real.sqrt |(discr K : ℝ)| := by
    rw [Real.sqrt_pos]
    rw [abs_pos]
    exact_mod_cast discr_ne_zero K
  have hdual : ZLattice.covolume (dualZLattice (idealZLattice K I)) volume
      = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
          * (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|)⁻¹ := by
    rw [← hLI]
    exact eq_inv_of_mul_eq_one_left hrec
  rw [hdual, absNorm_dualIdealUnit]
  have hsq : Real.sqrt |(discr K : ℝ)| * Real.sqrt |(discr K : ℝ)| = |(discr K : ℝ)| :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hnat : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast
  rw [hnat, ← hsq]
  field_simp
  ring_nf
  rw [Real.sqrt_sq (Real.sqrt_nonneg _), mul_comm (nrComplexPlaces K) 2, pow_mul,
    mul_assoc, ← mul_pow]
  norm_num

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K]

theorem finrank_pos_real : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  positivity

omit [NumberField K] in

theorem mult_ne_zero_real (w : InfinitePlace K) : (mult w : ℝ) ≠ 0 := by
  have := mult_pos (w := w)
  positivity

noncomputable def placeWeights (c : InfinitePlace K → ℝ) : index K → ℝ :=
  Sum.elim (fun w => c w) (fun p => c p.1)

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem sum_placeWeights_embeddingCoords_sq (c : InfinitePlace K → ℝ) (x : K) :
    (∑ i : index K, placeWeights K c i * embeddingCoords K x i ^ 2)
      = ∑ w : InfinitePlace K, c w * (w x) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype IsReal (fun w : InfinitePlace K => c w * (w x) ^ 2)]
  congr 1
  ·
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [embeddingCoords_isReal]
    have h1 : (w : InfinitePlace K) x = ‖(w : InfinitePlace K).embedding x‖ :=
      (norm_embedding_eq _ x).symm
    have h2 : ((w : InfinitePlace K).embedding x) = ((embedding_of_isReal w.2 x : ℝ) : ℂ) :=
      (embedding_of_isReal_apply w.2 x).symm
    rw [h1, h2, Complex.norm_real, placeWeights]
    simp [sq_abs]
  ·
    have hre : (∑ i : {w : InfinitePlace K // ¬ IsReal w}, c ↑i * ((i : InfinitePlace K) x) ^ 2)
        = ∑ w : {w : InfinitePlace K // IsComplex w}, c ↑w * ((w : InfinitePlace K) x) ^ 2 :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight
        (fun w : InfinitePlace K => not_isReal_iff_isComplex)) _ _ (fun w => rfl)
    rw [hre]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Fin.sum_univ_two, embeddingCoords_isComplex_fst, embeddingCoords_isComplex_snd]
    have h1 : (w : InfinitePlace K) x = ‖(w : InfinitePlace K).embedding x‖ :=
      (norm_embedding_eq _ x).symm
    have h2 : ‖(w : InfinitePlace K).embedding x‖ ^ 2
        = ((w : InfinitePlace K).embedding x).re ^ 2
          + ((w : InfinitePlace K).embedding x).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h1, h2, placeWeights]
    simp only [Sum.elim_inr]
    ring

open scoped Classical in

noncomputable def heckeTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : InfinitePlace K → ℝ) : ℝ :=
  ∑' v : idealZLattice K I, Real.exp (-π * ∑ i : index K,
    placeWeights K c i * ((v : EuclideanSpace ℝ (index K)) i) ^ 2)

open scoped Classical in

noncomputable def mulCoords (x : K) :
    EuclideanSpace ℝ (index K) →ₗ[ℝ] EuclideanSpace ℝ (index K) :=
  ((((euclidean.stdOrthonormalBasis K).repr.toLinearEquiv.toLinearMap).comp
      ((euclidean.toMixed K).symm.toLinearMap)).comp
    (LinearMap.mulLeft ℝ (mixedEmbedding K x))).comp
    (((euclidean.toMixed K).toLinearMap).comp
      ((euclidean.stdOrthonormalBasis K).repr.symm.toLinearEquiv.toLinearMap))

open scoped Classical in
theorem mulCoords_embeddingCoords (x a : K) :
    mulCoords K x (embeddingCoords K a) = embeddingCoords K (x * a) := by
  rw [mulCoords, embeddingCoords, embeddingCoords]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  rw [LinearIsometryEquiv.symm_apply_apply]
  show (euclidean.stdOrthonormalBasis K).repr ((euclidean.toMixed K).symm
    (mixedEmbedding K x * ((euclidean.toMixed K) ((euclidean.toMixed K).symm
      (mixedEmbedding K a))))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ← map_mul]

open scoped Classical in

noncomputable def unitMulLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (ε : (𝓞 K)ˣ) :
    idealZLattice K I ≃ idealZLattice K I where
  toFun v := ⟨mulCoords K (algebraMap (𝓞 K) K (ε : 𝓞 K)) v, by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    rw [mem_idealZLattice]
    refine ⟨algebraMap (𝓞 K) K (ε : 𝓞 K) * a, ?_, by rw [← hva, mulCoords_embeddingCoords]⟩
    have := Submodule.smul_mem ((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) (ε : 𝓞 K) ha
    rwa [Algebra.smul_def] at this⟩
  invFun v := ⟨mulCoords K (algebraMap (𝓞 K) K ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) v, by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    rw [mem_idealZLattice]
    refine ⟨algebraMap (𝓞 K) K ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a, ?_,
      by rw [← hva, mulCoords_embeddingCoords]⟩
    have := Submodule.smul_mem ((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ha
    rwa [Algebra.smul_def] at this⟩
  left_inv v := by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    refine Subtype.ext ?_
    show mulCoords K _ (mulCoords K _ (v : EuclideanSpace ℝ (index K)))
      = (v : EuclideanSpace ℝ (index K))
    rw [← hva, mulCoords_embeddingCoords, mulCoords_embeddingCoords, ← mul_assoc,
      ← map_mul]
    norm_cast
    rw [inv_mul_cancel ε]
    simp
  right_inv v := by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    refine Subtype.ext ?_
    show mulCoords K _ (mulCoords K _ (v : EuclideanSpace ℝ (index K)))
      = (v : EuclideanSpace ℝ (index K))
    rw [← hva, mulCoords_embeddingCoords, mulCoords_embeddingCoords, ← mul_assoc,
      ← map_mul]
    norm_cast
    rw [mul_inv_cancel ε]
    simp

open scoped Classical in

theorem heckeTheta_unit_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (ε : (𝓞 K)ˣ)
    (c : InfinitePlace K → ℝ) :
    heckeTheta K I (fun w => (w (algebraMap (𝓞 K) K (ε : 𝓞 K))) ^ 2 * c w)
      = heckeTheta K I c := by
  rw [heckeTheta, heckeTheta]
  conv_rhs => rw [← Equiv.tsum_eq (unitMulLatticeEquiv K I ε)]
  refine tsum_congr (fun v => ?_)
  obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
  congr 1
  have hcoe : ((unitMulLatticeEquiv K I ε v : idealZLattice K I) :
      EuclideanSpace ℝ (index K))
      = embeddingCoords K (algebraMap (𝓞 K) K (ε : 𝓞 K) * a) := by
    show mulCoords K _ (v : EuclideanSpace ℝ (index K)) = _
    rw [← hva, mulCoords_embeddingCoords]
  rw [hcoe, ← hva, sum_placeWeights_embeddingCoords_sq, sum_placeWeights_embeddingCoords_sq]
  refine congrArg (fun r => -π * r) ?_
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_mul, mul_pow]
  ring

open scoped Classical in

noncomputable def dualPlaceWeights (c : InfinitePlace K → ℝ) : InfinitePlace K → ℝ :=
  fun w => if IsReal w then (c w)⁻¹ else 4 * (c w)⁻¹

open scoped Classical in
omit [NumberField K] in
theorem placeWeights_dualPlaceWeights (c : InfinitePlace K → ℝ) (i : index K) :
    placeWeights K (dualPlaceWeights K c) i
      = (placeWeights K c i)⁻¹ * (dualityWeights K i) ^ 2 := by
  rcases i with w | ⟨w, j⟩
  · simp only [placeWeights, Sum.elim_inl, dualPlaceWeights, dualityWeights, ite_eq_left w.2]
    norm_num
  · simp only [placeWeights, Sum.elim_inr, dualPlaceWeights, dualityWeights]
    rw [ite_eq_right (by rw [not_isReal_iff_isComplex]; exact w.2)]
    fin_cases j <;> norm_num <;> ring

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem heckeTheta_inversion (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w) :
    heckeTheta K I c
      = (ZLattice.covolume (idealZLattice K I) volume)⁻¹
        * (Real.sqrt (∏ i, placeWeights K c i))⁻¹
        * heckeTheta K (dualIdealUnit K I) (dualPlaceWeights K c) := by
  have hpos : ∀ i, 0 < placeWeights K c i := by
    rintro (w | ⟨w, j⟩) <;> exact hc _
  rw [heckeTheta, weightedThetaLattice_transform (idealZLattice K I) hpos]
  congr 1
  rw [dualZLattice_idealZLattice K I, heckeTheta,
    ← Equiv.tsum_eq (ZLattice.comap_equiv ℝ (idealZLattice K (dualIdealUnit K I))
      ((diagScale (dualityWeights K)
        (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv.toLinearEquiv)).toEquiv]
  refine tsum_congr (fun v => ?_)
  congr 1
  simp only [LinearEquiv.coe_toEquiv, ZLattice.comap_equiv_apply]
  refine congrArg (fun r => -π * r) ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : (((diagScale (dualityWeights K)
      (dualityWeights_ne_zero K)).symm.toContinuousLinearEquiv.toLinearEquiv).symm)
        ((v : EuclideanSpace ℝ (index K)))
      = (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
          ((v : EuclideanSpace ℝ (index K))) := rfl
  rw [he, placeWeights_dualPlaceWeights, diagScale_apply, mul_pow]
  ring

open scoped Classical in

noncomputable def fullLog (u : logSpace K) : InfinitePlace K → ℝ := fun w =>
  if h : w = (w₀ : InfinitePlace K) then
    -∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, u w'
  else u ⟨w, h⟩

open scoped Classical in
theorem fullLog_logEmbedding (ε : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fullLog K (logEmbedding K (Additive.ofMul ε)) w
      = mult w * Real.log (w (algebraMap (𝓞 K) K (ε : 𝓞 K))) := by
  rw [fullLog]
  split_ifs with h
  · rw [sum_logEmbedding_component, h]
    ring
  · rw [logEmbedding_component]

open scoped Classical in
theorem fullLog_add (u v : logSpace K) :
    fullLog K (u + v) = fullLog K u + fullLog K v := by
  funext w
  simp only [fullLog, Pi.add_apply]
  split_ifs with h
  · rw [Finset.sum_add_distrib]
    ring
  · rfl

open scoped Classical in

noncomputable def heckeWeights (t : ℝ) (u : logSpace K) : InfinitePlace K → ℝ := fun w =>
  t ^ ((1 : ℝ) / (Module.finrank ℚ K)) * Real.exp (2 * fullLog K u w / mult w)

theorem heckeWeights_pos {t : ℝ} (ht : 0 < t) (u : logSpace K) (w : InfinitePlace K) :
    0 < heckeWeights K t u w := by
  rw [heckeWeights]
  positivity

open scoped Classical in

theorem heckeWeights_add_logEmbedding (t : ℝ) (u : logSpace K) (ε : (𝓞 K)ˣ) :
    heckeWeights K t (u + logEmbedding K (Additive.ofMul ε))
      = fun w => (w (algebraMap (𝓞 K) K (ε : 𝓞 K))) ^ 2 * heckeWeights K t u w := by
  funext w
  rw [heckeWeights, heckeWeights, fullLog_add, Pi.add_apply, fullLog_logEmbedding]
  have hmult : (mult w : ℝ) ≠ 0 := mult_ne_zero_real K w
  have hpos : 0 < w (algebraMap (𝓞 K) K (ε : 𝓞 K)) := by
    rw [pos_iff]
    simp only [ne_eq, RingOfIntegers.coe_eq_zero_iff]
    exact Units.ne_zero ε
  rw [mul_add, add_div, Real.exp_add]
  have h2 : 2 * ((mult w : ℝ) * Real.log (w (algebraMap (𝓞 K) K (ε : 𝓞 K)))) / (mult w : ℝ)
      = 2 * Real.log (w (algebraMap (𝓞 K) K (ε : 𝓞 K))) := by
    field_simp
  have h3 : Real.exp (2 * Real.log (w (algebraMap (𝓞 K) K (ε : 𝓞 K))))
      = (w (algebraMap (𝓞 K) K (ε : 𝓞 K))) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hpos]
    ring
  rw [h2, h3]
  ring

open scoped Classical in

theorem heckeTheta_heckeWeights_periodic (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : logSpace K) (ε : (𝓞 K)ˣ) :
    heckeTheta K I (heckeWeights K t (u + logEmbedding K (Additive.ofMul ε)))
      = heckeTheta K I (heckeWeights K t u) := by
  rw [heckeWeights_add_logEmbedding]
  exact heckeTheta_unit_mul K I ε _

open scoped Classical in
theorem sum_fullLog (u : logSpace K) : ∑ w : InfinitePlace K, fullLog K u w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  have h1 : fullLog K u (w₀ : InfinitePlace K)
      = -∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, u w' := by
    rw [fullLog]
    exact dite_eq_left rfl
  have h2 : ∀ w : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)},
      fullLog K u (w : InfinitePlace K) = u w := by
    intro w
    rw [fullLog, dite_eq_right w.2]
  rw [h1, Finset.sum_congr rfl (fun w _ => h2 w)]
  ring

open scoped Classical in

theorem prod_heckeWeights_pow_mult {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    ∏ w : InfinitePlace K, (heckeWeights K t u w) ^ mult w = t := by
  have hn : (0:ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  have hexp : ∀ w : InfinitePlace K,
      (Real.exp (2 * fullLog K u w / mult w)) ^ mult w = Real.exp (2 * fullLog K u w) := by
    intro w
    rw [← Real.exp_nat_mul]
    congr 1
    have hm : (mult w : ℝ) ≠ 0 := mult_ne_zero_real K w
    field_simp
  simp_rw [heckeWeights, mul_pow, hexp]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
    ← Real.rpow_natCast (t ^ ((1:ℝ) / (Module.finrank ℚ K))), ← Real.rpow_mul ht.le,
    sum_mult_eq]
  rw [show (∑ x : InfinitePlace K, 2 * fullLog K u x) = 0 by
    rw [← Finset.mul_sum, sum_fullLog, mul_zero]]
  rw [Real.exp_zero, mul_one, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

open scoped Classical in

noncomputable def heckeG (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℝ :=
  (torsionOrder K : ℝ)⁻¹ *
    ∫ u in ZSpan.fundamentalDomain
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
      heckeTheta K I (heckeWeights K t u)

open scoped Classical in

theorem fullLog_neg (u : logSpace K) : fullLog K (-u) = -fullLog K u := by
  funext w
  simp only [fullLog, Pi.neg_apply]
  split_ifs with h
  · rw [Finset.sum_neg_distrib]
  · rfl

open scoped Classical in

theorem dualPlaceWeights_heckeWeights {t : ℝ} (ht : 0 < t) (u : logSpace K)
    (w : InfinitePlace K) :
    dualPlaceWeights K (heckeWeights K t u) w
      = (if IsReal w then 1 else 4) * heckeWeights K t⁻¹ (-u) w := by
  rw [dualPlaceWeights, heckeWeights, heckeWeights, fullLog_neg]
  have hn : (0:ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  have hinv : (t ^ ((1:ℝ) / (Module.finrank ℚ K)))⁻¹
      = t⁻¹ ^ ((1:ℝ) / (Module.finrank ℚ K)) := by
    rw [← Real.rpow_neg ht.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have hexp : (Real.exp (2 * fullLog K u w / mult w))⁻¹
      = Real.exp (2 * -fullLog K u w / mult w) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [mul_inv, hinv, hexp]
  simp only [Pi.neg_apply]
  split_ifs <;> ring

open scoped Classical in

theorem prod_placeWeights (c : InfinitePlace K → ℝ) :
    (∏ i : index K, placeWeights K c i) = ∏ w : InfinitePlace K, c w ^ mult w := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type,
    ← Fintype.prod_subtype_mul_prod_subtype IsReal (fun w : InfinitePlace K => c w ^ mult w)]
  congr 1
  · refine Finset.prod_congr rfl (fun w _ => ?_)
    simp only [placeWeights, Sum.elim_inl]
    rw [mult, ite_eq_left w.2, pow_one]
  · have hre : (∏ i : {w : InfinitePlace K // ¬ IsReal w}, c ↑i ^ mult (i : InfinitePlace K))
        = ∏ w : {w : InfinitePlace K // IsComplex w}, c ↑w ^ mult (w : InfinitePlace K) :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight
        (fun w : InfinitePlace K => not_isReal_iff_isComplex)) _ _ (fun w => rfl)
    rw [hre]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [Fin.prod_univ_two]
    simp only [placeWeights, Sum.elim_inr]
    rw [mult, ite_eq_right (by rw [not_isReal_iff_isComplex]; exact w.2)]
    ring

open scoped Classical in

theorem prod_placeWeights_heckeWeights {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    (∏ i : index K, placeWeights K (heckeWeights K t u) i) = t := by
  rw [prod_placeWeights]
  exact prod_heckeWeights_pow_mult K ht u

open scoped Classical in

theorem fullLog_restrict (y : InfinitePlace K → ℝ) (hy : ∑ w, y w = 0) :
    fullLog K (fun w : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)} => y w) = y := by
  funext w
  rw [fullLog]
  split_ifs with h
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at hy
    rw [h]
    linarith
  · rfl

open scoped Classical in

noncomputable def dualShift : logSpace K :=
  fun w => (mult (w : InfinitePlace K) : ℝ) / 2 *
    ((if IsReal (w : InfinitePlace K) then 0 else Real.log 4)
      - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)

open scoped Classical in
set_option maxHeartbeats 550000 in
theorem fullLog_dualShift (w : InfinitePlace K) :
    fullLog K (dualShift K) w
      = (mult w : ℝ) / 2 * ((if IsReal w then 0 else Real.log 4)
          - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K) := by
  have h := fullLog_restrict K (fun w => (mult w : ℝ) / 2 *
    ((if IsReal w then 0 else Real.log 4)
      - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)) ?_
  · exact congrFun h w
  ·
    have hsplit : ∀ w : InfinitePlace K, (mult w : ℝ) / 2 *
        ((if IsReal w then 0 else Real.log 4)
          - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)
        = (mult w : ℝ) / 2 * (if IsReal w then 0 else Real.log 4)
          - (mult w : ℝ) * (nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K) := by
      intro w
      ring
    rw [Finset.sum_congr rfl (fun w _ => hsplit w), Finset.sum_sub_distrib]
    have h1 : ∑ w : InfinitePlace K, (mult w : ℝ) / 2 * (if IsReal w then 0 else Real.log 4)
        = nrComplexPlaces K * Real.log 4 := by
      rw [← Fintype.sum_subtype_add_sum_subtype IsReal
        (fun w : InfinitePlace K => (mult w : ℝ) / 2 * (if IsReal w then 0 else Real.log 4))]
      have hz : (∑ w : {w : InfinitePlace K // IsReal w},
          (mult (w : InfinitePlace K) : ℝ) / 2 *
            (if IsReal (w : InfinitePlace K) then 0 else Real.log 4)) = 0 := by
        refine Finset.sum_eq_zero (fun w _ => ?_)
        rw [ite_eq_left w.2, mul_zero]
      have hc : (∑ w : {w : InfinitePlace K // ¬ IsReal w},
          (mult (w : InfinitePlace K) : ℝ) / 2 *
            (if IsReal (w : InfinitePlace K) then 0 else Real.log 4))
          = nrComplexPlaces K * Real.log 4 := by
        have hterm : ∀ w : {w : InfinitePlace K // ¬ IsReal w},
            (mult (w : InfinitePlace K) : ℝ) / 2 *
              (if IsReal (w : InfinitePlace K) then 0 else Real.log 4) = Real.log 4 := by
          intro w
          rw [ite_eq_right w.2, mult, ite_eq_right w.2]
          norm_num
        rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        exact (Fintype.card_congr (Equiv.subtypeEquivRight
          (fun w : InfinitePlace K => not_isReal_iff_isComplex))).trans rfl
      rw [hz, hc, zero_add]
    have h2 : ∑ w : InfinitePlace K,
        (mult w : ℝ) * (nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)
        = nrComplexPlaces K * Real.log 4 := by
      rw [← Finset.sum_mul]
      have := sum_mult_eq (K := K)
      rw [show (∑ w : InfinitePlace K, (mult w : ℝ)) = (Module.finrank ℚ K : ℝ) by
        exact_mod_cast congrArg Nat.cast this]
      have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
      field_simp
    rw [h1, h2, sub_self]

theorem heckeWeights_mul_left {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (u : logSpace K)
    (w : InfinitePlace K) :
    heckeWeights K (a * t) u w
      = a ^ ((1 : ℝ) / (Module.finrank ℚ K)) * heckeWeights K t u w := by
  rw [heckeWeights, heckeWeights, Real.mul_rpow ha ht]
  ring

open scoped Classical in
theorem heckeWeights_add_right (t : ℝ) (u v : logSpace K) (w : InfinitePlace K) :
    heckeWeights K t (u + v) w
      = Real.exp (2 * fullLog K v w / mult w) * heckeWeights K t u w := by
  rw [heckeWeights, heckeWeights, fullLog_add, Pi.add_apply]
  rw [show 2 * (fullLog K u w + fullLog K v w) / (mult w : ℝ)
      = 2 * fullLog K u w / mult w + 2 * fullLog K v w / mult w by ring]
  rw [Real.exp_add]
  ring

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem ite_mul_heckeWeights {t : ℝ} (ht : 0 ≤ t) (u : logSpace K) (w : InfinitePlace K) :
    (if IsReal w then (1 : ℝ) else 4) * heckeWeights K t u w
      = heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t) (u + dualShift K) w := by
  rw [heckeWeights_mul_left K (by positivity) ht, heckeWeights_add_right,
    fullLog_dualShift]
  have hm : (mult w : ℝ) ≠ 0 := mult_ne_zero_real K w
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
  have harg : 2 * ((mult w : ℝ) / 2 * ((if IsReal w then 0 else Real.log 4)
        - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)) / mult w
      = (if IsReal w then 0 else Real.log 4)
        - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K := by
    field_simp
  rw [harg]
  have hscal : ((4 : ℝ) ^ (2 * nrComplexPlaces K)) ^ ((1 : ℝ) / (Module.finrank ℚ K))
      * Real.exp ((if IsReal w then 0 else Real.log 4)
          - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)
      = (if IsReal w then (1 : ℝ) else 4) := by
    rw [← Real.rpow_natCast (4 : ℝ) (2 * nrComplexPlaces K),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
    have hargsum : Real.log 4 * ((2 * nrComplexPlaces K : ℕ) * ((1 : ℝ) / (Module.finrank ℚ K)))
        + ((if IsReal w then 0 else Real.log 4)
            - 2 * nrComplexPlaces K * Real.log 4 / Module.finrank ℚ K)
        = (if IsReal w then 0 else Real.log 4) := by
      push_cast
      field_simp
      ring
    rw [hargsum]
    split_ifs with hw
    · exact Real.exp_zero
    · exact Real.exp_log (by norm_num)
  rw [← mul_assoc, hscal]

open scoped Classical in

theorem dualPlaceWeights_heckeWeights_eq {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    dualPlaceWeights K (heckeWeights K t u)
      = heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹) (-u + dualShift K) := by
  funext w
  rw [dualPlaceWeights_heckeWeights K ht u w, ite_mul_heckeWeights K (by positivity) (-u) w]

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem setIntegral_fundamentalDomain_comp_neg_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ ℝ (ι → ℝ)) (s : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : ∀ l : Submodule.span ℤ (Set.range ⇑b), ∀ x, f (↑l + x) = f x) :
    ∫ u in ZSpan.fundamentalDomain b, f (-u + s)
      = ∫ u in ZSpan.fundamentalDomain b, f u := by
  set τ : (ι → ℝ) → (ι → ℝ) := fun u => -u + s with hτ
  have hmp : MeasurePreserving τ volume volume :=
    (measurePreserving_add_right volume s).comp (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding τ :=
    ((Homeomorph.neg (ι → ℝ)).trans (Homeomorph.addRight s)).measurableEmbedding
  have hFD := ZSpan.isAddFundamentalDomain b volume
  have hD' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range ⇑b))
      (τ ⁻¹' ZSpan.fundamentalDomain b) volume := by
    refine hFD.preimage_of_equiv hmp.quasiMeasurePreserving
      (e := fun l => -l) neg_involutive.bijective (fun g x => ?_)
    show τ ((-g : Submodule.span ℤ (Set.range ⇑b)) +ᵥ x) = g +ᵥ τ x
    rw [Submodule.vadd_def, Submodule.vadd_def, vadd_eq_add, vadd_eq_add, hτ]
    push_cast
    abel
  have hset : ZSpan.fundamentalDomain b = τ ⁻¹' (τ ⁻¹' ZSpan.fundamentalDomain b) := by
    ext x
    have : τ (τ x) = x := by
      rw [hτ]
      simp only [neg_add_rev, neg_neg]
      abel
    simp [Set.mem_preimage, this]
  conv_lhs => rw [hset]
  rw [hmp.setIntegral_preimage_emb hemb]
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)) (ι → ℝ) volume :=
    inferInstanceAs
      (VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup (ι → ℝ) volume)
  refine hD'.setIntegral_eq hFD (f := f) (fun g x => ?_)
  rw [Submodule.vadd_def, vadd_eq_add]
  exact hf g x

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem heckeG_inversion (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    heckeG K I t
      = (ZLattice.covolume (idealZLattice K I) volume)⁻¹ * (Real.sqrt t)⁻¹
        * heckeG K (dualIdealUnit K I) ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹) := by
  have hpt : ∀ u : logSpace K,
      heckeTheta K I (heckeWeights K t u)
        = (ZLattice.covolume (idealZLattice K I) volume)⁻¹ * (Real.sqrt t)⁻¹
          * heckeTheta K (dualIdealUnit K I)
              (heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹)
                (-u + dualShift K)) := by
    intro u
    rw [heckeTheta_inversion K I _ (heckeWeights_pos K ht u),
      prod_placeWeights_heckeWeights K ht u,
      dualPlaceWeights_heckeWeights_eq K ht u]
  rw [heckeG, heckeG]
  simp only [hpt]
  rw [MeasureTheory.integral_const_mul]
  have hFDinv : ∫ u in ZSpan.fundamentalDomain
        ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
        heckeTheta K (dualIdealUnit K I)
          (heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹) (-u + dualShift K))
      = ∫ u in ZSpan.fundamentalDomain
          ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
          heckeTheta K (dualIdealUnit K I)
            (heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹) u) := by
    refine setIntegral_fundamentalDomain_comp_neg_add
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ) (dualShift K)
      (fun u => heckeTheta K (dualIdealUnit K I)
        (heckeWeights K ((4 : ℝ) ^ (2 * nrComplexPlaces K) * t⁻¹) u))
      (fun l x => ?_)
    have hl : (l : logSpace K) ∈ unitLattice K :=
      (le_of_eq ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis_span ℝ)) l.2
    obtain ⟨a, -, ha⟩ := Submodule.mem_map.mp hl
    rw [add_comm, ← ha]
    exact heckeTheta_heckeWeights_periodic K (dualIdealUnit K I) _ x (Additive.toMul a)
  rw [hFDinv]
  ring

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem setIntegral_fundamentalDomain_comp_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ ℝ (ι → ℝ)) (s : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : ∀ l : Submodule.span ℤ (Set.range ⇑b), ∀ x, f (↑l + x) = f x) :
    ∫ u in ZSpan.fundamentalDomain b, f (u + s)
      = ∫ u in ZSpan.fundamentalDomain b, f u := by
  have hneg : ∀ l : Submodule.span ℤ (Set.range ⇑b), ∀ x : ι → ℝ,
      f (-(↑l + x)) = f (-x) := by
    intro l x
    have := hf (-l) (-x)
    rw [show ((↑(-l) : ι → ℝ) + -x) = -(↑l + x) by push_cast; abel] at this
    exact this
  have e1 : ∫ u in ZSpan.fundamentalDomain b, f (u + s)
      = ∫ u in ZSpan.fundamentalDomain b, (fun v => f (-v)) (-u + (-s)) := by
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) (fun u _ => ?_)
    simp only
    rw [show -(-u + -s) = u + s by abel]
  rw [e1, setIntegral_fundamentalDomain_comp_neg_add b (-s) (fun v => f (-v)) hneg]
  have e2 : ∫ u in ZSpan.fundamentalDomain b, (fun v => f (-v)) u
      = ∫ u in ZSpan.fundamentalDomain b, f (-u + 0) := by
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) (fun u _ => ?_)
    simp only [add_zero]
  rw [e2, setIntegral_fundamentalDomain_comp_neg_add b 0 f hf]

open scoped Classical in

noncomputable def xShift (x : K) : logSpace K :=
  fun w => (mult (w : InfinitePlace K) : ℝ) * Real.log ((w : InfinitePlace K) x)
    - (mult (w : InfinitePlace K) : ℝ) * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ)
        / Module.finrank ℚ K

open scoped Classical in
theorem sum_mult_mul_log (x : K) (hx : x ≠ 0) :
    ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w x)
      = Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
  have hterm : ∀ w : InfinitePlace K, (mult w : ℝ) * Real.log (w x)
      = Real.log (w x ^ mult w) := by
    intro w
    rw [Real.log_pow]
  rw [Finset.sum_congr rfl (fun w _ => hterm w),
    ← Real.log_prod (fun w _ => pow_ne_zero _ ((pos_iff (w := w)).mpr hx).ne'),
    prod_eq_abs_norm]

open scoped Classical in
set_option maxHeartbeats 550000 in
theorem fullLog_xShift {x : K} (hx : x ≠ 0) (w : InfinitePlace K) :
    fullLog K (xShift K x) w
      = (mult w : ℝ) * Real.log (w x)
        - (mult w : ℝ) * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K := by
  have h := fullLog_restrict K (fun w => (mult w : ℝ) * Real.log (w x)
    - (mult w : ℝ) * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K) ?_
  · exact congrFun h w
  · rw [Finset.sum_sub_distrib, sum_mult_mul_log K x hx]
    have hsum : ∑ w : InfinitePlace K,
        (mult w : ℝ) * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K
        = Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
      rw [show (fun w : InfinitePlace K => (mult w : ℝ)
          * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K)
        = (fun w : InfinitePlace K => (mult w : ℝ)
          * (Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K)) by
          funext w; ring]
      rw [← Finset.sum_mul]
      rw [show (∑ w : InfinitePlace K, (mult w : ℝ)) = (Module.finrank ℚ K : ℝ) by
        exact_mod_cast congrArg Nat.cast (sum_mult_eq (K := K))]
      have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
      field_simp
    rw [hsum, sub_self]

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem sq_mul_heckeWeights {x : K} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) (u : logSpace K)
    (w : InfinitePlace K) :
    (w x) ^ 2 * heckeWeights K t u w
      = heckeWeights K (((|Algebra.norm ℚ x| : ℚ) : ℝ) ^ 2 * t) (u + xShift K x) w := by
  have hNx : (0 : ℝ) < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    rw [Rat.cast_pos, abs_pos]
    exact Algebra.norm_ne_zero_iff.mpr hx
  have hwx : (0 : ℝ) < w x := pos_iff.mpr hx
  have hm : (mult w : ℝ) ≠ 0 := mult_ne_zero_real K w
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
  rw [heckeWeights_mul_left K (by positivity) ht, heckeWeights_add_right,
    fullLog_xShift K hx]
  have harg : 2 * ((mult w : ℝ) * Real.log (w x)
        - (mult w : ℝ) * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K)
        / mult w
      = 2 * Real.log (w x)
        - 2 * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K := by
    field_simp
  rw [harg]
  have hscal : (((|Algebra.norm ℚ x| : ℚ) : ℝ) ^ 2) ^ ((1 : ℝ) / (Module.finrank ℚ K))
      * Real.exp (2 * Real.log (w x)
          - 2 * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K)
      = (w x) ^ 2 := by
    rw [← Real.rpow_natCast (((|Algebra.norm ℚ x| : ℚ) : ℝ)) 2,
      ← Real.rpow_mul hNx.le, Real.rpow_def_of_pos hNx, ← Real.exp_add]
    have hargsum : Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) * ((2 : ℕ)
          * ((1 : ℝ) / (Module.finrank ℚ K)))
        + (2 * Real.log (w x)
            - 2 * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) / Module.finrank ℚ K)
        = 2 * Real.log (w x) := by
      push_cast
      field_simp
      ring
    rw [hargsum, show (2 : ℝ) * Real.log (w x) = (2 : ℕ) * Real.log (w x) by norm_num,
      Real.exp_nat_mul, Real.exp_log hwx]
  rw [← mul_assoc, hscal]

open scoped Classical in

theorem mem_idealZLattice_principal_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Kˣ)
    (v : EuclideanSpace ℝ (index K)) :
    v ∈ idealZLattice K (toPrincipalIdeal (𝓞 K) K x * I)
      ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), embeddingCoords K ((x : K) * a) = v := by
  rw [mem_idealZLattice]
  constructor
  · rintro ⟨a, ha, hva⟩
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b, hb, hva⟩
  · rintro ⟨a, ha, hva⟩
    refine ⟨(x : K) * a, ?_, hva⟩
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    exact ⟨a, ha, rfl⟩

open scoped Classical in

noncomputable def smulLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Kˣ) :
    idealZLattice K I ≃ idealZLattice K (toPrincipalIdeal (𝓞 K) K x * I) where
  toFun v := ⟨mulCoords K (x : K) v, by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    rw [mem_idealZLattice_principal_mul]
    exact ⟨a, ha, by rw [← hva, mulCoords_embeddingCoords]⟩⟩
  invFun v := ⟨mulCoords K ((x⁻¹ : Kˣ) : K) v, by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice_principal_mul K I x _).mp v.2
    rw [mem_idealZLattice]
    refine ⟨a, ha, ?_⟩
    rw [← hva, mulCoords_embeddingCoords, ← mul_assoc]
    norm_cast
    rw [inv_mul_cancel x]
    simp⟩
  left_inv v := by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
    refine Subtype.ext ?_
    show mulCoords K _ (mulCoords K _ (v : EuclideanSpace ℝ (index K)))
      = (v : EuclideanSpace ℝ (index K))
    rw [← hva, mulCoords_embeddingCoords, mulCoords_embeddingCoords, ← mul_assoc]
    norm_cast
    rw [inv_mul_cancel x]
    simp
  right_inv v := by
    obtain ⟨a, ha, hva⟩ := (mem_idealZLattice_principal_mul K I x _).mp v.2
    refine Subtype.ext ?_
    show mulCoords K _ (mulCoords K _ (v : EuclideanSpace ℝ (index K)))
      = (v : EuclideanSpace ℝ (index K))
    rw [← hva, mulCoords_embeddingCoords, mulCoords_embeddingCoords, ← mul_assoc,
      ← mul_assoc]
    norm_cast
    rw [mul_inv_cancel x]
    simp

open scoped Classical in

theorem heckeTheta_principal_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Kˣ)
    (c : InfinitePlace K → ℝ) :
    heckeTheta K (toPrincipalIdeal (𝓞 K) K x * I) c
      = heckeTheta K I (fun w => (w (x : K)) ^ 2 * c w) := by
  rw [heckeTheta, heckeTheta]
  conv_lhs => rw [← Equiv.tsum_eq (smulLatticeEquiv K I x)]
  refine tsum_congr (fun v => ?_)
  obtain ⟨a, ha, hva⟩ := (mem_idealZLattice K I _).mp v.2
  congr 1
  have hcoe : ((smulLatticeEquiv K I x v : idealZLattice K
        (toPrincipalIdeal (𝓞 K) K x * I)) : EuclideanSpace ℝ (index K))
      = embeddingCoords K ((x : K) * a) := by
    show mulCoords K _ (v : EuclideanSpace ℝ (index K)) = _
    rw [← hva, mulCoords_embeddingCoords]
  rw [hcoe, ← hva, sum_placeWeights_embeddingCoords_sq, sum_placeWeights_embeddingCoords_sq]
  refine congrArg (fun r => -π * r) ?_
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_mul, mul_pow]
  ring

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem heckeG_principal_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Kˣ) {t : ℝ}
    (ht : 0 ≤ t) :
    heckeG K (toPrincipalIdeal (𝓞 K) K x * I) t
      = heckeG K I (((|Algebra.norm ℚ (x : K)| : ℚ) : ℝ) ^ 2 * t) := by
  rw [heckeG, heckeG]
  congr 1
  have hpt : ∀ u : logSpace K,
      heckeTheta K (toPrincipalIdeal (𝓞 K) K x * I) (heckeWeights K t u)
        = heckeTheta K I (heckeWeights K (((|Algebra.norm ℚ (x : K)| : ℚ) : ℝ) ^ 2 * t)
            (u + xShift K (x : K))) := by
    intro u
    rw [heckeTheta_principal_mul]
    congr 1
    funext w
    exact sq_mul_heckeWeights K (Units.ne_zero x) ht u w
  simp only [hpt]
  refine setIntegral_fundamentalDomain_comp_add
    ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ) (xShift K (x : K))
    (fun u => heckeTheta K I
      (heckeWeights K (((|Algebra.norm ℚ (x : K)| : ℚ) : ℝ) ^ 2 * t) u))
    (fun l v => ?_)
  have hl : (l : logSpace K) ∈ unitLattice K :=
    (le_of_eq ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis_span ℝ)) l.2
  obtain ⟨a, -, ha⟩ := Submodule.mem_map.mp hl
  rw [add_comm, ← ha]
  exact heckeTheta_heckeWeights_periodic K I _ v (Additive.toMul a)

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open FractionalIdeal (spanSingleton)
open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 550000 in
theorem classGroup_mk_eq_mk_iff {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    ClassGroup.mk K I = ClassGroup.mk K J
      ↔ ∃ x : Kˣ, toPrincipalIdeal (𝓞 K) K x * I = J := by
  constructor
  · intro h
    have h1 : ClassGroup.mk K (J * I⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨x, hx⟩ := (ClassGroup.mk_eq_one_iff.mp h1).principal
    have hxne : x ≠ 0 := by
      rintro rfl
      have : ((J * I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
          = (0 : FractionalIdeal (𝓞 K)⁰ K) := by
        apply FractionalIdeal.coeToSubmodule_injective
        change ((↑(J * I⁻¹) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
          = ((0 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
        rw [FractionalIdeal.coeToSubmodule_zero, hx, Submodule.span_zero_singleton]
      exact Units.ne_zero _ this
    have hspan : toPrincipalIdeal (𝓞 K) K (Units.mk0 x hxne) = J * I⁻¹ := by
      rw [← Units.val_inj, coe_toPrincipalIdeal]
      apply FractionalIdeal.coeToSubmodule_injective
      change ((spanSingleton (𝓞 K)⁰ x : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
        = ((↑(J * I⁻¹) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      rw [FractionalIdeal.coeToSubmodule_spanSingleton, hx]
    exact ⟨Units.mk0 x hxne, by rw [hspan, inv_mul_cancel_right]⟩
  · rintro ⟨x, rfl⟩
    rw [map_mul]
    have h1 : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K x) = 1 := by
      rw [ClassGroup.mk_eq_one_iff]
      exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩
    rw [h1, one_mul]

theorem val_unit_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      = (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

noncomputable def idealNormR (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)

theorem absNorm_unit_ne_zero (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)
      * FractionalIdeal.absNorm ((I : FractionalIdeal (𝓞 K)⁰ K))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Units.ne_zero I), FractionalIdeal.absNorm_one]
  exact left_ne_zero_of_mul_eq_one h1

theorem idealNormR_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < idealNormR K I := by
  rw [idealNormR, Rat.cast_pos]
  exact lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (absNorm_unit_ne_zero K I))

theorem idealNormR_principal_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : Kˣ) :
    idealNormR K (toPrincipalIdeal (𝓞 K) K y * I)
      = ((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) * idealNormR K I := by
  rw [idealNormR, idealNormR, Units.val_mul, map_mul, coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton, Rat.cast_mul]

noncomputable def heckeBeta : ℝ := 4 ^ nrComplexPlaces K / ((discr K).natAbs : ℝ)

theorem natAbs_discr_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
  have h := discr_ne_zero K
  exact_mod_cast Nat.pos_of_ne_zero (fun hc => h (Int.natAbs_eq_zero.mp hc))

theorem heckeBeta_pos : 0 < heckeBeta K := by
  rw [heckeBeta]
  have := natAbs_discr_pos K
  positivity

open scoped Classical in

theorem heckeG_normalized_eq_of_mk_eq {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : ClassGroup.mk K I = ClassGroup.mk K J) {x : ℝ} (hx : 0 ≤ x) :
    heckeG K I ((idealNormR K I)⁻¹ ^ 2 * heckeBeta K * x)
      = heckeG K J ((idealNormR K J)⁻¹ ^ 2 * heckeBeta K * x) := by
  obtain ⟨y, rfl⟩ := (classGroup_mk_eq_mk_iff K).mp h
  have hbeta := heckeBeta_pos K
  have hIpos := idealNormR_pos K I
  rw [heckeG_principal_mul K I y (by positivity), idealNormR_principal_mul]
  congr 1
  have hy : ((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero, abs_ne_zero]
    exact Algebra.norm_ne_zero_iff.mpr (Units.ne_zero y)
  field_simp

open scoped Classical in

noncomputable def classRep (C : ClassGroup (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K ((ClassGroup.mk0_surjective C).choose)

theorem mk_classRep (C : ClassGroup (𝓞 K)) : ClassGroup.mk K (classRep K C) = C := by
  rw [classRep, ClassGroup.mk_mk0]
  exact (ClassGroup.mk0_surjective C).choose_spec

open scoped Classical in

noncomputable def heckeGClass (C : ClassGroup (𝓞 K)) (x : ℝ) : ℝ :=
  heckeG K (classRep K C)
    ((idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K * x)

open scoped Classical in
theorem heckeGClass_eq {C : ClassGroup (𝓞 K)} (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : ClassGroup.mk K I = C) {x : ℝ} (hx : 0 ≤ x) :
    heckeGClass K C x = heckeG K I ((idealNormR K I)⁻¹ ^ 2 * heckeBeta K * x) := by
  rw [heckeGClass]
  exact heckeG_normalized_eq_of_mk_eq K (by rw [mk_classRep, ← h]) hx

theorem dualIdealUnit_eq_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    dualIdealUnit K I = dualIdealUnit K 1 * I⁻¹ := by
  rw [← Units.val_inj, Units.val_mul]
  change FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)
    = FractionalIdeal.dual ℤ ℚ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)
  rw [val_unit_inv, Units.val_one, FractionalIdeal.dual_eq_mul_inv]

noncomputable def dualClass (C : ClassGroup (𝓞 K)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk K (dualIdealUnit K 1) * C⁻¹

theorem mk_dualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K (dualIdealUnit K I) = dualClass K (ClassGroup.mk K I) := by
  rw [dualIdealUnit_eq_mul_inv, map_mul, map_inv, dualClass]

theorem dualClass_bijective : Function.Bijective (dualClass K) := by
  have : dualClass K = (fun C => ClassGroup.mk K (dualIdealUnit K 1) * C) ∘ (fun C => C⁻¹) := by
    funext C
    simp [dualClass]
  rw [this]
  exact ((Equiv.inv (ClassGroup (𝓞 K))).trans
    (Equiv.mulLeft (ClassGroup.mk K (dualIdealUnit K 1)))).bijective

open scoped Classical in
theorem idealNormR_dualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    idealNormR K (dualIdealUnit K I)
      = (idealNormR K I)⁻¹ * (((discr K).natAbs : ℝ))⁻¹ := by
  rw [idealNormR, idealNormR, absNorm_dualIdealUnit]
  push_cast
  ring

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem heckeGClass_inversion (C : ClassGroup (𝓞 K)) {x : ℝ} (hx : 0 < x) :
    heckeGClass K C (1 / x) = Real.sqrt x * heckeGClass K (dualClass K C) x := by
  have hNpos := idealNormR_pos K (classRep K C)
  have hβ := heckeBeta_pos K
  have hD := natAbs_discr_pos K
  rw [heckeGClass, heckeG_inversion K (classRep K C) (by positivity),
    heckeGClass_eq K (dualIdealUnit K (classRep K C))
      (by rw [mk_dualIdealUnit, mk_classRep]) hx.le,
    covolume_idealZLattice]
  have hDD : |((discr K : ℤ) : ℝ)| = (((discr K).natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hA : (4 : ℝ) ^ (2 * nrComplexPlaces K)
        * ((idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K * (1 / x))⁻¹
      = (idealNormR K (dualIdealUnit K (classRep K C)))⁻¹ ^ 2 * heckeBeta K * x := by
    rw [idealNormR_dualIdealUnit, heckeBeta]
    field_simp
    ring
  rw [hA]
  have hsq : (idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K
      = ((idealNormR K (classRep K C))⁻¹ * 2 ^ nrComplexPlaces K
          / Real.sqrt (((discr K).natAbs : ℕ) : ℝ)) ^ 2 := by
    rw [heckeBeta, div_pow, mul_pow, Real.sq_sqrt hD.le, ← pow_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm (nrComplexPlaces K) 2,
      mul_div_assoc]
  have hmid : (Real.sqrt ((idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K * (1 / x)))⁻¹
      = (idealNormR K (classRep K C) * Real.sqrt (((discr K).natAbs : ℕ) : ℝ)
          / 2 ^ nrComplexPlaces K) * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity), hsq, Real.sqrt_sq (by positivity),
      one_div, Real.sqrt_inv, mul_inv, inv_inv]
    have h2 : (0:ℝ) < 2 ^ nrComplexPlaces K := by positivity
    have hsD : (0:ℝ) < Real.sqrt (((discr K).natAbs : ℕ) : ℝ) := Real.sqrt_pos.mpr hD
    field_simp
  rw [hmid, hDD]
  have hsD : (0:ℝ) < Real.sqrt (((discr K).natAbs : ℕ) : ℝ) := Real.sqrt_pos.mpr hD
  have h2 : (0:ℝ) < (2:ℝ) ^ nrComplexPlaces K := by positivity
  field_simp
  have hfold : ((FractionalIdeal.absNorm ((classRep K C : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = idealNormR K (classRep K C) := rfl
  rw [hfold]
  have h12 : ((1:ℝ)/2) ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(idealNormR K (classRep K C) * heckeG K (dualIdealUnit K (classRep K C))
    (heckeBeta K * x / idealNormR K (dualIdealUnit K (classRep K C)) ^ 2))) * h12

open scoped Classical in

noncomputable def heckeF (x : ℝ) : ℝ := ∑ C : ClassGroup (𝓞 K), heckeGClass K C x

open scoped Classical in

theorem heckeF_inversion {x : ℝ} (hx : 0 < x) :
    heckeF K (1 / x) = Real.sqrt x * heckeF K x := by
  rw [heckeF, heckeF, Finset.mul_sum,
    Finset.sum_congr rfl (fun C _ => heckeGClass_inversion K C hx)]
  exact Fintype.sum_bijective (dualClass K) (dualClass_bijective K) _ _ (fun C => rfl)

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped nonZeroDivisors Real

variable {ι : Type*} [Fintype ι]

theorem exists_pos_norm_le_of_discrete (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : L, v ≠ 0 → δ ≤ ‖(v : EuclideanSpace ℝ ι)‖ := by
  have hopen : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  refine ⟨ε, hε, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : v ∈ Metric.ball (0 : L) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_eq_of_lt rfl hlt
  exact hv (hball hmem)

open scoped Classical in

theorem summable_real_weightedGaussian (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {c : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hca : ∀ i, a ≤ c i) :
    Summable fun v : L =>
      Real.exp (-π * ∑ i, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2) := by
  have h := summable_norm_restrict_weightedGaussianCM L ha hca
    ⟨{0}, isCompact_singleton⟩
  refine h.of_nonneg_of_le (fun v => (Real.exp_pos _).le) (fun v => ?_)
  have heval : Real.exp (-π * ∑ i, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2)
      = ‖(((weightedGaussianCM c).comp
          (ContinuousMap.addRight (v : EuclideanSpace ℝ ι))).restrict
            ({0} : Set (EuclideanSpace ℝ ι)))
          (⟨0, rfl⟩ : ({0} : Set (EuclideanSpace ℝ ι)))‖ := by
    rw [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    show _ = ‖weightedGaussianCM c (0 + (v : EuclideanSpace ℝ ι))‖
    rw [zero_add, norm_weightedGaussianCM_apply]
  rw [heval]
  exact ContinuousMap.norm_coe_le_norm _ _

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem tsum_ite_gaussian_tail (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] {a a₀ δ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a)
    (hδ : 0 < δ) (hδL : ∀ v : L, v ≠ 0 → δ ≤ ‖(v : EuclideanSpace ℝ ι)‖)
    {c : ι → ℝ} (hca : ∀ i, a ≤ c i) :
    (∑' v : L, if v = 0 then 0
        else Real.exp (-π * ∑ i, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2))
      ≤ Real.exp (-π * (a - a₀) * δ ^ 2)
        * ∑' v : L, Real.exp (-π * ∑ i, a₀ * ((v : EuclideanSpace ℝ ι) i) ^ 2) := by
  have hsum₀ : Summable fun v : L =>
      Real.exp (-π * ∑ i, a₀ * ((v : EuclideanSpace ℝ ι) i) ^ 2) :=
    summable_real_weightedGaussian L ha₀ (fun i => le_refl a₀)
  rw [← smul_eq_mul, ← tsum_const_smul'' (Real.exp (-π * (a - a₀) * δ ^ 2))]
  refine Summable.tsum_le_tsum (fun v => ?_) ?_ (hsum₀.const_smul _)
  · by_cases hv : v = 0
    · rw [ite_eq_left hv]
      have : (0:ℝ) < Real.exp (-π * (a - a₀) * δ ^ 2)
          * Real.exp (-π * ∑ i, a₀ * ((v : EuclideanSpace ℝ ι) i) ^ 2) := by
        positivity
      exact le_of_lt (by simpa [smul_eq_mul] using this)
    · rw [ite_eq_right hv, smul_eq_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hnorm : δ ^ 2 ≤ ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2 := by
        have h1 : δ ^ 2 ≤ ‖(v : EuclideanSpace ℝ ι)‖ ^ 2 :=
          pow_le_pow_left₀ hδ.le (hδL v hv) 2
        rwa [norm_sq_eq_sum] at h1
      have hsplit : ∀ i : ι, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2
          ≥ (a - a₀) * ((v : EuclideanSpace ℝ ι) i) ^ 2
            + a₀ * ((v : EuclideanSpace ℝ ι) i) ^ 2 := by
        intro i
        have := hca i
        nlinarith [sq_nonneg ((v : EuclideanSpace ℝ ι) i)]
      have hsum_ge : ∑ i, c i * ((v : EuclideanSpace ℝ ι) i) ^ 2
          ≥ (a - a₀) * ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2
            + ∑ i, a₀ * ((v : EuclideanSpace ℝ ι) i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => hsplit i)
      have hδterm : -π * (a - a₀) * δ ^ 2
          ≥ -π * ((a - a₀) * ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2)
            + π * ((a - a₀) * ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2)
              - π * ((a - a₀) * ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2) := by
        have hmul : (a - a₀) * δ ^ 2 ≤ (a - a₀) * ∑ i, ((v : EuclideanSpace ℝ ι) i) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm (by linarith)
        nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr haa),
        Real.pi_pos.le]
  · refine (summable_real_weightedGaussian L (lt_of_lt_of_le ha₀ haa) hca).of_nonneg_of_le
      (fun v => ?_) (fun v => ?_)
    · split_ifs
      · exact le_refl 0
      · exact (Real.exp_pos _).le
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_refl _

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

theorem heckeTheta_eq_one_add (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {c : InfinitePlace K → ℝ} {a : ℝ} (ha : 0 < a) (hca : ∀ w, a ≤ c w) :
    heckeTheta K I c
      = 1 + ∑' v : idealZLattice K I, (if v = 0 then 0
          else Real.exp (-π * ∑ i : index K,
            placeWeights K c i * ((v : EuclideanSpace ℝ (index K)) i) ^ 2)) := by
  have hplaceW : ∀ i, a ≤ placeWeights K c i := by
    rintro (w | ⟨w, j⟩) <;> exact hca _
  have hsum := summable_real_weightedGaussian (idealZLattice K I) ha hplaceW
  rw [heckeTheta, hsum.tsum_eq_add_tsum_ite 0]
  congr 1
  have hzero : ((0 : idealZLattice K I) : EuclideanSpace ℝ (index K)) = 0 := rfl
  rw [hzero]
  simp

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem abs_fullLog_le {u : logSpace K} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i, |u i| ≤ R) (w : InfinitePlace K) :
    |fullLog K u w| ≤ (Fintype.card (InfinitePlace K)) * R := by
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
    have := Fintype.card_pos_iff.mpr (inferInstance : Nonempty (InfinitePlace K))
    exact_mod_cast this
  rw [fullLog]
  split_ifs with h
  · calc |-∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, u w'|
        = |∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, u w'| := abs_neg _
      _ ≤ ∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, |u w'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, R :=
          Finset.sum_le_sum (fun i _ => hu i)
      _ = (Fintype.card {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}) * R := by
          rw [Finset.sum_const, nsmul_eq_mul, Fintype.card]
      _ ≤ (Fintype.card (InfinitePlace K)) * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR
          exact_mod_cast Fintype.card_subtype_le _
  · calc |u ⟨w, h⟩| ≤ R := hu _
      _ = 1 * R := (one_mul R).symm
      _ ≤ (Fintype.card (InfinitePlace K)) * R := mul_le_mul_of_nonneg_right hcard1 hR

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem le_heckeWeights_of_bounded {R : ℝ} (hR : 0 ≤ R) {u : logSpace K}
    (hu : ∀ i, |u i| ≤ R) {t : ℝ} (ht : 0 ≤ t) (w : InfinitePlace K) :
    Real.exp (-(2 * (Fintype.card (InfinitePlace K)) * R))
        * t ^ ((1 : ℝ) / (Module.finrank ℚ K))
      ≤ heckeWeights K t u w := by
  rw [heckeWeights, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht _)
  rw [Real.exp_le_exp]
  have habs := abs_fullLog_le K hR hu w
  have hmult1 : (1 : ℝ) ≤ (mult w : ℝ) := by
    have := mult_pos (w := w)
    exact_mod_cast this
  have hbound : |2 * fullLog K u w / mult w| ≤ 2 * (Fintype.card (InfinitePlace K)) * R := by
    rw [abs_div, abs_mul]
    have h2 : |(2:ℝ)| = 2 := by norm_num
    rw [h2, abs_of_pos (lt_of_lt_of_le one_pos hmult1)]
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hmult1)]
    calc 2 * |fullLog K u w| ≤ 2 * ((Fintype.card (InfinitePlace K)) * R) := by linarith
      _ = 2 * (Fintype.card (InfinitePlace K)) * R * 1 := by ring
      _ ≤ 2 * (Fintype.card (InfinitePlace K)) * R * (mult w : ℝ) := by
          refine mul_le_mul_of_nonneg_left hmult1 ?_
          positivity
  linarith [neg_abs_le (2 * fullLog K u w / mult w), hbound]

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem exists_heckeTheta_dev_bound (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
      ∀ {t : ℝ}, 1 ≤ t → ∀ u ∈ ZSpan.fundamentalDomain
        ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
        0 ≤ heckeTheta K I (heckeWeights K t u) - 1
          ∧ heckeTheta K I (heckeWeights K t u) - 1
              ≤ C * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (ZSpan.fundamentalDomain_isBounded
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ))
  set R : ℝ := max R₀ 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  have hcoord : ∀ u ∈ ZSpan.fundamentalDomain
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
      ∀ i, |u i| ≤ R := by
    intro u hu i
    have h1 : ‖u‖ ≤ R₀ := by
      have := hR₀ hu
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_le_pi_norm u i
      _ ≤ R₀ := h1
      _ ≤ R := le_max_left _ _
  set m : ℝ := Real.exp (-(2 * (Fintype.card (InfinitePlace K)) * R)) with hmdef
  have hm : 0 < m := Real.exp_pos _
  obtain ⟨δ, hδ, hδL⟩ := exists_pos_norm_le_of_discrete (idealZLattice K I)
  set Θ₀ : ℝ := ∑' v : idealZLattice K I,
    Real.exp (-π * ∑ i : index K, m * ((v : EuclideanSpace ℝ (index K)) i) ^ 2) with hΘ₀def
  have hΘ₀sum : Summable fun v : idealZLattice K I =>
      Real.exp (-π * ∑ i : index K, m * ((v : EuclideanSpace ℝ (index K)) i) ^ 2) :=
    summable_real_weightedGaussian _ hm (fun i => le_refl m)
  have hΘ₀pos : 0 < Θ₀ := by
    have h0 : Real.exp (-π * ∑ i : index K,
        m * (((0 : idealZLattice K I) : EuclideanSpace ℝ (index K)) i) ^ 2) ≤ Θ₀ :=
      hΘ₀sum.le_tsum 0 (fun v _ => (Real.exp_pos _).le)
    exact lt_of_lt_of_le (Real.exp_pos _) h0
  refine ⟨Real.exp (π * m * δ ^ 2) * Θ₀, π * m * δ ^ 2,
    by positivity, by positivity, fun {t} ht u hu => ?_⟩
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le one_pos ht
  have htpow : (1:ℝ) ≤ t ^ ((1 : ℝ) / (Module.finrank ℚ K)) := by
    refine Real.one_le_rpow ht ?_
    have := finrank_pos_real K
    positivity
  have hca : ∀ w, m * t ^ ((1 : ℝ) / (Module.finrank ℚ K)) ≤ heckeWeights K t u w :=
    fun w => le_heckeWeights_of_bounded K hR (hcoord u hu) ht0.le w
  have ha : (0:ℝ) < m * t ^ ((1 : ℝ) / (Module.finrank ℚ K)) := by positivity
  rw [heckeTheta_eq_one_add K I ha hca, add_sub_cancel_left]
  constructor
  · refine tsum_nonneg (fun v => ?_)
    split_ifs
    · exact le_refl 0
    · exact (Real.exp_pos _).le
  · have hplace : ∀ i : index K, m * t ^ ((1 : ℝ) / (Module.finrank ℚ K))
        ≤ placeWeights K (heckeWeights K t u) i := by
      rintro (w | ⟨w, j⟩) <;> exact hca _
    have htail := tsum_ite_gaussian_tail (idealZLattice K I) hm
      (le_mul_of_one_le_right hm.le htpow) hδ hδL hplace
    refine le_trans htail (le_of_eq ?_)
    rw [← hΘ₀def]
    have hexp : Real.exp (-π * (m * t ^ ((1 : ℝ) / (Module.finrank ℚ K)) - m) * δ ^ 2)
        = Real.exp (π * m * δ ^ 2)
          * Real.exp (-(π * m * δ ^ 2) * t ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

theorem exp_weighted_le_exp_iso {c : ι → ℝ} {a : ℝ} (hca : ∀ i, a ≤ c i)
    (x : EuclideanSpace ℝ ι) :
    Real.exp (-π * ∑ i, c i * (x i) ^ 2) ≤ Real.exp (-π * ∑ i, a * (x i) ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have h : ∑ i, a * (x i) ^ 2 ≤ ∑ i, c i * (x i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hca i) (sq_nonneg _))
  nlinarith [Real.pi_pos]

open scoped Classical in

lemma continuous_fullLog (w : InfinitePlace K) :
    Continuous (fun u : logSpace K => fullLog K u w) := by
  rw [show (fun u : logSpace K => fullLog K u w)
    = fun u : logSpace K => if h : w = (w₀ : InfinitePlace K) then
        -∑ w' : {w : InfinitePlace K // w ≠ (w₀ : InfinitePlace K)}, u w'
      else u ⟨w, h⟩ from rfl]
  split_ifs with h
  · exact (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).neg
  · exact continuous_apply _

open scoped Classical in

lemma continuousOn_heckeWeights_apply (a R : ℝ) (ha : 0 < a) (w : InfinitePlace K) :
    ContinuousOn (fun q : ℝ × logSpace K => heckeWeights K q.1 q.2 w)
      (Set.Ioi a ×ˢ Metric.ball (0 : logSpace K) R) := by
  show ContinuousOn (fun q : ℝ × logSpace K =>
    q.1 ^ ((1 : ℝ) / (Module.finrank ℚ K))
      * Real.exp (2 * fullLog K q.2 w / mult w)) _
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.rpow_const (continuous_fst.continuousOn) ?_
    rintro q ⟨hq1, -⟩
    exact Or.inl (ne_of_gt (lt_trans ha hq1))
  · refine Continuous.continuousOn ?_
    refine Real.continuous_exp.comp ?_
    refine Continuous.div_const ?_ _
    refine Continuous.mul continuous_const ?_
    exact (continuous_fullLog K w).comp continuous_snd

open scoped Classical in

set_option maxHeartbeats 550000 in
lemma le_placeWeights_heckeWeights_on_box (a m R a' : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (ha'_def : a' = m * a ^ ((1 : ℝ) / (Module.finrank ℚ K)))
    (hm_def : m = Real.exp (-(2 * (Fintype.card (InfinitePlace K)) * R))) :
    ∀ q : ℝ × logSpace K, q ∈ Set.Ioi a ×ˢ Metric.ball (0 : logSpace K) R →
      ∀ i, a' ≤ placeWeights K (heckeWeights K q.1 q.2) i := by
  rintro q ⟨hq1, hq2⟩ i
  have hcoord : ∀ j, |q.2 j| ≤ R := by
    intro j
    calc |q.2 j| = ‖q.2 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q.2‖ := norm_le_pi_norm q.2 j
      _ ≤ R := by
          have := Metric.mem_ball.mp hq2
          rw [dist_zero_right] at this
          exact this.le
  have hq1' : (0:ℝ) < q.1 := lt_trans ha hq1
  have hbase := le_heckeWeights_of_bounded K hR hcoord hq1'.le
  have hple : ∀ w : InfinitePlace K, a' ≤ heckeWeights K q.1 q.2 w := by
    intro w
    refine le_trans ?_ (hbase w)
    rw [ha'_def, hm_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow ha.le (Set.mem_Ioi.mp hq1).le (by positivity)
  rcases i with (w | ⟨w, j⟩) <;> exact hple _

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem continuousAt_heckeTheta_heckeWeights (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {p : ℝ × logSpace K} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × logSpace K =>
      heckeTheta K I (heckeWeights K q.1 q.2)) p := by
  set a : ℝ := p.1 / 2 with ha_def
  have ha : 0 < a := by positivity
  set R : ℝ := ‖p.2‖ + 1 with hR_def
  have hR : 0 ≤ R := by positivity
  set m : ℝ := Real.exp (-(2 * (Fintype.card (InfinitePlace K)) * R)) with hm_def
  have hm : 0 < m := Real.exp_pos _
  set a' : ℝ := m * a ^ ((1 : ℝ) / (Module.finrank ℚ K)) with ha'_def
  have ha' : 0 < a' := by
    have : (0:ℝ) < a ^ ((1 : ℝ) / (Module.finrank ℚ K)) := Real.rpow_pos_of_pos ha _
    positivity
  have hsub := le_placeWeights_heckeWeights_on_box K a m R a' ha hR ha'_def hm_def
  refine ContinuousOn.continuousAt (s := Set.Ioi a ×ˢ Metric.ball (0 : logSpace K) R) ?_ ?_
  · show ContinuousOn (fun q : ℝ × logSpace K => ∑' v : idealZLattice K I,
      Real.exp (-π * ∑ i : index K, placeWeights K (heckeWeights K q.1 q.2) i
        * ((v : EuclideanSpace ℝ (index K)) i) ^ 2)) _
    refine continuousOn_tsum (u := fun v : idealZLattice K I =>
      Real.exp (-π * ∑ i : index K, a' * ((v : EuclideanSpace ℝ (index K)) i) ^ 2))
      (fun v => ?_) (summable_real_weightedGaussian _ ha' (fun i => le_refl _))
      (fun v q hq => ?_)
    ·
      refine ContinuousOn.rexp ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine continuousOn_finsetSum _ (fun i _ => ContinuousOn.mul ?_ continuousOn_const)

      rcases i with (w | ⟨w, j⟩) <;>
        · show ContinuousOn (fun q : ℝ × logSpace K => heckeWeights K q.1 q.2 _) _
          exact continuousOn_heckeWeights_apply K a R ha _
    ·
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_weighted_le_exp_iso (hsub q hq) (v : EuclideanSpace ℝ (index K))
  · refine IsOpen.mem_nhds (IsOpen.prod isOpen_Ioi Metric.isOpen_ball) ?_
    refine ⟨?_, ?_⟩
    · show a < p.1
      rw [ha_def]
      linarith
    · show p.2 ∈ Metric.ball (0 : logSpace K) R
      rw [Metric.mem_ball, dist_zero_right, hR_def]
      linarith

open scoped Classical in

theorem heckeTheta_le_iso (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c : InfinitePlace K → ℝ}
    {a : ℝ} (ha : 0 < a) (hca : ∀ w, a ≤ c w) :
    heckeTheta K I c ≤ ∑' v : idealZLattice K I,
      Real.exp (-π * ∑ i : index K, a * ((v : EuclideanSpace ℝ (index K)) i) ^ 2) := by
  have hplaceW : ∀ i, a ≤ placeWeights K c i := by
    rintro (w | ⟨w, j⟩) <;> exact hca _
  rw [heckeTheta]
  refine Summable.tsum_le_tsum (fun v => exp_weighted_le_exp_iso hplaceW _)
    (summable_real_weightedGaussian _ ha hplaceW)
    (summable_real_weightedGaussian _ ha (fun i => le_refl a))

open scoped Classical in

theorem exists_box_coord_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ ZSpan.fundamentalDomain
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
      ∀ i, |u i| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (ZSpan.fundamentalDomain_isBounded
      ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ))
  refine ⟨max R₀ 0, le_max_right _ _, fun u hu i => ?_⟩
  have h1 : ‖u‖ ≤ R₀ := by
    have := hR₀ hu
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u‖ := norm_le_pi_norm u i
    _ ≤ R₀ := h1
    _ ≤ max R₀ 0 := le_max_left _ _

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem continuousOn_heckeG (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (heckeG K I) (Set.Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have ht₀' : (0:ℝ) < t₀ := ht₀
  obtain ⟨R, hR, hbox⟩ := exists_box_coord_bound K
  set m : ℝ := Real.exp (-(2 * (Fintype.card (InfinitePlace K)) * R)) with hm_def
  have hm : 0 < m := Real.exp_pos _
  set a' : ℝ := m * (t₀ / 2) ^ ((1 : ℝ) / (Module.finrank ℚ K)) with ha'_def
  have ha' : 0 < a' := by
    have : (0:ℝ) < (t₀ / 2) ^ ((1 : ℝ) / (Module.finrank ℚ K)) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hG : heckeG K I = fun t => (torsionOrder K : ℝ)⁻¹ *
      ∫ u in ZSpan.fundamentalDomain
        ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ),
        heckeTheta K I (heckeWeights K t u) := by
    funext t
    rw [heckeG]
  rw [hG]
  refine ContinuousAt.mul continuousAt_const ?_
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ =>
    ∑' v : idealZLattice K I,
      Real.exp (-π * ∑ i : index K, a' * ((v : EuclideanSpace ℝ (index K)) i) ^ 2)) ?_ ?_ ?_ ?_
  ·
    refine Filter.eventually_of_mem (Ioi_mem_nhds (show t₀ / 2 < t₀ by linarith)) ?_
    intro t ht
    have hcont : Continuous (fun u : logSpace K => heckeTheta K I (heckeWeights K t u)) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hj := continuousAt_heckeTheta_heckeWeights K I
        (p := ((t : ℝ), u)) (lt_trans (half_pos ht₀') (show t₀ / 2 < t from ht))
      have hin : ContinuousAt (fun u' : logSpace K => ((t : ℝ), u')) u :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hcompeq : (fun u' : logSpace K => heckeTheta K I (heckeWeights K t u'))
          = (fun q : ℝ × logSpace K => heckeTheta K I (heckeWeights K q.1 q.2))
            ∘ (fun u' : logSpace K => ((t : ℝ), u')) := rfl
      rw [hcompeq]
      exact ContinuousAt.comp (x := u) hj hin
    exact hcont.aestronglyMeasurable
  ·
    refine Filter.eventually_of_mem (Ioi_mem_nhds (show t₀ / 2 < t₀ by linarith)) ?_
    intro t ht
    refine (MeasureTheory.ae_restrict_iff' (ZSpan.fundamentalDomain_measurableSet _)).mpr ?_
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    have hca : ∀ w, a' ≤ heckeWeights K t u w := by
      intro w
      refine le_trans ?_ (le_heckeWeights_of_bounded K hR (hbox u hu)
        (le_of_lt (lt_trans (half_pos ht₀') (show t₀ / 2 < t from ht))) w)
      rw [ha'_def, hm_def]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (le_of_lt ht) (by positivity)
    rw [Real.norm_eq_abs, abs_of_pos]
    · exact heckeTheta_le_iso K I ha' hca
    ·
      have hsplit := heckeTheta_eq_one_add K I ha' hca
      have htail : 0 ≤ ∑' v : idealZLattice K I, (if v = 0 then 0
          else Real.exp (-π * ∑ i : index K,
            placeWeights K (heckeWeights K t u) i
              * ((v : EuclideanSpace ℝ (index K)) i) ^ 2)) := by
        refine tsum_nonneg (fun v => ?_)
        split_ifs
        · exact le_refl 0
        · exact (Real.exp_pos _).le
      rw [hsplit]
      linarith
  ·
    exact MeasureTheory.integrableOn_const
      (ne_top_of_lt (ZSpan.fundamentalDomain_isBounded _).measure_lt_top)
  ·
    refine Filter.Eventually.of_forall (fun u => ?_)
    have hj := continuousAt_heckeTheta_heckeWeights K I (p := ((t₀ : ℝ), u)) ht₀'
    have hin : ContinuousAt (fun t : ℝ => ((t : ℝ), u)) t₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hcompeq : (fun x : ℝ => heckeTheta K I (heckeWeights K x u))
        = (fun q : ℝ × logSpace K => heckeTheta K I (heckeWeights K q.1 q.2))
          ∘ (fun t : ℝ => ((t : ℝ), u)) := rfl
    rw [hcompeq]
    exact ContinuousAt.comp (x := t₀) hj hin

open scoped Classical in

noncomputable def unitBoxVol : ℝ :=
  (volume (ZSpan.fundamentalDomain
    ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ))).toReal

open scoped Classical in
theorem unitBoxVol_pos : 0 < unitBoxVol K := by
  rw [unitBoxVol]
  exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _)
    (ne_top_of_lt (ZSpan.fundamentalDomain_isBounded _).measure_lt_top)

open scoped Classical in

set_option maxHeartbeats 550000 in
theorem exists_heckeG_dev_bound (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ {t : ℝ}, 1 ≤ t →
      |heckeG K I t - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K|
        ≤ C * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
  obtain ⟨Cθ, c', hCθ, hc', hdev⟩ := exists_heckeTheta_dev_bound K I
  have hw : (0:ℝ) < (torsionOrder K : ℝ)⁻¹ := by
    have h1 : 0 < torsionOrder K := torsionOrder_pos K
    have : (0:ℝ) < (torsionOrder K : ℝ) := by exact_mod_cast h1
    positivity
  refine ⟨(torsionOrder K : ℝ)⁻¹ * unitBoxVol K * Cθ, c',
    by have := unitBoxVol_pos K; positivity, hc', fun {t} ht => ?_⟩
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le one_pos ht
  set B := ZSpan.fundamentalDomain
    ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ) with hBdef
  have hBmeas : MeasurableSet B := ZSpan.fundamentalDomain_measurableSet _
  have hBfin : volume B < ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

  have hcontu : Continuous (fun u : logSpace K => heckeTheta K I (heckeWeights K t u)) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hj := continuousAt_heckeTheta_heckeWeights K I (p := ((t : ℝ), u)) ht0
    have hin : ContinuousAt (fun u' : logSpace K => ((t : ℝ), u')) u :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hcompeq : (fun u' : logSpace K => heckeTheta K I (heckeWeights K t u'))
        = (fun q : ℝ × logSpace K => heckeTheta K I (heckeWeights K q.1 q.2))
          ∘ (fun u' : logSpace K => ((t : ℝ), u')) := rfl
    rw [hcompeq]
    exact ContinuousAt.comp (x := u) hj hin
  have hint : IntegrableOn (fun u : logSpace K =>
      heckeTheta K I (heckeWeights K t u)) B := by
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (ne_top_of_lt hBfin)
        (C := 1 + Cθ * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K)))))
      hcontu.aestronglyMeasurable.restrict ?_
    refine (MeasureTheory.ae_restrict_iff' hBmeas).mpr (Filter.Eventually.of_forall
      (fun u hu => ?_))
    obtain ⟨h0, hle⟩ := hdev ht u hu
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

  have hsplit : ∫ u in B, heckeTheta K I (heckeWeights K t u)
      = unitBoxVol K + ∫ u in B, (heckeTheta K I (heckeWeights K t u) - 1) := by
    rw [MeasureTheory.integral_sub hint (MeasureTheory.integrableOn_const
      (ne_top_of_lt hBfin))]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hvol : volume.real B = unitBoxVol K := by
      rw [unitBoxVol, hBdef]
      rfl
    rw [hvol]
    ring
  have hGdev : heckeG K I t - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K
      = (torsionOrder K : ℝ)⁻¹
        * ∫ u in B, (heckeTheta K I (heckeWeights K t u) - 1) := by
    rw [heckeG, ← hBdef, hsplit]
    ring
  rw [hGdev, abs_mul, abs_of_pos hw]
  have hbound : |∫ u in B, (heckeTheta K I (heckeWeights K t u) - 1)|
      ≤ Cθ * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K))) * (volume B).toReal := by
    rw [← Real.norm_eq_abs]
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hBfin (fun u hu => ?_)
    obtain ⟨h0, hle⟩ := hdev ht u hu
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  calc (torsionOrder K : ℝ)⁻¹ * |∫ u in B, (heckeTheta K I (heckeWeights K t u) - 1)|
      ≤ (torsionOrder K : ℝ)⁻¹
        * (Cθ * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K)))
            * (volume B).toReal) := by
        exact mul_le_mul_of_nonneg_left hbound hw.le
    _ = (torsionOrder K : ℝ)⁻¹ * unitBoxVol K * Cθ
        * Real.exp (-c' * t ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
        have hvol2 : (volume B).toReal = unitBoxVol K := by
          rw [unitBoxVol, hBdef]
        rw [hvol2]
        ring

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end

section

namespace FurioLombardo.Vendor.AINTLIB.DedekindResidue

section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open Asymptotics Filter
open scoped nonZeroDivisors Real

set_option maxHeartbeats 550000 in
theorem isBigO_exp_neg_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (r : ℝ) :
    (fun x : ℝ => Real.exp (-c * x ^ p)) =O[atTop] fun x : ℝ => x ^ r := by
  have h1 : (fun y : ℝ => y ^ (-r / p)) =O[atTop] (fun y => Real.exp (c * y)) :=
    (isLittleO_rpow_exp_pos_mul_atTop (-r / p) hc).isBigO
  obtain ⟨C, hC⟩ := h1.bound
  have htend : Filter.Tendsto (fun x : ℝ => x ^ p) atTop atTop := tendsto_rpow_atTop hp
  have hev := htend.eventually hC
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with x hx h1x
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos h1x
  have hxr_pos : (0:ℝ) < x ^ r := Real.rpow_pos_of_pos hx0 _
  have hexp_pos : (0:ℝ) < Real.exp (c * x ^ p) := Real.exp_pos _
  have hxp : (x ^ p) ^ (-r / p) = x ^ (-r) := by
    rw [← Real.rpow_mul hx0.le]
    congr 1
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx ⊢
  rw [hxp, Real.rpow_neg hx0.le, abs_of_pos (by positivity), abs_of_pos hexp_pos] at hx
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos hxr_pos]
  have h2 : 1 ≤ C * Real.exp (c * x ^ p) * x ^ r := by
    have h3 := mul_le_mul_of_nonneg_right hx hxr_pos.le
    rwa [inv_mul_cancel₀ hxr_pos.ne'] at h3
  have h4 : Real.exp (-c * x ^ p) = (Real.exp (c * x ^ p))⁻¹ := by
    rw [show -c * x ^ p = -(c * x ^ p) by ring, Real.exp_neg]
  rw [h4]
  calc (Real.exp (c * x ^ p))⁻¹ = (Real.exp (c * x ^ p))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp (c * x ^ p))⁻¹ * (C * Real.exp (c * x ^ p) * x ^ r) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * x ^ r := by field_simp

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
theorem continuousOn_heckeGClass (C : ClassGroup (𝓞 K)) :
    ContinuousOn (heckeGClass K C) (Set.Ioi (0:ℝ)) := by
  have hN := idealNormR_pos K (classRep K C)
  have hβ := heckeBeta_pos K
  change ContinuousOn (fun x => heckeG K (classRep K C)
    ((idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K * x)) _
  refine ContinuousOn.comp (g := heckeG K (classRep K C))
    (f := fun x : ℝ => (idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K * x)
    (t := Set.Ioi 0) (continuousOn_heckeG K _)
    ((continuous_const.mul continuous_id).continuousOn) ?_
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  exact Set.mem_Ioi.mpr (by positivity)

open scoped Classical in
theorem continuousOn_heckeF : ContinuousOn (heckeF K) (Set.Ioi (0:ℝ)) := by
  change ContinuousOn (fun x => ∑ C : ClassGroup (𝓞 K), heckeGClass K C x) _
  exact continuousOn_finsetSum _ (fun C _ => continuousOn_heckeGClass K C)

open scoped Classical in
set_option maxHeartbeats 550000 in
theorem exists_heckeGClass_dev_bound (C : ClassGroup (𝓞 K)) :
    ∃ Cb c' x₀ : ℝ, 0 < Cb ∧ 0 < c' ∧ 1 ≤ x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      |heckeGClass K C x - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K|
        ≤ Cb * Real.exp (-c' * x ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdev⟩ := exists_heckeG_dev_bound K (classRep K C)
  have hN := idealNormR_pos K (classRep K C)
  have hβ := heckeBeta_pos K
  set s : ℝ := (idealNormR K (classRep K C))⁻¹ ^ 2 * heckeBeta K with hs_def
  have hs : 0 < s := by positivity
  have hn : (0:ℝ) < (1 : ℝ) / (Module.finrank ℚ K) := div_pos one_pos (finrank_pos_real K)
  refine ⟨C₀, c₀ * s ^ ((1 : ℝ) / (Module.finrank ℚ K)), max 1 s⁻¹, hC₀,
    by have := Real.rpow_pos_of_pos hs ((1 : ℝ) / (Module.finrank ℚ K)); positivity,
    le_max_left _ _, fun {x} hx => ?_⟩
  have hx1 : (1:ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hsx : (1:ℝ) ≤ s * x := by
    have hxs : s⁻¹ ≤ x := le_trans (le_max_right _ _) hx
    calc (1:ℝ) = s * s⁻¹ := (mul_inv_cancel₀ hs.ne').symm
      _ ≤ s * x := mul_le_mul_of_nonneg_left hxs hs.le
  have hdev' := hdev hsx
  have harg : (s * x) ^ ((1 : ℝ) / (Module.finrank ℚ K))
      = s ^ ((1 : ℝ) / (Module.finrank ℚ K)) * x ^ ((1 : ℝ) / (Module.finrank ℚ K)) :=
    Real.mul_rpow hs.le hx0.le
  have hshape : heckeGClass K C x = heckeG K (classRep K C) (s * x) := rfl
  rw [hshape]
  calc |heckeG K (classRep K C) (s * x) - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K|
      ≤ C₀ * Real.exp (-c₀ * (s * x) ^ ((1 : ℝ) / (Module.finrank ℚ K))) := hdev'
    _ = C₀ * Real.exp (-(c₀ * s ^ ((1 : ℝ) / (Module.finrank ℚ K)))
          * x ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
        rw [harg]
        ring_nf

open scoped Classical in

noncomputable def heckeFConst : ℝ :=
  (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * ((torsionOrder K : ℝ)⁻¹ * unitBoxVol K)

open scoped Classical in
set_option maxHeartbeats 550000 in
theorem exists_heckeF_dev_bound :
    ∃ Cb c' x₀ : ℝ, 0 < Cb ∧ 0 < c' ∧ 1 ≤ x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      |heckeF K x - heckeFConst K|
        ≤ Cb * Real.exp (-c' * x ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
  choose Cb c x₀ hCb hc hx₀ hdev using fun C : ClassGroup (𝓞 K) =>
    exists_heckeGClass_dev_bound K C
  have hne : (Finset.univ : Finset (ClassGroup (𝓞 K))).Nonempty := Finset.univ_nonempty
  refine ⟨∑ C, Cb C, Finset.univ.inf' hne c, Finset.univ.sup' hne x₀,
    Finset.sum_pos (fun C _ => hCb C) hne,
    (Finset.lt_inf'_iff hne).mpr (fun C _ => hc C),
    le_trans (hx₀ (hne.choose)) (Finset.le_sup' _ (Finset.mem_univ _)), fun {x} hx => ?_⟩
  have hx1 : (1:ℝ) ≤ x :=
    le_trans (le_trans (hx₀ hne.choose) (Finset.le_sup' _ (Finset.mem_univ _))) hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hxpow : (0:ℝ) ≤ x ^ ((1 : ℝ) / (Module.finrank ℚ K)) :=
    (Real.rpow_pos_of_pos hx0 _).le
  have hFsum : heckeF K x - heckeFConst K
      = ∑ C : ClassGroup (𝓞 K),
        (heckeGClass K C x - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K) := by
    rw [heckeF, heckeFConst, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hFsum]
  calc |∑ C : ClassGroup (𝓞 K),
        (heckeGClass K C x - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K)|
      ≤ ∑ C : ClassGroup (𝓞 K),
        |heckeGClass K C x - (torsionOrder K : ℝ)⁻¹ * unitBoxVol K| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C : ClassGroup (𝓞 K),
        Cb C * Real.exp (-(Finset.univ.inf' hne c)
          * x ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
        refine Finset.sum_le_sum (fun C _ => ?_)
        have hdC := hdev C (le_trans (Finset.le_sup' _ (Finset.mem_univ C)) hx)
        refine le_trans hdC ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hCb C).le
        have hcC : Finset.univ.inf' hne c ≤ c C := Finset.inf'_le _ (Finset.mem_univ C)
        nlinarith
    _ = (∑ C, Cb C) * Real.exp (-(Finset.univ.inf' hne c)
          * x ^ ((1 : ℝ) / (Module.finrank ℚ K))) := by
        rw [Finset.sum_mul]

open scoped Classical in

theorem heckeF_sub_const_isBigO (r : ℝ) :
    (fun x : ℝ => heckeF K x - heckeFConst K) =O[atTop] fun x : ℝ => x ^ r := by
  obtain ⟨Cb, c', x₀, hCb, hc', hx₀, hdev⟩ := exists_heckeF_dev_bound K
  have hn : (0:ℝ) < (1 : ℝ) / (Module.finrank ℚ K) := div_pos one_pos (finrank_pos_real K)
  refine IsBigO.trans ?_ (isBigO_exp_neg_rpow hc' hn r)
  rw [isBigO_iff]
  refine ⟨Cb, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hdev hx

open scoped Classical in

noncomputable def heckeFEPair : WeakFEPair ℂ where
  f := fun x => (heckeF K x : ℂ)
  g := fun x => (heckeF K x : ℂ)
  k := 1 / 2
  ε := 1
  f₀ := (heckeFConst K : ℂ)
  g₀ := (heckeFConst K : ℂ)
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heckeF K)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heckeF K)).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq := fun x hx => by
    have h := heckeF_inversion K (Set.mem_Ioi.mp hx)
    rw [Real.sqrt_eq_rpow] at h
    change ((heckeF K (1 / x) : ℝ) : ℂ) = _
    rw [h, one_mul, smul_eq_mul]
    push_cast
    ring
  hf_top := fun r => by
    have hbase := heckeF_sub_const_isBigO K r
    rw [isBigO_iff] at hbase ⊢
    obtain ⟨C, hC⟩ := hbase
    refine ⟨C, ?_⟩
    filter_upwards [hC] with x hx
    calc ‖(heckeF K x : ℂ) - (heckeFConst K : ℂ)‖
        = ‖((heckeF K x - heckeFConst K : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ = ‖heckeF K x - heckeFConst K‖ := Complex.norm_real _
      _ ≤ C * ‖x ^ r‖ := hx
  hg_top := fun r => by
    have hbase := heckeF_sub_const_isBigO K r
    rw [isBigO_iff] at hbase ⊢
    obtain ⟨C, hC⟩ := hbase
    refine ⟨C, ?_⟩
    filter_upwards [hC] with x hx
    calc ‖(heckeF K x : ℂ) - (heckeFConst K : ℂ)‖
        = ‖((heckeF K x - heckeFConst K : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ = ‖heckeF K x - heckeFConst K‖ := Complex.norm_real _
      _ ≤ C * ‖x ^ r‖ := hx

end

end FurioLombardo.Vendor.AINTLIB.DedekindResidue

end
