import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Spectral

/-
Section 18. Restricted backport and adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a,
Maynard11over21, by Meredith2328. Only the mixed two-height spectral argument and its
physical interface are retained, with altered dependencies and private namespace.
The classical DI argument is due to the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. No import of the final theorem or the GRH chain.
-/

-- The completed c-slice with both signs. Adapted from TripleRoughBFICompletion.
-- The final theorem gives a direct family bound without assuming a mass estimate.
namespace MaynardReduction.TripleSpectrum

open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.DoubleHeight
open Erdos287.SpectralProbe Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform

noncomputable section

def slicePhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

theorem slicePhase_add (x y : ℝ) : slicePhase (x + y) = slicePhase x * slicePhase y := by
  unfold slicePhase
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]

theorem norm_slicePhase (x : ℝ) : ‖slicePhase x‖ = 1 := by
  rw [slicePhase, Complex.norm_exp]
  simp [Complex.mul_re]

lemma fourierChar_smul_eq_phase (x : ℝ) (z : ℂ) :
    Real.fourierChar x • z = slicePhase x * z := by
  rw [Circle.smul_def, Real.fourierChar_apply]
  unfold slicePhase
  congr 2
  push_cast
  ring

def klSum (c : ℕ) (ℓ m : ℤ) (r₂ : ℕ) : ℂ :=
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    Kloosterman.sum c (ℓ : ZMod c) ((m : ZMod c) * (r₂ : ZMod c)⁻¹)
  else 0

lemma klSum_eq {c : ℕ} [NeZero c] (ℓ m : ℤ) (r₂ : ℕ) :
    klSum c ℓ m r₂ = Kloosterman.sum c (ℓ : ZMod c) ((m : ZMod c) * (r₂ : ZMod c)⁻¹) := by
  unfold klSum
  simp only [NeZero.pos c, ↓reduceDIte]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : Continuous (fun y => f a y + ∑ i ∈ s, f i y) := Continuous.add hfa hfs
    simpa only [Finset.sum_cons] using hadd

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y => ∑ i ∈ s, f i y) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : Integrable (fun y => f a y + ∑ i ∈ s, f i y) μ := hfa.add hfs
    simpa only [Finset.sum_cons] using hadd

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs : Integrable (fun y => ∑ i ∈ s, f i y) μ :=
      integrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [MeasureTheory.integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

lemma wave12_affine (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) (w : ℝ) :
    (𝓕 f) (w / t) = t • ∫ y : ℝ, Real.fourierChar (-(y * w)) • f (t * y) := by
  have h := Poisson.fourier_dilate f ht w
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq] at h
  simp only [Poisson.dilate_apply] at h
  rw [h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

def cWeight (t : ℝ) : ℝ :=
  if 0 < t then 4 * DICutoff.phi DICutoff.order t / t else 0

lemma cWeight_nonneg (t : ℝ) : 0 ≤ cWeight t := by
  unfold cWeight
  split_ifs with ht
  · exact div_nonneg (mul_nonneg (by norm_num) (DICutoff.phi_bounds _ _).1) ht.le
  · exact le_rfl

lemma cWeight_ge_one_of_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 4) : 1 ≤ cWeight t := by
  unfold cWeight
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  simp only [htpos, ↓reduceIte]
  rw [DICutoff.phi_eq_one ht, mul_one]
  exact (one_le_div htpos).mpr ht.2

lemma cWeight_eq_zero_left {t : ℝ} (ht : t ≤ 1 / 2) : cWeight t = 0 := by
  unfold cWeight
  split_ifs with hpos
  · rw [DICutoff.phi_eq_zero_left ht]; ring
  · rfl

lemma cWeight_eq_zero_right {t : ℝ} (ht : 5 ≤ t) : cWeight t = 0 := by
  unfold cWeight
  split_ifs with hpos
  · rw [DICutoff.phi_eq_zero_right ht]; ring
  · rfl

lemma cWeight_le_eight (t : ℝ) : cWeight t ≤ 8 := by
  by_cases ht : t ≤ 1 / 2
  · rw [cWeight_eq_zero_left ht]; norm_num
  · push Not at ht
    have htpos : 0 < t := by linarith
    unfold cWeight
    simp only [htpos, ↓reduceIte]
    have hphi : DICutoff.phi DICutoff.order t ≤ 1 := (DICutoff.phi_bounds _ _).2
    calc 4 * DICutoff.phi DICutoff.order t / t
        ≤ 4 * 1 / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) (by linarith) (by norm_num) ht.le
      _ = 8 := by norm_num

theorem cWeight_mul_div_eq_wave12 {c B : ℕ} (hc : 0 < c) (hB : 0 < B)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (ℓ : ℤ) (θ : ℝ) :
    (cWeight ((c : ℝ) / C) : ℂ) *
      (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (Real.fourierChar ((ℓ : ℝ) * θ) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)))) =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          ((C / (c : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
          DICutoff.schwartzPhi DICutoff.order (y * ((c : ℝ) / C)) *
          slicePhase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set t : ℝ := (c : ℝ) / C
  have ht : 0 < t := div_pos hcR hC
  by_cases hφ0 : DICutoff.phi DICutoff.order t = 0
  · have hcw : cWeight t = 0 := by unfold cWeight; simp only [ht, ↓reduceIte, hφ0]; ring
    have hsp : DICutoff.schwartzPhi DICutoff.order t = 0 := by
      rw [DICutoff.schwartzPhi_apply, hφ0, Complex.ofReal_zero]
    simp [hcw, hsp]
  · have hsupp := DICutoff.support_phi_subset DICutoff.order hφ0
    set w : ℝ := D * (ℓ : ℝ) / ((B : ℝ) * C)
    have harg : ((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) = w / t := by
      dsimp only [w, t]; field_simp [hBR.ne', hcR.ne', hC.ne']
    rw [harg, wave12_affine (DICutoff.schwartzPhi DICutoff.order) ht w]
    have hcw : cWeight t = 4 * DICutoff.phi DICutoff.order t / t := by
      unfold cWeight; simp only [ht, ↓reduceIte]
    have hsupp_y : ∀ y : ℝ, y ∉ Set.Icc ((1 : ℝ) / 10) 10 →
        Real.fourierChar (-(y * w)) • DICutoff.schwartzPhi DICutoff.order (t * y) = 0 := by
      intro y hy
      have hty : DICutoff.phi DICutoff.order (t * y) = 0 := by
        rcases lt_or_ge y ((1 : ℝ) / 10) with hlt | hge
        · have hle : t * y ≤ 1 / 2 := by
            by_cases hy0 : y ≤ 0
            · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hy0).trans (by norm_num)
            · push Not at hy0
              calc t * y ≤ 5 * y := mul_le_mul_of_nonneg_right hsupp.2 hy0.le
                _ ≤ 5 * (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hlt.le (by norm_num)
                _ = 1 / 2 := by norm_num
          exact DICutoff.phi_eq_zero_left hle
        · have hgt : 10 < y := lt_of_not_ge fun hle => hy ⟨hge, hle⟩
          have h5 : 5 ≤ t * y := by
            calc (5 : ℝ) = (1 / 2 : ℝ) * 10 := by norm_num
              _ ≤ t * y := mul_le_mul hsupp.1 hgt.le (by norm_num) ht.le
          exact DICutoff.phi_eq_zero_right h5
      simp [DICutoff.schwartzPhi_apply, hty]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    rw [hcw, Complex.real_smul, fourierChar_smul_eq_phase]
    simp only [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [fourierChar_smul_eq_phase, DICutoff.schwartzPhi_apply (DICutoff.order) t]
    have hph : slicePhase ((ℓ : ℝ) * θ) * slicePhase (-(y * w)) =
        slicePhase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) := by
      rw [← slicePhase_add]
      congr 1; dsimp only [w]; ring
    have hmul_ty : t * y = y * t := mul_comm t y
    rw [hmul_ty]
    have hcoeff : ((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
          (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) * ((t : ℂ))) =
        ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) * ((C / (c : ℝ) : ℝ) : ℂ) *
          (DICutoff.phi DICutoff.order t : ℂ) := by
      dsimp only [t]
      push_cast
      have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
      have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hBR.ne'
      field_simp [hCc, hcc, hBc]
    calc ((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
          (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
            (slicePhase ((ℓ : ℝ) * θ) * ((t : ℂ) *
              (slicePhase (-(y * w)) * DICutoff.schwartzPhi DICutoff.order (y * t)))))
        = (((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
            (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) * ((t : ℂ)))) *
            (slicePhase ((ℓ : ℝ) * θ) * slicePhase (-(y * w))) *
            DICutoff.schwartzPhi DICutoff.order (y * t) := by ring
      _ = (((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) * ((C / (c : ℝ) : ℝ) : ℂ) *
            (DICutoff.phi DICutoff.order t : ℂ)) *
            slicePhase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) *
            DICutoff.schwartzPhi DICutoff.order (y * t) := by rw [hcoeff, hph]
      _ = _ := by ring

lemma kloosterman_eq_star_mixedKloostermanSum
    {r₂ S : ℕ} (q : MixedModulus r₂ S) (σ_pos ρ_pos : Bool) (p n : ℕ) :
    let c := S * q.val
    let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
    let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
    klSum c ℓ m r₂ =
      star (mixedKloostermanSum q (if (σ_pos == ρ_pos) then (p : ℤ) else -(p : ℤ)) (n : ℤ)) := by
  intro c ℓ m
  let : NeZero c := ⟨q.property.1.ne'⟩
  rw [klSum_eq]

  have hmk : ∀ a b : ℤ,
      Kloosterman.sum c (a : ZMod c) ((b : ZMod c) * (r₂ : ZMod c)⁻¹) =
        mixedKloostermanSum q a b := by
    intro a b
    dsimp only [c]
    unfold mixedKloostermanSum Erdos287.MaassPoincare.kloostermanSum Kloosterman.sum
    let u : (ZMod (S * q.val))ˣ := ZMod.unitOfIsCoprime (r₂ : ℤ) q.property.2
    have hu_val : (u : ZMod (S * q.val)) = (r₂ : ZMod (S * q.val)) := by
      simp [u, ZMod.coe_unitOfIsCoprime]
    have hu_inv : ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) = (r₂ : ZMod (S * q.val))⁻¹ := by
      rw [← hu_val, ZMod.inv_coe_unit]
    have hval_cast : ((((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)).val : ℕ) : ZMod (S * q.val)) =
        ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) :=
      ZMod.natCast_zmod_val _
    let e : (ZMod (S * q.val))ˣ ≃ (ZMod (S * q.val))ˣ :=
      ⟨fun x => u⁻¹ * x⁻¹, fun x => x⁻¹ * u⁻¹, fun x => by group, fun x => by group⟩
    refine Fintype.sum_equiv e _ _ fun x => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1
    push_cast
    rw [hval_cast, ← hu_inv]
    have hx_inv : ((u⁻¹ * x⁻¹)⁻¹ : (ZMod (S * q.val))ˣ) = x * u := by group
    rw [hx_inv]
    push_cast
    have huu : ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) * (u : ZMod (S * q.val)) = 1 := by
      exact_mod_cast Units.inv_mul u
    calc (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) +
          (b : ZMod (S * q.val)) * ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))
        = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) * 1 := by ring
      _ = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) *
            (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) * (u : ZMod (S * q.val))) := by rw [huu]
      _ = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x : ZMod (S * q.val)) * (u : ZMod (S * q.val))) := by ring
  rw [hmk ℓ m, star_mixedKloostermanSum]
  dsimp only [ℓ, m]
  cases σ_pos <;> cases ρ_pos
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact mixedKloostermanSum_neg_neg q (p : ℤ) (n : ℤ)
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, beq_iff_eq]
    have h := mixedKloostermanSum_neg_neg q (-(p : ℤ)) (n : ℤ)
    simpa only [neg_neg] using h
  · simp only [↓reduceIte, beq_self_eq_true]

def stageBSlicedSum (σ_pos ρ_pos : Bool) (S : ℕ) (C D P Q : ℝ)
    (B μ r₂ : ℕ) (g_m : ℕ → ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 ⌊5 * C / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c'),
    let c := S * c'
    (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
    ∑ p ∈ DIMellin.frequencyWindow P,
      let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
      (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
      ∑ n ∈ DIMellin.frequencyWindow Q,
        let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
        g_m n * klSum c ℓ m r₂

private lemma stageB_term_continuous' (α β γ δ : ℝ) (z : ℂ) :
    Continuous (fun y : ℝ => slicePhase (α * (β - γ * y)) * z *
      DICutoff.schwartzPhi DICutoff.order (y * δ)) := by
  have h1 : Continuous (fun y : ℝ => slicePhase (α * (β - γ * y))) := by
    unfold slicePhase; fun_prop
  have h2 : Continuous (fun y : ℝ => DICutoff.schwartzPhi DICutoff.order (y * δ)) :=
    (DICutoff.schwartzPhi DICutoff.order).continuous.comp (continuous_id.mul continuous_const)
  exact (h1.mul continuous_const).mul h2

private lemma stageB_mem_mixedPhysicalModuli
    (same : Bool) {S r₂ : ℕ} (hS : 0 < S) (hr₂ : 0 < r₂)
    {C_c P Q : ℝ} (hCc : 0 < C_c) (hP : 0 < P) (hQ : 0 < Q)
    (hYpos : 0 < spectralHeight r₂ S C_c P Q)
    (p : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q)
    (q : MixedModulus r₂ S)
    (hφ : DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0) :
    q ∈ mixedPhysicalModuli hr₂ hS (n := (n.val : ℤ))
      (m := if same then (p.val : ℤ) else -(p.val : ℤ))
      (by exact_mod_cast (frequencyWindow_pos n.property).ne')
      (by have hp0 := frequencyWindow_pos p.property; cases same <;> simp [hp0.ne'])
      (div_pos (Real.exp_pos (-10)) hYpos) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hr2R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
  set Y := spectralHeight r₂ S C_c P Q
  rw [mem_mixedPhysicalModuli_iff]
  have hnz : DICutoff.phi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0 := by
    intro h0; exact hφ (by simp [DICutoff.schwartzPhi_apply, h0])
  have hsupp := DICutoff.support_phi_subset DICutoff.order hnz
  have hq_nat : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
  have hqR : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast hq_nat
  have hp_bd := frequencyWindow_bounds hP.le p.property
  have hn_bd := frequencyWindow_bounds hQ.le n.property
  have hx_eq : mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q =
      4 * Real.pi * Real.sqrt ((p.val : ℝ) * (n.val : ℝ)) /
        (Real.sqrt (r₂ : ℝ) * (S : ℝ) * (q.val : ℝ)) := by
    unfold mixedPhysicalArgument mixedRealModulus
    cases same <;> simp [Int.natAbs_neg, mul_comm ((n.val : ℝ)) ((p.val : ℝ))] <;> ring
  have hYx_eq : Y * mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q =
      Real.sqrt (((p.val : ℝ) / P) * ((n.val : ℝ) / Q)) / ((q.val : ℝ) / C_c) := by
    rw [hx_eq]; dsimp only [Y, spectralHeight]
    rw [show ((p.val : ℝ) / P) * ((n.val : ℝ) / Q) = ((p.val : ℝ) * (n.val : ℝ)) / (P * Q) by ring,
      Real.sqrt_div (by positivity)]
    field_simp [hSR.ne', hCc.ne', hqR.ne', (Real.sqrt_pos.mpr hr2R).ne',
      (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne', Real.pi_pos.ne']
  have hYx_lo : (1 / 5 : ℝ) ≤ Y * mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q := by
    rw [hYx_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt (((p.val : ℝ) / P) * ((n.val : ℝ) / Q)) := by
      rw [Real.one_le_sqrt]
      exact one_le_mul_of_one_le_of_one_le ((one_le_div hP).mpr hp_bd.1) ((one_le_div hQ).mpr hn_bd.1)
    have hqCc : 0 < (q.val : ℝ) / C_c := div_pos hqR hCc
    calc (1 / 5 : ℝ) ≤ 1 / ((q.val : ℝ) / C_c) := div_le_div_of_nonneg_left (by norm_num) hqCc hsupp.2
      _ ≤ _ := div_le_div_of_nonneg_right h1 hqCc.le
  have hexp10 : Real.exp (-10 : ℝ) ≤ 1 / 5 := by
    rw [Real.exp_neg]
    have h5 : (5 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (5 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos 10) (by norm_num)).mpr h5
  exact (div_le_iff₀ hYpos).mpr (hexp10.trans hYx_lo |>.trans_eq (mul_comm _ _))

theorem stageBSlicedSum_eq_integral_smoothKloosterman
    (σ_pos ρ_pos : Bool) {S B μ r₂ : ℕ}
    (hS : 0 < S) (hB : 0 < B) (hr₂ : 0 < r₂) (hcop_rS : r₂.Coprime S)
    {C D P Q : ℝ} (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (g_m : ℕ → ℂ) :
    stageBSlicedSum σ_pos ρ_pos S C D P Q B μ r₂ g_m =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          smoothKloostermanSum (σ_pos == ρ_pos) hr₂ hS hP hQ
            (div_pos hC (Nat.cast_pos.mpr hS)) y
            (fun p => slicePhase
              ((if σ_pos then (p : ℝ) else -(p : ℝ)) *
                (((μ : ℝ) / (B : ℝ)) - D * y / ((B : ℝ) * C))))
            g_m := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hCc : 0 < C / (S : ℝ) := div_pos hC hSR
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set same := (σ_pos == ρ_pos)
  set C_c := C / (S : ℝ)
  set Y := spectralHeight r₂ S C_c P Q
  have hYpos : 0 < Y := by
    have hr2R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
    unfold Y spectralHeight; positivity
  set S_c' : Finset ℕ := (Finset.Icc 1 ⌊5 * C / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c')
  let mkQ (c' : S_c') : MixedModulus r₂ S :=
    ⟨c'.val, Nat.mul_pos hS (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).1,
      by exact_mod_cast (hcop_rS.mul_right (Finset.mem_filter.mp c'.property).2).isCoprime⟩
  let cell (c' : S_c') (p : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q) (y : ℝ) : ℂ :=
    slicePhase ((if σ_pos then (p.val : ℝ) else -(p.val : ℝ)) *
      (((μ : ℝ) / (B : ℝ)) - D * y / ((B : ℝ) * C))) *
    g_m n.val *
    (star (mixedKloostermanSum (mkQ c') (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
      ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
      DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
      DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)))
  have hcont_cell : ∀ c' p n, Continuous (cell c' p n) := by
    intro c' p n
    have heq : cell c' p n = fun y : ℝ =>
        slicePhase ((if σ_pos then (p.val : ℝ) else -(p.val : ℝ)) *
          (((μ : ℝ) / (B : ℝ)) - (D / ((B : ℝ) * C)) * y)) *
        (g_m n.val * (star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
          ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c))) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)) := by
      funext y; dsimp only [cell]
      rw [show D * y / ((B : ℝ) * C) = (D / ((B : ℝ) * C)) * y by ring]
      ring
    rw [heq]
    exact stageB_term_continuous' _ _ _ _ _
  unfold stageBSlicedSum
  rw [← Finset.sum_attach S_c']
  have hpush : ∀ c' : S_c',
      (cWeight (((S * c'.val : ℕ) : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * ((S * c'.val : ℕ) : ℝ)) : ℝ) : ℂ) *
      (∑ p ∈ DIMellin.frequencyWindow P,
        let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / ((S * c'.val : ℕ) : ℝ)) * (ℓ : ℝ))) *
        ∑ n ∈ DIMellin.frequencyWindow Q,
          let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
          g_m n * klSum (S * c'.val) ℓ m r₂) =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          ∑ p : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y := by
    intro c'
    have hc'1 : 0 < c'.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).1
    have hcpos : 0 < S * c'.val := Nat.mul_pos hS hc'1
    have hc_ratio : ((S * c'.val : ℕ) : ℝ) / C = (c'.val : ℝ) / C_c := by
      dsimp only [C_c]; push_cast; field_simp [hSR.ne', hC.ne']
    have hCc_ratio : C / ((S * c'.val : ℕ) : ℝ) = C_c / (c'.val : ℝ) := by
      dsimp only [C_c]; push_cast; field_simp [hSR.ne', hC.ne']
    rw [Finset.mul_sum, ← Finset.sum_attach (DIMellin.frequencyWindow P)]
    have hp_step : ∀ p : DIMellin.frequencyWindow P,
        (cWeight (((S * c'.val : ℕ) : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * ((S * c'.val : ℕ) : ℝ)) : ℝ) : ℂ) *
          (let ℓ : ℤ := if σ_pos then (p.val : ℤ) else -(p.val : ℤ)
          (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((D / (B : ℝ)) / ((S * c'.val : ℕ) : ℝ)) * (ℓ : ℝ))) *
          ∑ n ∈ DIMellin.frequencyWindow Q,
            let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
            g_m n * klSum (S * c'.val) ℓ m r₂) =
        ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
          ∫ y in Set.Icc ((1 : ℝ) / 10) 10, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y := by
      intro p
      dsimp only
      have hw12 := cWeight_mul_div_eq_wave12 hcpos hB hC hD
        (if σ_pos then (p.val : ℤ) else -(p.val : ℤ)) ((μ : ℝ) / (B : ℝ))
      have hℓ_cast : ((if σ_pos then (p.val : ℤ) else -(p.val : ℤ) : ℤ) : ℝ) =
          if σ_pos then (p.val : ℝ) else -(p.val : ℝ) := by cases σ_pos <;> simp
      rw [← mul_assoc, mul_assoc (cWeight _ : ℂ), hw12, mul_assoc]
      congr 1
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [hc_ratio, hCc_ratio, hℓ_cast, Finset.mul_sum, ← Finset.sum_attach (DIMellin.frequencyWindow Q)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hk := kloosterman_eq_star_mixedKloostermanSum (mkQ c') σ_pos ρ_pos p.val n.val
      dsimp only [cell]
      rw [hk]; ring
    rw [Finset.sum_congr rfl (fun p _ => hp_step p), ← Finset.mul_sum]
    congr 1
    have hint_p : ∀ p ∈ (DIMellin.frequencyWindow P).attach,
        IntegrableOn (fun y : ℝ => ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
          (Set.Icc ((1 : ℝ) / 10) 10) := fun p _ =>
      (continuous_finset_sum_aux Finset.univ (fun n y => cell c' p n y)
        (fun n _ => hcont_cell c' p n)).continuousOn.integrableOn_Icc
    rw [← integral_finset_sum_aux _ _ hint_p]
    rfl
  rw [Finset.sum_congr rfl (fun c' _ => hpush c'), ← Finset.mul_sum]
  congr 1
  have hint_c' : ∀ c' ∈ S_c'.attach,
      IntegrableOn (fun y : ℝ =>
        ∑ p : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
        (Set.Icc ((1 : ℝ) / 10) 10) := fun c' _ =>
    (continuous_finset_sum_aux Finset.univ
      (fun p y => ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
      (fun p _ => continuous_finset_sum_aux Finset.univ (fun n y => cell c' p n y)
        (fun n _ => hcont_cell c' p n))).continuousOn.integrableOn_Icc
  rw [← integral_finset_sum_aux _ _ hint_c']
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  unfold smoothKloostermanSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [cell]
  rw [← Finset.mul_sum]
  congr 1
  set M_phys := mixedPhysicalModuli hr₂ hS (n := (n.val : ℤ))
    (m := if same then (p.val : ℤ) else -(p.val : ℤ))
    (by exact_mod_cast (frequencyWindow_pos n.property).ne')
    (by have hp0 := frequencyWindow_pos p.property; cases same <;> simp [hp0.ne'])
    (div_pos (Real.exp_pos (-10)) hYpos)
  have hlhs_fil : (∑ c' ∈ S_c'.attach,
        star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c))) =
      ∑ c' ∈ S_c'.attach.filter (fun c' => DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) ≠ 0),
        star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c' _ hnot => ?_
    have h0 : DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩)
    simp [h0]
  have hrhs_fil : (∑ q ∈ M_phys,
        star (mixedKloostermanSum q (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / C_c))) =
      ∑ q ∈ M_phys.filter (fun q => DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0),
        star (mixedKloostermanSum q (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / C_c)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have h0 : DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    simp [h0]
  rw [hlhs_fil, hrhs_fil]
  refine Finset.sum_bij (fun c' _ => mkQ c') ?_ ?_ ?_ ?_
  · intro c' hc'
    have hφ := (Finset.mem_filter.mp hc').2
    refine Finset.mem_filter.mpr ⟨?_, hφ⟩
    exact stageB_mem_mixedPhysicalModuli same hS hr₂ hCc hP hQ hYpos p n (mkQ c') hφ
  · intro c₁ _ c₂ _ heq
    exact Subtype.ext (congrArg (fun q : MixedModulus r₂ S => q.val) heq)
  · intro q hq
    obtain ⟨_, hφ⟩ := Finset.mem_filter.mp hq
    have hnz : DICutoff.phi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0 := by
      intro h0; exact hφ (by simp [DICutoff.schwartzPhi_apply, h0])
    have hsupp := DICutoff.support_phi_subset DICutoff.order hnz
    have hqpos : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
    have hq_le : q.val ≤ ⌊5 * C / (S : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : (q.val : ℝ) ≤ 5 * C_c := (div_le_iff₀ hCc).mp hsupp.2
      dsimp only [C_c] at h1; linarith [show 5 * (C / (S : ℝ)) = 5 * C / (S : ℝ) by ring]
    have hq_cop : r₂.Coprime q.val := by
      have h1 : Nat.Coprime r₂ (S * q.val) := by
        have := Int.isCoprime_iff_gcd_eq_one.mp q.property.2
        rw [Int.gcd_natCast_natCast] at this
        exact this
      exact (Nat.coprime_mul_iff_right.mp h1).2
    have hmem : q.val ∈ S_c' :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hq_le⟩, hq_cop⟩
    exact ⟨⟨q.val, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hφ⟩, Subtype.ext rfl⟩
  · intro _ _; rfl

end
end MaynardReduction.TripleSpectrum

namespace MaynardReduction.TripleSpectrum

open Finset Filter Complex MeasureTheory
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable section

-- Varying-level surface bounds from TripleRoughBFISpectralPart1.
private lemma continuous_finset_sum_sp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_cons (f := fun i => f i y) ha
    rw [hadd]; exact hfa.add hfs

private lemma cont_const_mul_comp_sp (c₁ : ℂ) (c₂ : ℝ) (g : ℝ → ℂ) (hg : Continuous g) :
    Continuous (fun y : ℝ => c₁ * g (y * c₂)) := by fun_prop

private lemma integral_finset_sum_sp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  suffices h : Integrable (fun y => ∑ i ∈ s, f i y) μ ∧ (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ from h.2
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    obtain ⟨hfs, heq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_cons (f := fun i => f i y) ha
    refine ⟨by rw [hadd]; exact hfa.add hfs, ?_⟩
    simp_rw [Finset.sum_cons]
    rw [MeasureTheory.integral_add hfa hfs, heq]

theorem fixed_surface_mass_l_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (same : Bool) (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    (a : ι → ℕ → ℂ) {P M_lev E_A : ℝ} (hP : 0 < P) (hM_lev : 0 < M_lev)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hEA_sum : (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2) ≤ E_A) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / P))
        (natCarrier (DIMellin.frequencyWindow P))
        (fun n => if same
          then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
          else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
      (1 + |τ|) ^ 2 * (100000000 * (1 + P / M_lev) * E_A) := by
  have hper : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / P))
        (natCarrier (DIMellin.frequencyWindow P))
        (fun n => if same
          then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
          else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
      100000000 * (1 + P / M_lev) * (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) := by
    intro i
    have hfix := CorrectedBound.fixed_surface_mass_bound
      (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
      (natCarrier (DIMellin.frequencyWindow P))
      (fun n => if same
        then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
      hP (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))
      (fun n hn => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simpa using (frequencyWindow_bounds hP.le hm).2)
    have hnorm_eq : (∑ n ∈ natCarrier (DIMellin.frequencyWindow P),
          ‖if same
            then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n)‖ ^ 2) =
        ∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2 := by
      unfold natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, norm_star, natCoefficient, norm_mul,
        geometricMellinPhase_norm, mul_one] <;> rfl
    rw [hnorm_eq] at hfix
    refine hfix.trans ?_
    have hlev : 1 + P / ((r₂ i.val * S i.val : ℕ) : ℝ) ≤ 1 + P / M_lev := add_le_add le_rfl (div_le_div_of_nonneg_left hP.le hM_lev (hmod_lo i.val i.property))

    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htau1 : (1 : ℝ) ≤ (1 + |τ|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg τ])
  calc (∑ i ∈ Idx.attach, _)
      ≤ ∑ i ∈ Idx.attach, 100000000 * (1 + P / M_lev) * (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 100000000 * (1 + P / M_lev) * ∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2)]
    _ ≤ 100000000 * (1 + P / M_lev) * E_A := mul_le_mul_of_nonneg_left hEA_sum (by positivity)
    _ ≤ (1 + |τ|) ^ 2 * (100000000 * (1 + P / M_lev) * E_A) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity)
          ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEA_sum)) htau1

theorem fixed_surface_mass_m_twist_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (r₂ S : ι → ℕ)
    (hr₂ : ∀ i ∈ Idx, 0 < r₂ i) (hS : ∀ i ∈ Idx, 0 < S i)
    (b : ι → ℕ → ℂ) {Q M_lev E_B : ℝ} (hQ : 0 < Q) (hM_lev : 0 < M_lev)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2) ≤ E_B) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) := by
  have hper : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
        (max 1 (((r₂ i.val * S i.val : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) := by
    intro i
    have hfix := CorrectedBound.fixed_surface_mass_bound
      (Nat.mul_pos (hr₂ i.val i.property) (hS i.val i.property))
      (natCarrier (DIMellin.frequencyWindow Q))
      (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
      hQ (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n hn => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simpa using (frequencyWindow_bounds hQ.le hm).2)
    have hnorm_eq : (∑ n ∈ natCarrier (DIMellin.frequencyWindow Q),
          ‖conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n)‖ ^ 2) =
        ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2 := by
      unfold natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [natCoefficient, RCLike.norm_conj, norm_mul, geometricMellinPhase_norm, mul_one]; rfl
    rw [hnorm_eq] at hfix
    refine hfix.trans ?_
    have hlev : 1 + Q / ((r₂ i.val * S i.val : ℕ) : ℝ) ≤ 1 + Q / M_lev := add_le_add le_rfl (div_le_div_of_nonneg_left hQ.le hM_lev (hmod_lo i.val i.property))

    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htau1 : (1 : ℝ) ≤ (1 + |τ|) ^ 6 := one_le_pow₀ (by linarith [abs_nonneg τ])
  calc (∑ i ∈ Idx.attach, _)
      ≤ ∑ i ∈ Idx.attach, 100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 100000000 * (1 + Q / M_lev) * ∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2)]
    _ ≤ 100000000 * (1 + Q / M_lev) * E_B := mul_le_mul_of_nonneg_left hEB_sum (by positivity)
    _ ≤ (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity)
          ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB_sum)) htau1

theorem stageB_family_spectral_bound_varS {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool)
    (S B μ r₂ : ι → ℕ)
    (hS : ∀ i ∈ Idx, 0 < S i) (hB : ∀ i ∈ Idx, 0 < B i)
    (hr₂ : ∀ i ∈ Idx, 1 < r₂ i) (hcop_rS : ∀ i ∈ Idx, (r₂ i).Coprime (S i))
    (w_lbl : ι → ℂ) (g_m : ι → ℕ → ℂ)
    {C D P Q B_min M_w C_scale Y_max G M_lev E_A E_B E_M1 E_M2 : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G) (hM_lev : 0 < M_lev)
    (hE_A : 0 ≤ E_A) (hE_B : 0 ≤ E_B) (hE_M1 : 0 ≤ E_M1) (hE_M2 : 0 ≤ E_M2)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ (B i : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (Z₁ Z₂ : ι → ℝ) (hZ₁ : ∀ i ∈ Idx, 0 < Z₁ i) (hZ₂ : ∀ i ∈ Idx, 0 < Z₂ i)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (r₂ i : ℝ) * (S i : ℝ) * (C / (S i : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ^ 2 ≤ G ^ 4 * (Z₁ i * Z₂ i))
    (hEA_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P,
        ‖slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))‖ ^ 2) ≤ E_A)
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B)
    (hM1_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10, ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property))
          (Z₁ i.val) (natCarrier (DIMellin.frequencyWindow P))
          (fun n => if (σ_pos == ρ_pos)
            then natCoefficient (fun m =>
              slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m =>
              slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * E_M1)
    (hM2_sum : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property))
          (Z₂ i.val) (natCarrier (DIMellin.frequencyWindow Q))
          (fun n => conj (natCoefficient (fun m => g_m i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
          (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
        (1 + |τ|) ^ 6 * E_M2) :
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) := by
  set same := (σ_pos == ρ_pos)
  have hCc : ∀ i ∈ Idx, 0 < C / (S i : ℝ) := fun i hi => div_pos hC (Nat.cast_pos.mpr (hS i hi))
  let a_fn (i : ι) (y : ℝ) (p : ℕ) : ℂ :=
    slicePhase ((if σ_pos then (p : ℝ) else -(p : ℝ)) *
      (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))
  let F_i (i : Idx) (y : ℝ) : ℂ :=
    w_lbl i.val * ((4 * D / ((B i.val : ℝ) * C) : ℝ) : ℂ) *
      smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
        hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)
  have hrew : (∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)) =
      ∑ i ∈ Idx.attach, ∫ y in Set.Icc ((1 : ℝ) / 10) 10, F_i i y := by
    rw [← Finset.sum_attach Idx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stageBSlicedSum_eq_integral_smoothKloosterman σ_pos ρ_pos (hS i.val i.property) (hB i.val i.property)
      (zero_lt_one.trans (hr₂ i.val i.property)) (hcop_rS i.val i.property) hC hD hP hQ (g_m i.val)]
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  have hcont_F : ∀ i : Idx, Continuous (F_i i) := by
    intro i
    dsimp only [F_i]
    refine continuous_const.mul ?_
    unfold smoothKloostermanSum
    refine continuous_finset_sum_sp _ _ fun m _ => continuous_finset_sum_sp _ _ fun n _ => ?_
    have hca : Continuous (fun y : ℝ => a_fn i.val y m.val) := by
      dsimp only [a_fn]; unfold slicePhase; fun_prop
    have hYi : 0 < spectralHeight (r₂ i.val) (S i.val) (C / (S i.val : ℝ)) P Q := by
      have hr2i : (0 : ℝ) < (r₂ i.val : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (hr₂ i.val i.property))
      have hSi : (0 : ℝ) < (S i.val : ℝ) := Nat.cast_pos.mpr (hS i.val i.property)
      have hCci := hCc i.val i.property
      unfold spectralHeight; positivity
    have hΦ_cont : Continuous (fun t : ℝ => (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t) :=
      (DICutoff.schwartzPhi DICutoff.order).continuous
    have hcsum : Continuous (fun y : ℝ =>
        ∑ q ∈ mixedPhysicalModuli (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property) (n := (n.val : ℤ))
          (m := if same then (m.val : ℤ) else -(m.val : ℤ))
          (by exact_mod_cast (frequencyWindow_pos n.property).ne')
          (by have hm0 := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne'])
          (div_pos (Real.exp_pos (-10)) hYi),
          star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((C / (S i.val : ℝ) / (q.val : ℝ) : ℝ) : ℂ) *
            DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / (C / (S i.val : ℝ))) *
            DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / (C / (S i.val : ℝ))))) :=
      continuous_finset_sum_sp _ _ fun q _ =>
        cont_const_mul_comp_sp _ _ (fun t : ℝ => (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t) hΦ_cont
    exact (hca.mul continuous_const).mul hcsum
  have hint_F : ∀ i ∈ Idx.attach, IntegrableOn (F_i i) (Set.Icc ((1 : ℝ) / 10) 10) := fun i _ =>
    (hcont_F i).continuousOn.integrableOn_Icc
  set B_spec : ℝ :=
    (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
      (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
       G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
           Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))
  have hB_spec_nn : 0 ≤ B_spec := by
    have hlogY : 0 ≤ 1 + Real.log (2 * Y_max) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y_max by linarith)]
    have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
    dsimp only [B_spec]; positivity
  have hpt_y : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      ‖∑ i ∈ Idx.attach, F_i i y‖ ≤ (4 * M_w * D / (B_min * C)) * B_spec := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hfam := family_smooth_kloosterman_bound Idx same r₂ S hr₂ hS
      hcop_rS (fun i => C / (S i : ℝ)) hCc (fun i => a_fn i y) g_m
      hP hQ hy_pos hC_scale hY_max hG hM_lev hE_A hE_B hE_M1 hE_M2
      Z₁ Z₂ hZ₁ hZ₂ hY_lo hY_hi hmod_lo hC_hi hscale (hEA_sum y hy) hEB_sum
      (hM1_sum y hy) hM2_sum
    calc ‖∑ i ∈ Idx.attach, F_i i y‖
        ≤ ∑ i ∈ Idx.attach, ‖F_i i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Idx.attach, (4 * M_w * D / (B_min * C)) *
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
              hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [F_i]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hC.le))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hB_le : 4 * D / ((B i.val : ℝ) * C) ≤ 4 * D / (B_min * C) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hB_min hC)
              (mul_le_mul_of_nonneg_right (hB_lo i.val i.property) hC.le)
          calc ‖w_lbl i.val‖ * (4 * D / ((B i.val : ℝ) * C))
              ≤ M_w * (4 * D / (B_min * C)) :=
                mul_le_mul (hw_hi i.val i.property) hB_le (div_nonneg (by positivity) (by positivity)) hM_w
            _ = 4 * M_w * D / (B_min * C) := by ring
      _ = (4 * M_w * D / (B_min * C)) * ∑ i ∈ Idx.attach,
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) (hS i.val i.property)
              hP hQ (hCc i.val i.property) y (a_fn i.val y) (g_m i.val)‖ := by rw [← Finset.mul_sum]
      _ ≤ (4 * M_w * D / (B_min * C)) * B_spec := mul_le_mul_of_nonneg_left hfam (by positivity)
  rw [hrew, ← integral_finset_sum_sp _ _ hint_F]
  have hint_norm : IntegrableOn (fun y => ‖∑ i ∈ Idx.attach, F_i i y‖) (Set.Icc ((1 : ℝ) / 10) 10) :=
    ((continuous_finset_sum_sp _ _ fun i _ => hcont_F i).norm).continuousOn.integrableOn_Icc
  have hvol : volume.real (Set.Icc ((1 : ℝ) / 10) 10) ≤ 10 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc ‖∫ y in Set.Icc ((1 : ℝ) / 10) 10, ∑ i ∈ Idx.attach, F_i i y‖
      ≤ ∫ y in Set.Icc ((1 : ℝ) / 10) 10, ‖∑ i ∈ Idx.attach, F_i i y‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _y in Set.Icc ((1 : ℝ) / 10) 10, ((4 * M_w * D / (B_min * C)) * B_spec) :=
        MeasureTheory.setIntegral_mono_on hint_norm (integrableOn_const (by simp)) measurableSet_Icc hpt_y
    _ = volume.real (Set.Icc ((1 : ℝ) / 10) 10) * ((4 * M_w * D / (B_min * C)) * B_spec) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ 10 * ((4 * M_w * D / (B_min * C)) * B_spec) :=
        mul_le_mul_of_nonneg_right hvol (mul_nonneg (by positivity) hB_spec_nn)
    _ = (40 * M_w * D / (B_min * C)) * B_spec := by ring

-- Combine the signed physical interface and the actual fixed-level Selberg estimates.
-- This covers the natural-height case, not the raised columns for the general unequal branch.
set_option maxHeartbeats 1800000 in
theorem stageB_family_natural {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool)
    (S B μ r₂ : ι → ℕ)
    (hS : ∀ i ∈ Idx, 0 < S i) (hB : ∀ i ∈ Idx, 0 < B i)
    (hr₂ : ∀ i ∈ Idx, 1 < r₂ i) (hcop_rS : ∀ i ∈ Idx, (r₂ i).Coprime (S i))
    (w_lbl : ι → ℂ) (g_m : ι → ℕ → ℂ)
    {C D P Q B_min M_w C_scale Y_max G M_lev E_B : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G) (hM_lev : 0 < M_lev)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ (B i : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S i : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (r₂ i : ℝ) * (S i : ℝ) * (C / (S i : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (r₂ i) (S i) (C / (S i : ℝ)) P Q ^ 2 ≤
      G ^ 4 * (max 1 (((r₂ i * S i : ℕ) : ℝ) / P) * max 1 (((r₂ i * S i : ℕ) : ℝ) / Q)))
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B) :
    let E_A := (Idx.card : ℝ) * ((DIMellin.frequencyWindow P).card : ℝ)
    let M_A := 100000000 * (1 + P / M_lev) * E_A
    let M_B := 100000000 * (1 + Q / M_lev) * E_B
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos (S i) C D P Q (B i) (μ i) (r₂ i) (g_m i)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + M_A) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + M_B))) := by
  intro E_A M_A M_B
  have hr : ∀ i ∈ Idx, 0 < r₂ i := fun i hi => zero_lt_one.trans (hr₂ i hi)
  have hB₀ : 0 ≤ E_B :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB_sum
  have hA₀ : 0 ≤ E_A := by dsimp only [E_A]; positivity
  let a : ℝ → ι → ℕ → ℂ := fun y i m =>
    slicePhase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
      (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))
  have hA (y : ℝ) : (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a y i m‖ ^ 2) ≤ E_A := by
    simp [a, E_A, norm_slicePhase]
  exact stageB_family_spectral_bound_varS Idx σ_pos ρ_pos S B μ r₂ hS hB hr₂ hcop_rS w_lbl g_m
    hC hD hP hQ hB_min hM_w hC_scale hY_max hG hM_lev hA₀ hB₀
    (show 0 ≤ M_A by dsimp only [M_A]; positivity)
    (show 0 ≤ M_B by dsimp only [M_B]; positivity)
    hB_lo hw_hi
    (fun i => max 1 (((r₂ i * S i : ℕ) : ℝ) / P))
    (fun i => max 1 (((r₂ i * S i : ℕ) : ℝ) / Q))
    (fun _ _ => zero_lt_one.trans_le (le_max_left _ _))
    (fun _ _ => zero_lt_one.trans_le (le_max_left _ _))
    hY_lo hY_hi hmod_lo hC_hi hscale (fun y _ => hA y) hEB_sum
    (fun y _ => fixed_surface_mass_l_twist_varS Idx (σ_pos == ρ_pos) r₂ S hr hS (a y)
      hP hM_lev hmod_lo (hA y))
    (fixed_surface_mass_m_twist_varS Idx r₂ S hr hS g_m hQ hM_lev hmod_lo hEB_sum)

end

end MaynardReduction.TripleSpectrum

/-
Section 18. Restricted adaptation of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
(Meredith2328), with Erdos287 vendor arguments from
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The raised rational column only, under local namespaces.
No project leaf theorem, no unrelated analytic dependency.
-/

-- The density trace from VendorSwitchSkewSource and the additive Fourier identities.
section PartColumn

open MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open scoped Topology ComplexConjugate

namespace MaynardReduction.TripleSpectrum.Raised

noncomputable section

set_option maxHeartbeats 1800000 in

theorem fixed_mass_le_physical {P Y : ℝ} (hP : 0 < P) (hY : 1 ≤ Y)
    (l : ℕ+) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    surfaceMass l.pos Y I a (fun n hnI => (hn n hnI).ne') ≤
      16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / (l : ℕ)) * coefficientMass I a +
        ‖physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) l I
          (fun n => conj (a n)) (fun n => conj (a n)) (fun n hnI => (hn n hnI).ne')‖) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  let g := Tests.logTest Y hY
  let b : ℤ → ℂ := fun n => conj (a n)
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
    (1 + P / (l : ℕ)) * coefficientMass I a
  have ht := bandTracePairing_tendsto g hY l I b b hn hn0
  refine ge_of_tendsto ((tendsto_const_nhds (x := B) |>.add ht.norm).const_mul 16) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj' : (1:ℝ) / 4 ≤ j := by linarith
  have hA := coefficientMass_nonneg I a
  have he : ‖Signed.spectralError g hY l j I b b hn0‖ ≤ B := by
    have hD := Tests.logTest_derivativeBudget Y hY
    have hlog : 0 ≤ 1 + Real.log (2*Y) :=
      by exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    have hl0 : (0 : ℝ) < (l : ℕ) := by exact_mod_cast l.pos
    refine (Ordinary.norm_spectralError_le g hY l j I b b hP hn hnP hA
      (coefficientMass_conj I a) (coefficientMass_conj I a)).trans ?_
    dsimp only [B, g]
    gcongr
  have hv : surfaceMass l.pos Y I a hn0 ≤ 16 *
      ((Signed.spectralError g hY l j I b b hn0).re +
      (bandTracePairing g hY l j I b b hn0).re) := by
    have hc := surfaceMass_le_source_pairing l.pos j hj' Y hY I a hn0
    rw [bandTracePairing_partition _ hY l j hj']
    simp only [b, g, Complex.sub_re, Complex.neg_re, Complex.conj_conj] at hc ⊢
    convert hc using 1; ring
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((Complex.re_le_norm _).trans he) (Complex.re_le_norm _)) (by norm_num))

end

end MaynardReduction.TripleSpectrum.Raised

end PartColumn

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset
open scoped ComplexConjugate

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

def δ (x : ℝ) : ℝ := |x - (round x : ℝ)|

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]

@[simp] theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re]

@[simp] theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp

@[simp] theorem phase_add_int (x : ℝ) (n : ℤ) : phase (x + n) = phase x := by
  rw [phase_add, phase_int, mul_one]

@[simp] theorem phase_sub_int (x : ℝ) (n : ℤ) : phase (x - n) = phase x := by
  simpa only [sub_eq_add_neg, Int.cast_neg] using phase_add_int x (-n)

theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m * x) = phase x ^ m := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem char_eq_phase (c : ℕ) [NeZero c] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod c) = phase (n / (c : ℝ)) := by
  rw [ZMod.stdAddChar_coe, phase]
  congr 1
  push_cast
  ring

theorem δ_nonneg (x : ℝ) : 0 ≤ δ x := abs_nonneg _

theorem δ_le_half (x : ℝ) : δ x ≤ 1 / 2 := abs_sub_round x

theorem δ_le (x : ℝ) (n : ℤ) : δ x ≤ |x - n| := round_le x n

theorem δ_le_abs (x : ℝ) : δ x ≤ |x| := by simpa using δ_le x 0

@[simp] theorem δ_int (n : ℤ) : δ n = 0 := by simp [δ]

@[simp] theorem δ_add_int (x : ℝ) (n : ℤ) : δ (x + n) = δ x := by
  unfold δ
  rw [round_add_intCast]
  push_cast
  ring_nf

@[simp] theorem δ_sub_int (x : ℝ) (n : ℤ) : δ (x - n) = δ x := by
  simpa only [sub_eq_add_neg, Int.cast_neg] using δ_add_int x (-n)

theorem δ_add_le (x y : ℝ) : δ (x + y) ≤ δ x + δ y := by
  refine (δ_le _ (round x + round y)).trans ?_
  rw [Int.cast_add, add_sub_add_comm]
  exact abs_add_le _ _

@[simp] theorem δ_neg (x : ℝ) : δ (-x) = δ x := by
  have h (y : ℝ) : δ (-y) ≤ δ y := by
    refine (δ_le _ (-round y)).trans_eq ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    rfl
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

theorem δ_sub_le (x y : ℝ) : δ (x - y) ≤ δ x + δ y := by
  simpa only [sub_eq_add_neg, δ_neg] using δ_add_le x (-y)

theorem δ_nat_mul_le (m : ℕ) (x : ℝ) : δ (m * x) ≤ m * δ x := by
  refine (δ_le _ ((m : ℤ) * round x)).trans_eq ?_
  push_cast
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  rfl

theorem phase_lower (x : ℝ) : 4 * δ x ≤ ‖phase x - 1‖ := by
  rw [← phase_sub_int x (round x), phase, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
    show 2 * Real.pi * (x - ↑(round x)) / 2 = Real.pi * (x - ↑(round x)) by ring]
  have hp := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * (x - ↑(round x))) (by
    rw [abs_mul, abs_of_pos hp]
    nlinarith [δ_le_half x, mul_le_mul_of_nonneg_left (abs_sub_round x) hp.le])
  rw [abs_mul, abs_of_pos hp] at h
  unfold δ
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1
  field_simp
  ring

theorem phase_ne_one {x : ℝ} (hx : δ x ≠ 0) : phase x ≠ 1 := by
  intro hp
  have h := phase_lower x
  rw [hp, sub_self, norm_zero] at h
  exact hx (le_antisymm (by linarith) (δ_nonneg _))

def positiveBox (P : ℝ) : Finset ℤ := Icc ⌈P⌉ ⌊2 * P⌋

theorem mem_positiveBox {P : ℝ} {n : ℤ} :
    n ∈ positiveBox P ↔ P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P := by
  simp only [positiveBox, mem_Icc, Int.ceil_le, Int.le_floor]

def unitRange (c : ℕ) : Finset (ZMod c)ˣ :=
  if h : c ≠ 0 then
    letI : NeZero c := ⟨h⟩
    univ
  else ∅

theorem unitRange_eq (c : ℕ) [NeZero c] : unitRange c = univ := by
  rw [unitRange, dite_eq_left (NeZero.ne c)]

theorem positiveBox_pos {P : ℝ} (hP : 0 < P) {n : ℤ} (hn : n ∈ positiveBox P) : 0 < n := by
  exact_mod_cast hP.trans_le (mem_positiveBox.mp hn).1

open Erdos287.ClassicalDI.IntervalMean

def lineSum (I : Finset ℤ) (B : ℤ → ℂ) (r b : ℝ) : ℂ :=
  ∑ n ∈ I, B n * logPhase r n * phase (n * b)

end

end MaynardReduction.TripleSpectrum.Raised.Additive

namespace MaynardReduction.TripleSpectrum.Raised.Additive

noncomputable section

def divisorsAt (q : ℕ) (W Y : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊(8 * Real.pi * Real.exp 10 * W * Y) / q⌋₊

theorem mem_divisorsAt {d q : ℕ} {W Y : ℝ} :
    d ∈ divisorsAt q W Y ↔ 0 < d ∧ (d : ℝ) ≤ (8 * Real.pi * Real.exp 10 * W * Y) / q := by
  rw [divisorsAt, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, h⟩
    by_cases hp : 0 ≤ (8 * Real.pi * Real.exp 10 * W * Y) / q
    · exact ⟨hd, (Nat.cast_le.mpr h).trans (Nat.floor_le hp)⟩
    · rw [Nat.floor_of_nonpos (le_of_not_ge hp)] at h
      omega
  · exact fun h => ⟨h.1, Nat.le_floor h.2⟩

end

end MaynardReduction.TripleSpectrum.Raised.Additive

section PartAdditiveDensity

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287.ClassicalDI.Tests Filter MeasureTheory

noncomputable section

def density6 (s : ℝ) : ℝ := (1 + |s|) ^ 6 * ‖densityFourierDensity s‖

theorem density6_nonneg (s : ℝ) : 0 ≤ density6 s := by unfold density6; positivity

theorem density6_continuous : Continuous density6 :=
  ((continuous_const.add continuous_abs).pow 6).mul densityFourierDensity_continuous.norm

theorem density6_integrable : Integrable density6 := by
  refine (integrable_inv_one_add_sq.const_mul
    ((2 : ℝ) ^ 7 * densityFourierBudget 8)).mono' density6_continuous.aestronglyMeasurable ?_
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (density6_nonneg _)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
  calc
    _ ≤ density6 s * (1 + |s|) ^ 2 := mul_le_mul_of_nonneg_left hsq (density6_nonneg _)
    _ = (1 + |s|) ^ 8 * ‖densityFourierDensity s‖ := by
      rw [density6, show (8 : ℕ) = 6 + 2 by decide, pow_add]
      ring
    _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖densityFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (densityFourierDensity_weighted_bound 8 s) (by positivity)

def density6Cost : ℝ := ∫ s : ℝ, density6 s

theorem density6Cost_nonneg : 0 ≤ density6Cost := integral_nonneg density6_nonneg

end

end MaynardReduction.TripleSpectrum.Raised.Additive

end PartAdditiveDensity

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean
open scoped ComplexConjugate

noncomputable section

def coordinate {c : ℕ} (z : (ZMod c)ˣ) : ℝ := (z : ZMod c).val / (c : ℝ)

private theorem char_coordinate {c : ℕ} [NeZero c] (n : ℤ) (z : (ZMod c)ˣ) :
    ZMod.stdAddChar ((n : ZMod c) * (z : ZMod c)) = phase (n * coordinate z) := by
  have he : ((n * ((z : ZMod c).val : ℤ) : ℤ) : ZMod c) = (n : ZMod c) * (z : ZMod c) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← he, char_eq_phase, coordinate]
  push_cast
  rw [mul_div_assoc]

theorem coefficient_expansion (q : ℕ+) (n m : ℤ) :
    SpectralProbe.positiveKloostermanCoefficient q n m =
      ((q : ℕ) : ℂ)⁻¹ * ∑ z ∈ unitRange q,
        phase (n * -coordinate z) * phase (m * -coordinate z⁻¹) := by
  let _ : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  rw [SpectralProbe.positiveKloostermanCoefficient, Kloosterman.sum, unitRange_eq,
    div_eq_inv_mul, star_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [AddChar.map_add_eq_mul, char_coordinate, char_coordinate,
    Complex.star_def, map_mul, conj_phase, conj_phase, mul_neg, mul_neg]

def mixedRectangle (q : ℕ+) (I : Finset ℤ) (B : ℤ → ℂ) (r : ℝ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I,
    star (B m) * B n * SpectralProbe.positiveKloostermanCoefficient q n m *
      (logPhase r n * logPhase r m)

set_option maxHeartbeats 900000 in
theorem mixedRectangle_expansion (q : ℕ+) (I : Finset ℤ) (B : ℤ → ℂ) (r : ℝ) :
    mixedRectangle q I B r = ((q : ℕ) : ℂ)⁻¹ *
      ∑ z ∈ unitRange q,
        lineSum I B r (-coordinate z) * star (lineSum I B (-r) (coordinate z⁻¹)) := by
  unfold mixedRectangle
  simp only [coefficient_expansion, mul_sum, sum_mul]
  conv_lhs =>
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold lineSum
  rw [star_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro m _
  rw [star_mul', star_mul', star_logPhase, neg_neg, mul_neg (m : ℝ)]
  simp only [Complex.star_def, conj_phase]
  ring

end

end MaynardReduction.TripleSpectrum.Raised.Additive

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Finset Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Filter MeasureTheory

noncomputable section

def weightedTest (q : ℕ+) (Y : ℝ) (I : Finset ℤ) (B : ℤ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, star (B m) * B n *
    SpectralProbe.positiveKloostermanCoefficient q n m *
      (Tests.phi Y (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (q : ℝ)) : ℂ)

set_option maxHeartbeats 1400000 in
theorem weightedTest_fourier (q : ℕ+) {Y : ℝ} (hY : 0 < Y) (I : Finset ℤ)
    (B : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    weightedTest q Y I B =
      ∫ r : ℝ, Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y q) *
        mixedRectangle q I B (r / 2) := by
  let F (n m : ℤ) (r : ℝ) := star (B m) * B n *
    SpectralProbe.positiveKloostermanCoefficient q n m *
      (Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y q) *
        logPhase (r / 2) n * logPhase (r / 2) m)
  have hF (n m : ℤ) : Integrable (F n m) := (phi_fourier_integrable Y q n m).const_mul _
  calc
    _ = ∑ n ∈ I, ∑ m ∈ I, ∫ r : ℝ, F n m r := by
      apply sum_congr rfl
      intro n hnI
      apply sum_congr rfl
      intro m hmI
      dsimp only [F]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn n hnI
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hn m hmI
      rw [phi_fourier_separation hY hn' hm', integral_const_mul]
    _ = ∫ r : ℝ, ∑ n ∈ I, ∑ m ∈ I, F n m r := by
      rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hF n m))]
      apply sum_congr rfl
      intro n _
      exact (integral_finsetSum _ (fun m _ => hF n m)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun r => ?_
      simp only [mixedRectangle, mul_sum]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      dsimp only [F]
      ring

end

end MaynardReduction.TripleSpectrum.Raised.Additive

namespace MaynardReduction.TripleSpectrum.Raised.Additive

open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralProbe
open Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Finset MeasureTheory

noncomputable section

def active (q : ℕ+) (W Y : ℝ) : Finset ℕ+ :=
  positiveLevelRange ⌊(8 * Real.pi * Real.exp 10 * W * Y) / (q : ℝ)⌋₊

theorem active_eq (q : ℕ+) (W Y : ℝ) :
    (active q W Y).image (fun d : ℕ+ => (d : ℕ)) = divisorsAt q W Y := by
  ext d
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    exact mem_divisorsAt.mpr ⟨d.pos, (mem_positiveLevelRange_floor _ d).mp hd⟩
  · intro h
    obtain ⟨hd, hs⟩ := mem_divisorsAt.mp h
    exact mem_image.mpr ⟨⟨d, hd⟩, (mem_positiveLevelRange_floor _ (⟨d, hd⟩ : ℕ+)).mpr hs, rfl⟩

theorem physical_active {W Y : ℝ} (hW : 0 < W) (hY : 0 < Y) (q : ℕ+)
    {n m : ℤ} (hn : n ∈ positiveBox W) (hm : m ∈ positiveBox W) :
    physicalLevelMultipliers q (positiveBox_pos hW hn).ne' (positiveBox_pos hW hm).ne'
      (div_pos (Real.exp_pos (-10)) hY) ⊆ active q W Y := by
  intro d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast q.pos
  have ht := (mem_physicalLevelMultipliers_iff q d (positiveBox_pos hW hn)
    (positiveBox_pos hW hm) (div_pos (Real.exp_pos (-10)) hY)).mp hd
  have hs : Real.sqrt ((n : ℝ) * m) ≤ 2 * W := by
    have hn' := mem_positiveBox.mp hn
    have hm' := mem_positiveBox.mp hm
    have hsq : (n : ℝ) * m ≤ (2 * W)^2 := by
      rw [pow_two]
      exact mul_le_mul hn'.2 hm'.2 (hW.trans_le hm'.1).le (by positivity)
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  rw [Real.exp_neg, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at ht
  rw [active, mem_positiveLevelRange_floor, le_div_iff₀ hq']
  nlinarith only [ht, mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 4 * Real.pi * Real.exp 10 * Y by positivity)]

set_option maxHeartbeats 1100000 in
theorem physical_eq_tests {W Y : ℝ} (hW : 0 < W) (hY : 1 ≤ Y) (q : ℕ+)
    (B : ℤ → ℂ) (hn0 : ∀ n ∈ positiveBox W, n ≠ 0) :
    physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) q (positiveBox W) B B hn0 =
      ∑ d ∈ active q W Y, weightedTest (q * d) Y (positiveBox W) B := by
  let hY' := zero_lt_one.trans_le hY
  let hD := div_pos (Real.exp_pos (-10)) hY'
  have hs : ∀ x : ℝ, 0 < x → x < Real.exp (-10) / Y →
      (Tests.logTest Y hY).physical x = 0 := by
    intro x _ hx
    by_contra he
    have hlo := (logTest_physical_support _ hY' he).1
    apply hx.not_ge
    simpa only [mul_comm] using hlo
  have he (n m : positiveBox W) := full_multiplier_sum_eq_ordinary q
    (positiveBox_pos hW n.property) (positiveBox_pos hW m.property) hD
    (Tests.logTest Y hY).physical hs (active q W Y)
    (physical_active hW hY' q n.property m.property)
  unfold physicalBilinear
  simp_rw [← he]
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  unfold weightedTest
  rw [← sum_coe_sort (positiveBox W)]
  apply sum_congr rfl
  intro n _
  rw [← sum_coe_sort (positiveBox W)]
  apply sum_congr rfl
  intro m _
  rw [Tests.logTest_physical, IntervalMean.levelKloostermanCoefficient, levelKloostermanCoefficient_comm d q]
  simp only [SpectralProbe.levelKloostermanCoefficient, PNat.mul_coe, Nat.cast_mul]
  rw [mul_comm (d : ℝ) (q : ℝ)]
  ring

end

end MaynardReduction.TripleSpectrum.Raised.Additive

-- Abel bound and modular peak coordinates from RationalPhaseMass.
namespace MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass

open Finset MeasureTheory Filter
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

noncomputable section

private theorem phase_int_mul (n : ℤ) (α : ℝ) :
    phase ((n + 1 : ℤ) * α) = phase (n * α) * phase α := by
  push_cast
  rw [add_mul, one_mul, phase_add]

theorem norm_dirichlet_Icc_le_inv (a b : ℤ) (α : ℝ) (hα : δ α ≠ 0) :
    ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ 1 / (2 * δ α) := by
  by_cases hab : a ≤ b
  · set N : ℕ := (b - a + 1).toNat
    have hsum :
        ∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α) =
          ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α) := by
      refine Finset.sum_bij (fun n _ => (n - a).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have : a + ((n - a).toNat : ℤ) = n := by omega
        rw [this]
    rw [hsum]
    have htel :
        (phase α - 1) * ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α) =
          phase (((a + (N : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hstep : phase α * phase (((a + (m : ℤ) : ℤ) : ℝ) * α) =
            phase (((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
          rw [mul_comm, ← phase_add]
          congr 1
          push_cast
          ring
        calc
          phase (((a + (m : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) +
              (phase α - 1) * phase (((a + (m : ℤ) : ℤ) : ℝ) * α)
            = phase α * phase (((a + (m : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) := by ring
          _ = _ := by rw [hstep]
    have hδpos : 0 < δ α := lt_of_le_of_ne (δ_nonneg α) (Ne.symm hα)
    have hlow : 4 * δ α ≤ ‖phase α - 1‖ := phase_lower α
    have hlow_pos : 0 < ‖phase α - 1‖ := lt_of_lt_of_le (by positivity) hlow
    have htop : ‖(phase α - 1) * ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α)‖ ≤ 2 := by
      rw [htel]
      calc
        ‖phase (((a + (N : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α)‖
          ≤ ‖phase (((a + (N : ℤ) : ℤ) : ℝ) * α)‖ + ‖phase ((a : ℝ) * α)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_phase, norm_phase]
        _ = 2 := by norm_num
    rw [norm_mul] at htop
    have h1 : ‖∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α)‖ ≤ 2 / ‖phase α - 1‖ :=
      (le_div_iff₀' hlow_pos).mpr htop
    refine h1.trans ?_
    calc
      2 / ‖phase α - 1‖ ≤ 2 / (4 * δ α) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
      _ = 1 / (2 * δ α) := by ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    have hδpos : 0 ≤ δ α := δ_nonneg α
    positivity

end
end MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass
namespace MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass
open Finset MeasureTheory Filter
open MaynardReduction.TripleSpectrum.Raised
open MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate
noncomputable section
theorem norm_dirichlet_Icc_le_peak {L : ℝ} (hL : 1 ≤ L) (a b : ℤ) (α : ℝ)
    (hlen : ((Finset.Icc a b).card : ℝ) ≤ 3 * L) :
    ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ 6 * L / (1 + L * δ α) := by
  have hδ : 0 ≤ δ α := δ_nonneg α
  have hden : 0 < 1 + L * δ α := by positivity
  by_cases hsmall : L * δ α ≤ 1
  · have htriv : ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ ((Finset.Icc a b).card : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖
          ≤ ∑ n ∈ Finset.Icc a b, ‖phase ((n : ℝ) * α)‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by simp [norm_phase]
        _ = ((Finset.Icc a b).card : ℝ) := by simp
    refine (htriv.trans hlen).trans ?_
    rw [le_div_iff₀ hden]
    nlinarith
  · push Not at hsmall
    have hα : δ α ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsmall
      linarith
    refine (norm_dirichlet_Icc_le_inv a b α hα).trans ?_
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * δ α) hden]
    nlinarith

private theorem abel_Icc_norm_le {a b : ℤ} (hab : a ≤ b) (f g : ℤ → ℂ)
    {M : ℝ} (_hM : 0 ≤ M)
    (hS : ∀ k : ℤ, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, g n‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc a b, f n * g n‖ ≤
      (‖f b‖ + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖) * M := by
  set S : ℤ → ℂ := fun k => ∑ n ∈ Finset.Icc a k, g n
  have hstep (k : ℤ) (hk : a < k) : g k = S k - S (k - 1) := by
    dsimp only [S]
    have hsplit : Finset.Icc a k = insert k (Finset.Icc a (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Icc a (k - 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    ring
  have hid :
      ∑ n ∈ Finset.Icc a b, f n * g n =
        f b * S b - ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n := by
    set N : ℕ := (b - a).toNat
    have hb_eq : b = a + (N : ℤ) := by omega
    rw [hb_eq]
    clear hb_eq hab hS
    induction N with
    | zero =>
      simp [S]
    | succ m ih =>
      have hIcc_succ : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hIco_succ : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot1 : a + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hnot2 : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by
        simp only [Finset.mem_Ico]; omega
      rw [hIcc_succ, Finset.sum_insert hnot1, ih, hIco_succ, Finset.sum_insert hnot2]
      have hgm := hstep (a + ((m + 1 : ℕ) : ℤ)) (by omega)
      have hsub : a + ((m + 1 : ℕ) : ℤ) - 1 = a + (m : ℤ) := by omega
      have hadd : a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) := by omega
      rw [hsub] at hgm
      rw [hgm, hadd]
      ring
  rw [hid]
  calc
    ‖f b * S b - ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n‖
      ≤ ‖f b * S b‖ + ‖∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) * S n‖ := norm_sub_le _ _
    _ ≤ ‖f b‖ * ‖S b‖ + ∑ n ∈ Finset.Ico a b, ‖(f (n + 1) - f n) * S n‖ := by
        rw [norm_mul]
        exact add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ ‖f b‖ * M + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖ * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hS b hab le_rfl) (norm_nonneg _)) ?_
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS n hn.1 hn.2.le) (norm_nonneg _)
    _ = (‖f b‖ + ∑ n ∈ Finset.Ico a b, ‖f (n + 1) - f n‖) * M := by
        rw [← Finset.sum_mul, add_mul]

theorem norm_lineSum_phase_le {L : ℝ} (hL : 1 ≤ L) (θ r b : ℝ) :
    ‖lineSum (positiveBox L) (fun n => phase ((n : ℝ) * θ)) r b‖ ≤
      12 * (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
  unfold lineSum
  have heq :
      ∑ n ∈ positiveBox L, phase ((n : ℝ) * θ) * logPhase r n * phase ((n : ℝ) * b) =
        ∑ n ∈ positiveBox L, logPhase r n * phase ((n : ℝ) * (θ + b)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_add, phase_add]
    ring
  rw [heq]
  set A : ℤ := ⌈L⌉
  set B : ℤ := ⌊2 * L⌋
  change ‖∑ n ∈ Finset.Icc A B, logPhase r n * phase ((n : ℝ) * (θ + b))‖ ≤ _
  by_cases hAB : A ≤ B
  · have hA_ge : L ≤ (A : ℝ) := Int.le_ceil L
    have hB_le : (B : ℝ) ≤ 2 * L := Int.floor_le (2 * L)
    have hM_nonneg : 0 ≤ 6 * L / (1 + L * δ (θ + b)) := by
      have := δ_nonneg (θ + b)
      positivity
    have hS : ∀ k : ℤ, A ≤ k → k ≤ B →
        ‖∑ n ∈ Finset.Icc A k, phase ((n : ℝ) * (θ + b))‖ ≤ 6 * L / (1 + L * δ (θ + b)) := by
      intro k hkA hkB
      apply norm_dirichlet_Icc_le_peak hL A k (θ + b)
      have hcard : ((Finset.Icc A k).card : ℝ) = (k : ℝ) - (A : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnonneg : (0 : ℤ) ≤ k + 1 - A := by omega
        have hcast : (((k + 1 - A).toNat : ℤ) : ℝ) = ((k + 1 - A : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        simpa [Nat.cast_add, Int.cast_add, Int.cast_sub] using
          (show (((k + 1 - A).toNat : ℕ) : ℝ) = (k : ℝ) - (A : ℝ) + 1 by
            have := hcast
            push_cast at this ⊢
            linarith)
      rw [hcard]
      have hk_le : (k : ℝ) ≤ 2 * L := (Int.cast_le.mpr hkB).trans hB_le
      linarith
    have habel := abel_Icc_norm_le hAB (fun n => logPhase r n) (fun n => phase ((n : ℝ) * (θ + b)))
      hM_nonneg hS
    have hfb : ‖logPhase r B‖ = 1 := logPhase_norm r B
    have hvar : ∑ n ∈ Finset.Ico A B, ‖logPhase r ((n + 1 : ℤ) : ℝ) - logPhase r (n : ℝ)‖ ≤ |r| := by
      have hterm : ∀ n ∈ Finset.Ico A B,
          ‖logPhase r ((n + 1 : ℤ) : ℝ) - logPhase r (n : ℝ)‖ ≤
            |r| * (Real.log ((n + 1 : ℤ) : ℝ) - Real.log (n : ℝ)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) :=
          lt_of_lt_of_le (by positivity) (hA_ge.trans (Int.cast_le.mpr hn.1))
        exact norm_logPhase_sub_le r hn_pos (by push_cast; linarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have htel : ∑ n ∈ Finset.Ico A B, (Real.log ((n + 1 : ℤ) : ℝ) - Real.log (n : ℝ)) =
          Real.log (B : ℝ) - Real.log (A : ℝ) := by
        set N : ℕ := (B - A).toNat
        have hBA : B = A + (N : ℤ) := by omega
        rw [hBA]
        clear hBA hterm hS habel hfb hB_le hAB
        induction N with
        | zero => simp
        | succ m ih =>
          have hIco_succ : Finset.Ico A (A + ((m + 1 : ℕ) : ℤ)) =
              insert (A + (m : ℤ)) (Finset.Ico A (A + (m : ℤ))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : A + (m : ℤ) ∉ Finset.Ico A (A + (m : ℤ)) := by
            simp only [Finset.mem_Ico]; omega
          rw [hIco_succ, Finset.sum_insert hnot, ih]
          have hadd : (A + (m : ℤ) + 1 : ℤ) = A + ((m + 1 : ℕ) : ℤ) := by omega
          rw [hadd]
          ring
      rw [htel]
      have hlog_le : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 1 := by
        have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) (hA_ge.trans (Int.cast_le.mpr hAB))
        have hA_pos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (by positivity) hA_ge
        rw [← Real.log_div hB_pos.ne' hA_pos.ne']
        have hdiv : (B : ℝ) / (A : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hA_pos]
          linarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        exact (Real.log_le_log (div_pos hB_pos hA_pos) hdiv).trans hlog2
      calc
        |r| * (Real.log (B : ℝ) - Real.log (A : ℝ)) ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left hlog_le (abs_nonneg r)
        _ = |r| := mul_one _
    refine habel.trans ?_
    rw [hfb]
    have hcomb : (1 + ∑ n ∈ Finset.Ico A B, ‖logPhase r ↑(n + 1) - logPhase r ↑n‖) ≤ 1 + |r| := by
      linarith
    calc
      (1 + ∑ n ∈ Finset.Ico A B, ‖logPhase r ↑(n + 1) - logPhase r ↑n‖) *
          (6 * L / (1 + L * δ (θ + b)))
        ≤ (1 + |r|) * (6 * L / (1 + L * δ (θ + b))) :=
          mul_le_mul_of_nonneg_right hcomb hM_nonneg
      _ ≤ 12 * (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
          have h1 : (0 : ℝ) ≤ (1 + |r|) * (L / (1 + L * δ (θ + b))) := by
            have := δ_nonneg (θ + b)
            positivity
          calc
            (1 + |r|) * (6 * L / (1 + L * δ (θ + b)))
              = 6 * ((1 + |r|) * (L / (1 + L * δ (θ + b)))) := by ring
            _ ≤ 12 * ((1 + |r|) * (L / (1 + L * δ (θ + b)))) := by linarith
            _ = _ := by ring
  · rw [Finset.Icc_eq_empty hAB, Finset.sum_empty, norm_zero]
    have := δ_nonneg (θ + b)
    positivity

theorem peak_shift_le {L W : ℝ} (hL : 0 < L) (hW : 0 ≤ W) (α w : ℝ) (hw : |w| ≤ W / L) :
    L / (1 + L * δ (α - w)) ≤ (1 + W) * (L / (1 + L * δ α)) := by
  have h1 : δ α ≤ δ (α - w) + W / L := by
    have ha : α = (α - w) + w := by ring
    calc
      δ α = δ ((α - w) + w) := by rw [← ha]
      _ ≤ δ (α - w) + δ w := δ_add_le _ _
      _ ≤ δ (α - w) + |w| := add_le_add le_rfl (δ_le_abs w)
      _ ≤ δ (α - w) + W / L := add_le_add le_rfl hw
  have h2 : 1 + L * δ α ≤ (1 + W) * (1 + L * δ (α - w)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hL.le
    rw [mul_add, mul_div_cancel₀ _ hL.ne'] at hmul
    have hδ' : 0 ≤ L * δ (α - w) := mul_nonneg hL.le (δ_nonneg _)
    nlinarith
  have hd1 : 0 < 1 + L * δ (α - w) := by have := δ_nonneg (α - w); positivity
  have hd2 : 0 < 1 + L * δ α := by have := δ_nonneg α; positivity
  rw [mul_div_assoc', div_le_div_iff₀ hd1 hd2]
  nlinarith

def phaseUnitSum (q : ℕ) (L Y θ : ℝ) : ℝ :=
  ∑ d ∈ divisorsAt q L Y,
    (1 / ((q * d : ℕ) : ℝ)) *
      ∑ z ∈ unitRange (q * d),
        (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))

theorem phaseUnitSum_nonneg (q : ℕ) {L : ℝ} (hL : 0 ≤ L) (Y θ : ℝ) :
    0 ≤ phaseUnitSum q L Y θ := by
  unfold phaseUnitSum
  refine Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_
  · have := δ_nonneg (θ + coordinate z); positivity
  · have := δ_nonneg (θ - coordinate z⁻¹); positivity

namespace PhaseFamily

def uVal {c : ℕ} (z : (ZMod c)ˣ) : ℕ := (z : ZMod c).val

def uInvVal {c : ℕ} (z : (ZMod c)ˣ) : ℕ := ((z⁻¹ : (ZMod c)ˣ) : ZMod c).val

def peakU (f q₁ c' μ zVal : ℕ) : ℤ :=
  ((c' * μ + q₁ * zVal : ℕ) : ℤ) -
    round (((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) * ((f * c' * q₁ : ℕ) : ℤ)

def peakV (f q₁ c' μ zInvVal : ℕ) : ℤ :=
  ((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) -
    round ((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
      ((f * c' * q₁ : ℕ) : ℤ)

def peakM1 (f q₁ c' μ zVal : ℕ) : ℤ :=
  round (((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))

def peakM2 (f q₁ c' μ zInvVal : ℕ) : ℤ :=
  round ((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))

theorem peakM1_mem {f q₁ c' μ zVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (hμ : μ < f * q₁) (hz : zVal < f * c') :
    peakM1 f q₁ c' μ zVal ∈ Finset.Icc (0 : ℤ) 2 := by
  unfold peakM1
  set r : ℝ := ((c' * μ + q₁ * zVal : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hx0 : 0 ≤ r := by positivity
  have hx2 : r < 2 := by
    dsimp only [r]
    rw [div_lt_iff₀ hDpos]
    have h1 : c' * μ < c' * (f * q₁) := Nat.mul_lt_mul_of_pos_left hμ hc'
    have h2 : q₁ * zVal < q₁ * (f * c') := Nat.mul_lt_mul_of_pos_left hz hq₁
    have hsum : c' * μ + q₁ * zVal < 2 * (f * c' * q₁) := by
      have : c' * (f * q₁) + q₁ * (f * c') = 2 * (f * c' * q₁) := by ring
      omega
    exact_mod_cast hsum
  have hr := abs_le.mp (abs_sub_round r)
  rw [Finset.mem_Icc]
  constructor
  · have hgt : (-1 : ℝ) < (round r : ℝ) := by linarith
    have : (-1 : ℤ) < round r := by exact_mod_cast hgt
    omega
  · have hlt : (round r : ℝ) < (3 : ℝ) := by linarith
    have : round r < (3 : ℤ) := by exact_mod_cast hlt
    omega

theorem peakU_abs_le {f q₁ c' μ zVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c') :
    |(peakU f q₁ c' μ zVal : ℝ)| ≤ ((f * c' * q₁ : ℕ) : ℝ) / 2 := by
  unfold peakU
  set D : ℝ := ((f * c' * q₁ : ℕ) : ℝ)
  set x : ℝ := ((c' * μ + q₁ * zVal : ℕ) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hr := abs_sub_round (x / D)
  have hcast : (((((c' * μ + q₁ * zVal : ℕ) : ℤ) -
      round (x / D) * ((f * c' * q₁ : ℕ) : ℤ)) : ℤ) : ℝ) = (x / D - round (x / D)) * D := by
    dsimp only [x, D]
    push_cast
    field_simp
  rw [hcast, abs_mul, abs_of_pos hDpos]
  nlinarith

theorem peakV_abs_le {f q₁ c' μ zInvVal : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c') :
    |(peakV f q₁ c' μ zInvVal : ℝ)| ≤ ((f * c' * q₁ : ℕ) : ℝ) / 2 := by
  unfold peakV
  set D : ℝ := ((f * c' * q₁ : ℕ) : ℝ)
  set x : ℝ := (((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hr := abs_sub_round (x / D)
  have hcast : (((((c' * μ : ℤ) - (q₁ * zInvVal : ℤ)) -
      round (x / D) * ((f * c' * q₁ : ℕ) : ℤ)) : ℤ) : ℝ) = (x / D - round (x / D)) * D := by
    dsimp only [x, D]
    push_cast
    field_simp
  rw [hcast, abs_mul, abs_of_pos hDpos]
  nlinarith

theorem delta_add_eq_peakU {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    δ ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ) + coordinate z) =
      |(peakU f q₁ c' μ (uVal z) : ℝ)| / ((f * c' * q₁ : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hfrac : (μ : ℝ) / ((f * q₁ : ℕ) : ℝ) + coordinate z =
      ((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    unfold coordinate uVal
    push_cast
    have hf0 : (f : ℝ) ≠ 0 := by positivity
    have hq0 : (q₁ : ℝ) ≠ 0 := by positivity
    have hc0 : (c' : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfrac, δ, peakU]
  have hsub : ((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) -
      (round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) : ℝ) =
      ((((c' * μ + q₁ * uVal z : ℕ) : ℤ) -
        round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
          ((f * c' * q₁ : ℕ) : ℤ) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos hDpos]

theorem delta_sub_eq_peakV {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    δ ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ) - coordinate z⁻¹) =
      |(peakV f q₁ c' μ (uInvVal z) : ℝ)| / ((f * c' * q₁ : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < ((f * c' * q₁ : ℕ) : ℝ) := by positivity
  have hfrac : (μ : ℝ) / ((f * q₁ : ℕ) : ℝ) - coordinate z⁻¹ =
      ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    unfold coordinate uInvVal
    push_cast
    have hf0 : (f : ℝ) ≠ 0 := by positivity
    have hq0 : (q₁ : ℝ) ≠ 0 := by positivity
    have hc0 : (c' : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfrac, δ, peakV]
  have hsub : ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) -
      (round (((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) : ℝ) =
      ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) -
        round (((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ)) *
          ((f * c' * q₁ : ℕ) : ℤ) : ℤ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos hDpos]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]

theorem q1_dvd_peakU_sub_peakV (f q₁ c' μ zVal zInvVal : ℕ) :
    (q₁ : ℤ) ∣ (peakU f q₁ c' μ zVal - peakV f q₁ c' μ zInvVal) := by
  unfold peakU peakV
  refine ⟨(zVal : ℤ) + (zInvVal : ℤ) -
    (peakM1 f q₁ c' μ zVal - peakM2 f q₁ c' μ zInvVal) * ((f * c' : ℕ) : ℤ), ?_⟩
  unfold peakM1 peakM2
  push_cast
  ring

theorem c'_dvd_peakU_mul_peakV_add_sq {f q₁ c' μ : ℕ} (hf : 0 < f) (hc' : 0 < c')
    (z : (ZMod (f * c'))ˣ) :
    (c' : ℤ) ∣ (peakU f q₁ c' μ (uVal z) * peakV f q₁ c' μ (uInvVal z) + ((q₁ : ℤ) ^ 2)) := by
  have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc').ne'⟩
  have hinv_zmod : ((uVal z : ℕ) : ZMod (f * c')) * ((uInvVal z : ℕ) : ZMod (f * c')) = 1 := by
    unfold uVal uInvVal
    simp only [ZMod.natCast_zmod_val]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc'_dvd_z : (c' : ℤ) ∣ ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) := by
    have hz : ((((uVal z : ℤ) * (uInvVal z : ℤ) - 1 : ℤ)) : ZMod (f * c')) = 0 := by
      push_cast
      rw [hinv_zmod, sub_self]
    have hdvd : ((f * c' : ℕ) : ℤ) ∣ ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact (dvd_mul_left (c' : ℤ) (f : ℤ)).trans (by simpa [Nat.cast_mul] using hdvd)
  obtain ⟨k, hk⟩ := hc'_dvd_z
  unfold peakU peakV
  set m₁ := round (((c' * μ + q₁ * uVal z : ℕ) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))
  set m₂ := round ((((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) : ℝ) / ((f * c' * q₁ : ℕ) : ℝ))
  set a₁ : ℤ := (μ : ℤ) - m₁ * (f : ℤ) * (q₁ : ℤ)
  set a₂ : ℤ := (μ : ℤ) - m₂ * (f : ℤ) * (q₁ : ℤ)
  have hu : ((c' * μ + q₁ * uVal z : ℕ) : ℤ) - m₁ * ((f * c' * q₁ : ℕ) : ℤ) =
      (q₁ : ℤ) * (uVal z : ℤ) + (c' : ℤ) * a₁ := by
    dsimp only [a₁]; push_cast; ring
  have hv : ((c' * μ : ℤ) - (q₁ * uInvVal z : ℤ)) - m₂ * ((f * c' * q₁ : ℕ) : ℤ) =
      -(q₁ : ℤ) * (uInvVal z : ℤ) + (c' : ℤ) * a₂ := by
    dsimp only [a₂]; push_cast; ring
  rw [hu, hv]
  have hprod :
      ((q₁ : ℤ) * (uVal z : ℤ) + (c' : ℤ) * a₁) *
        (-(q₁ : ℤ) * (uInvVal z : ℤ) + (c' : ℤ) * a₂) + (q₁ : ℤ) ^ 2 =
      -(q₁ : ℤ) ^ 2 * ((uVal z : ℤ) * (uInvVal z : ℤ) - 1) +
        (c' : ℤ) * ((q₁ : ℤ) * (uVal z : ℤ) * a₂ -
          (q₁ : ℤ) * (uInvVal z : ℤ) * a₁ + (c' : ℤ) * a₁ * a₂) := by ring
  rw [hprod, hk]
  exact ⟨-(q₁ : ℤ) ^ 2 * k + ((q₁ : ℤ) * (uVal z : ℤ) * a₂ -
    (q₁ : ℤ) * (uInvVal z : ℤ) * a₁ + (c' : ℤ) * a₁ * a₂), by ring⟩

theorem z_eq_of_peakU_eq {f q₁ c' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hc' : 0 < c')
    (z₁ z₂ : (ZMod (f * c'))ˣ)
    (hu : peakU f q₁ c' μ (uVal z₁) = peakU f q₁ c' μ (uVal z₂))
    (hm : peakM1 f q₁ c' μ (uVal z₁) = peakM1 f q₁ c' μ (uVal z₂)) :
    z₁ = z₂ := by
  have : NeZero (f * c') := ⟨(Nat.mul_pos hf hc').ne'⟩
  unfold peakU at hu
  change (((c' * μ + q₁ * uVal z₁ : ℕ) : ℤ) -
      peakM1 f q₁ c' μ (uVal z₁) * ((f * c' * q₁ : ℕ) : ℤ)) =
    (((c' * μ + q₁ * uVal z₂ : ℕ) : ℤ) -
      peakM1 f q₁ c' μ (uVal z₂) * ((f * c' * q₁ : ℕ) : ℤ)) at hu
  rw [hm] at hu
  have hqZ : (q₁ : ℤ) ≠ 0 := by omega
  have hvalZ : (uVal z₁ : ℤ) = (uVal z₂ : ℤ) := by
    have : (q₁ : ℤ) * (uVal z₁ : ℤ) = (q₁ : ℤ) * (uVal z₂ : ℤ) := by
      push_cast at hu
      linarith
    exact mul_left_cancel₀ hqZ this
  have hval : uVal z₁ = uVal z₂ := by exact_mod_cast hvalZ
  ext
  exact (ZMod.val_injective (f * c')) hval

end PhaseFamily

end

end MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass

-- The twisted first-column trace from SingleLevelKloosterman.
namespace MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman

open Finset MeasureTheory Set Filter
open MaynardReduction.TripleSpectrum.Raised MaynardReduction.TripleSpectrum.Raised.Additive
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass
open MaynardReduction.TripleSpectrum.Raised.RationalPhaseMass.PhaseFamily

open scoped Topology ComplexConjugate SchwartzMap FourierTransform ContDiff

noncomputable section

theorem natCarrier_frequencyWindow_eq_positiveBox {L : ℝ} (hL : 1 ≤ L) :
    natCarrier (DIMellin.frequencyWindow L) = positiveBox L := by
  have hL0 : 0 ≤ L := by linarith
  ext n
  constructor
  · intro hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hb := frequencyWindow_bounds hL0 hm
    exact mem_positiveBox.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · intro hn
    have hb := mem_positiveBox.mp hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := hL.trans hb.1
    have hn_pos : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    refine Finset.mem_image.mpr ⟨n.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    change n.toNat ∈ (Finset.Icc 1 ⌊2 * L⌋₊).filter (fun m : ℕ => L ≤ (m : ℝ))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by rw [hcast]; exact hb.1⟩
    exact Nat.le_floor (by rw [hcast]; exact hb.2)

private theorem geometricMellinPhase_mul_logPhase {n : ℤ} (hn : 0 < n) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (τ r : ℝ) :
    geometricMellinPhase τ ((n : ℝ) / L₀) * IntervalMean.logPhase r n =
      geometricMellinPhase (-τ) L₀ * IntervalMean.logPhase (r + 2 * Real.pi * τ) n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold geometricMellinPhase IntervalMean.logPhase unitPhase
  rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hnR.ne' hL₀.ne']
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1200000 in

theorem surfaceMass_phase_logTwist_le_unitSum
    {L Y W L₀ : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hL₀ : 0 < L₀)
    (q : ℕ+) (θ w τ : ℝ) (hw : |w| ≤ W / L) :
    IntervalMean.surfaceMass q.pos Y (natCarrier (DIMellin.frequencyWindow L))
      (fun n => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀))
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
    16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
      (1 + L / (q : ℕ)) * (3 * L) +
      144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
        phaseUnitSum q L Y θ) := by
  have hLpos : 0 < L := by linarith
  have hbox_eq : natCarrier (DIMellin.frequencyWindow L) = positiveBox L :=
    natCarrier_frequencyWindow_eq_positiveBox hL
  let a : ℤ → ℂ := fun n => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀)
  have hn_pos : ∀ n ∈ positiveBox L, 0 < n := fun n hn => by
    have h1 := (mem_positiveBox.mp hn).1
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hLpos h1
    exact_mod_cast this
  have hn_len : ∀ n ∈ positiveBox L, (n.natAbs : ℝ) ≤ 2 * L := fun n hn => by
    have h1 := mem_positiveBox.mp hn
    have hpos : 0 ≤ n := (hn_pos n hn).le
    have habs : (n.natAbs : ℝ) = (n : ℝ) := by
      have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos
      simpa using congrArg (Int.cast (R := ℝ)) this
    rw [habs]; exact h1.2

  have hsm_eq :
      IntervalMean.surfaceMass q.pos Y (natCarrier (DIMellin.frequencyWindow L)) a
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) =
      IntervalMean.surfaceMass q.pos Y (positiveBox L) a (fun n hn => (hn_pos n hn).ne') := by
    have haux : ∀ (S₁ S₂ : Finset ℤ) (_ : S₁ = S₂)
        (h1 : ∀ n ∈ S₁, n ≠ 0) (h2 : ∀ n ∈ S₂, n ≠ 0),
        IntervalMean.surfaceMass q.pos Y S₁ a h1 = IntervalMean.surfaceMass q.pos Y S₂ a h2 := by
      rintro _ _ rfl _ _; rfl
    exact haux _ _ hbox_eq _ _
  rw [show (fun n : ℤ => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀)) = a from rfl,
    hsm_eq]
  have hfixed := fixed_mass_le_physical hLpos hY q (positiveBox L) a hn_pos hn_len
  have hcoeff : coefficientMass (positiveBox L) a ≤ 3 * L := by
    unfold coefficientMass
    have hnorm : ∀ n ∈ positiveBox L, ‖a n‖ ^ 2 = 1 := fun n _ => by
      dsimp only [a]
      rw [norm_mul, norm_phase, geometricMellinPhase_norm, mul_one, one_pow]
    rw [Finset.sum_congr rfl hnorm, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold positiveBox
    by_cases hAB : ⌈L⌉ ≤ ⌊2 * L⌋
    · rw [Int.card_Icc]
      have hnonneg : (0 : ℤ) ≤ ⌊2 * L⌋ + 1 - ⌈L⌉ := by omega
      have hcast : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = (⌊2 * L⌋ : ℝ) - (⌈L⌉ : ℝ) + 1 := by
        have h1 : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℤ) : ℝ) = ((⌊2 * L⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        push_cast at h1 ⊢; linarith
      rw [hcast]
      linarith [Int.le_ceil L, Int.floor_le (2 * L)]
    · rw [Finset.Icc_eq_empty hAB, Finset.card_empty, Nat.cast_zero]; positivity
  refine hfixed.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)]
    gcongr
  · let B : ℤ → ℂ := fun n => conj (a n)
    have hB_eq : ∀ n ∈ positiveBox L, B n =
        Additive.phase ((n : ℝ) * -(θ - w)) * geometricMellinPhase (-τ) ((n : ℝ) / L₀) := by
      intro n _
      dsimp only [B, a]
      rw [map_mul, conj_phase]
      have hgm : conj (geometricMellinPhase τ ((n : ℝ) / L₀)) =
          geometricMellinPhase (-τ) ((n : ℝ) / L₀) := by
        unfold geometricMellinPhase
        rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      rw [hgm]
      congr 1; ring
    have hline_B : ∀ (r b : ℝ),
        ‖lineSum (positiveBox L) B r b‖ ≤
          12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ - b))) := by
      intro r b
      have hsum_eq : lineSum (positiveBox L) B r b =
          geometricMellinPhase τ L₀ *
            lineSum (positiveBox L) (fun n => Additive.phase ((n : ℝ) * -(θ - w)))
              (r + 2 * Real.pi * (-τ)) b := by
        unfold lineSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hB_eq n hn]
        have htw := geometricMellinPhase_mul_logPhase (hn_pos n hn) hL₀ (-τ) r
        rw [neg_neg] at htw
        calc
          Additive.phase ((n : ℝ) * -(θ - w)) * geometricMellinPhase (-τ) ((n : ℝ) / L₀) *
              IntervalMean.logPhase r n * Additive.phase ((n : ℝ) * b)
            = Additive.phase ((n : ℝ) * -(θ - w)) *
                (geometricMellinPhase (-τ) ((n : ℝ) / L₀) * IntervalMean.logPhase r n) *
                Additive.phase ((n : ℝ) * b) := by ring
          _ = Additive.phase ((n : ℝ) * -(θ - w)) *
                (geometricMellinPhase τ L₀ * IntervalMean.logPhase (r + 2 * Real.pi * (-τ)) n) *
                Additive.phase ((n : ℝ) * b) := by rw [htw]
          _ = _ := by ring
      rw [hsum_eq, norm_mul, geometricMellinPhase_norm, one_mul]
      have h1 := norm_lineSum_phase_le hL (-(θ - w)) (r + 2 * Real.pi * (-τ)) b
      have hδ : δ (-(θ - w) + b) = δ ((θ - b) - w) := by
        rw [show -(θ - w) + b = -((θ - b) - w) by ring, δ_neg]
      rw [hδ] at h1
      have hp := peak_shift_le hLpos hW (θ - b) w hw
      have hr : 1 + |r + 2 * Real.pi * (-τ)| ≤ (1 + |r|) * (1 + 4 * Real.pi * |τ|) := by
        have htri : |r + 2 * Real.pi * (-τ)| ≤ |r| + 2 * Real.pi * |τ| := by
          calc
            |r + 2 * Real.pi * (-τ)| ≤ |r| + |2 * Real.pi * (-τ)| := abs_add_le _ _
            _ = |r| + 2 * Real.pi * |τ| := by
                rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have hprod_nn : 0 ≤ |r| * (4 * Real.pi * |τ|) := by positivity
        have h24 : 2 * Real.pi * |τ| ≤ 4 * Real.pi * |τ| := by
          have : 0 ≤ Real.pi * |τ| := by positivity
          linarith
        linarith
      refine h1.trans ?_
      have hδnn := δ_nonneg ((θ - b) - w)
      calc
        12 * (1 + |r + 2 * Real.pi * (-τ)|) * (L / (1 + L * δ ((θ - b) - w)))
          ≤ 12 * ((1 + |r|) * (1 + 4 * Real.pi * |τ|)) *
              ((1 + W) * (L / (1 + L * δ (θ - b)))) :=
            mul_le_mul (by gcongr) hp (by positivity) (by positivity)
        _ = _ := by ring
    rw [physical_eq_tests hLpos hY q B (fun n hn => (hn_pos n hn).ne')]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ active q L Y,
        ‖weightedTest (q * d) Y (positiveBox L) B‖ ≤
          144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
            ((1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
              ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹)))) := by
      intro d _
      rw [weightedTest_fourier (q * d) (zero_lt_one.trans_le hY) (positiveBox L) B hn_pos]
      set C_d : ℝ := (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
        ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
          (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))
      have hCd_nn : 0 ≤ C_d := by
        dsimp only [C_d]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_)
        · have := δ_nonneg (θ + coordinate z); positivity
        · have := δ_nonneg (θ - coordinate z⁻¹); positivity
      have hpt : ∀ r : ℝ,
          ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ ≤
          (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r := by
        intro r
        rw [norm_mul, norm_mul, unitPhase_norm, mul_one, mixedRectangle_expansion,
          norm_mul, norm_inv, Complex.norm_natCast]
        have hr1 : 1 + |r / 2| ≤ 1 + |r| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg r]
        have hr2 : 1 + |-(r / 2)| ≤ 1 + |r| := by rw [abs_neg]; exact hr1
        have hsum_z :
            ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
              lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖ ≤
            144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
              ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, norm_star]
          have h1 := hline_B (r / 2) (-coordinate z)
          rw [sub_neg_eq_add] at h1
          have h2 := hline_B (-(r / 2)) (coordinate z⁻¹)
          have h1' : ‖lineSum (positiveBox L) B (r / 2) (-coordinate z)‖ ≤
              12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ + coordinate z))) := by
            have := δ_nonneg (θ + coordinate z)
            exact h1.trans (by gcongr)
          have h2' : ‖lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹)‖ ≤
              12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
            have := δ_nonneg (θ - coordinate z⁻¹)
            exact h2.trans (by gcongr)
          have := δ_nonneg (θ + coordinate z)
          exact (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hpow6 : (1 + |r|) ^ 2 ≤ (1 + |r|) ^ 6 :=
          pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by decide)
        have hqd_cast : (((q * d : ℕ+) : ℕ) : ℝ) = (((q : ℕ) * (d : ℕ) : ℕ) : ℝ) := by simp
        rw [hqd_cast]
        calc
          ‖Tests.densityFourierDensity r‖ *
              ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                  lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                    star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖)
            ≤ ‖Tests.densityFourierDensity r‖ *
                ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                  (144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
                    ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                      (L / (1 + L * δ (θ + coordinate z))) *
                        (L / (1 + L * δ (θ - coordinate z⁻¹))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_z (by positivity))
                (norm_nonneg _)
          _ = (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) *
                ((1 + |r|) ^ 2 * ‖Tests.densityFourierDensity r‖) := by
              dsimp only [C_d]; ring
          _ ≤ (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r := by
              unfold density6; gcongr
      have hint_rhs : Integrable (fun r : ℝ =>
          (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r) :=
        density6_integrable.const_mul _
      calc
        ‖∫ r : ℝ, Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖
          ≤ ∫ r : ℝ, ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
              mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r : ℝ, (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              hint_rhs (Eventually.of_forall hpt)
        _ = (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6Cost := by
            rw [integral_const_mul, density6Cost]
        _ = 144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hmap :
        (∑ d ∈ active q L Y,
          (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
            ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
              (L / (1 + L * δ (θ + coordinate z))) *
                (L / (1 + L * δ (θ - coordinate z⁻¹)))) =
        phaseUnitSum q L Y θ := by
      unfold phaseUnitSum
      rw [← active_eq q L Y, Finset.sum_image]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d₁ _ d₂ _ h; exact Subtype.ext h
    rw [hmap]

end

end MaynardReduction.TripleSpectrum.Raised.SingleLevelKloosterman
