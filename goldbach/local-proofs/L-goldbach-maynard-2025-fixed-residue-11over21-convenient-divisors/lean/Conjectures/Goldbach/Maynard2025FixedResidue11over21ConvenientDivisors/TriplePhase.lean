import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleTrunc

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TripleSmoothMainPart1.lean, Apache-2.0. Identify the natural
inverse kernel with the Poisson character and retain the exact signed
off-diagonal. All reciprocal variables use the private natural inverse.
-/
namespace MaynardReduction.TripleSmooth

open Finset MeasureTheory Filter MaynardReduction.TripleDispersion
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.PairPrimeMoment Erdos287.DICutoff
open scoped BigOperators FourierTransform Classical

noncomputable section

lemma naturalInverse_eq (q a : ℕ) [NeZero q] :
    FactorRow.diNaturalInv q a = ((a : ZMod q)⁻¹).val := by
  simp only [FactorRow.diNaturalInv, dite_eq_right (NeZero.ne q)]

lemma naturalPhase_eq (u q : ℕ) (h : ℤ) :
    FactorRow.diNaturalPhase u q h =
      SwitchSqrt.eC ((h : ℝ) * (FactorRow.diNaturalInv q u : ℝ) / (q : ℝ)) := rfl

private lemma continuous_sum_finset' {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfn : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hat
    rw [hfn]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset' {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → E) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn]
    exact (hf k (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

set_option maxHeartbeats 400000 in
private lemma intervalIntegral_sum_finset' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (a b : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn, sum_insert hkt,
      intervalIntegral.integral_add (hf k (mem_insert_self _ _))
        (intervalIntegrable_sum_finset' t a b f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

private lemma integrable_sum_finset' {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn]
    exact (hf k (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

set_option maxHeartbeats 400000 in
private lemma integral_sum_finset' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn, sum_insert hkt,
      integral_add (hf k (mem_insert_self _ _))
        (integrable_sum_finset' t f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma one_le_prod4 {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    1 ≤ a * b * c * d :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd

lemma one_le_prod5 {a b c d e : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    1 ≤ a * b * c * d * e :=
  one_le_mul_of_one_le_of_one_le (one_le_prod4 ha hb hc hd) he

lemma one_le_prod6 {a b c d e f : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 1 ≤ f) : 1 ≤ a * b * c * d * e * f :=
  one_le_mul_of_one_le_of_one_le (one_le_prod5 ha hb hc hd he) hf

private lemma eC_int_eq_one (k : ℤ) : SwitchSqrt.eC (k : ℝ) = 1 := by
  unfold SwitchSqrt.eC
  have harg : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma eC_div_eq_of_zmod_eq {q : ℕ} (hq : 1 ≤ q) {x y : ℤ}
    (h : (x : ZMod q) = (y : ZMod q)) :
    SwitchSqrt.eC ((x : ℝ) / (q : ℝ)) = SwitchSqrt.eC ((y : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdvd : (q : ℤ) ∣ (y - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y q).mp h
  obtain ⟨t, ht⟩ := hdvd
  have hdiv : (y : ℝ) / (q : ℝ) = (x : ℝ) / (q : ℝ) + (t : ℝ) := by
    have hR : (y : ℝ) - (x : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    field_simp [hqpos.ne']; linarith only [hR]
  rw [hdiv, SwitchSqrt.eC_add, eC_int_eq_one, mul_one]

private lemma conj_eC (t : ℝ) : starRingEnd ℂ (SwitchSqrt.eC t) = SwitchSqrt.eC (-t) := by
  unfold SwitchSqrt.eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma conj_bumpHat (ξ : ℝ) :
    starRingEnd ℂ (SwitchSqrt.bumpHat ξ) = SwitchSqrt.bumpHat (-ξ) := by
  unfold SwitchSqrt.bumpHat
  rw [SwitchSqrt.fourier_real_eq_eC, SwitchSqrt.fourier_real_eq_eC, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_mul, conj_eC]
  unfold SwitchSqrt.bumpC
  rw [Complex.conj_ofReal, show -(-(u * ξ)) = -(u * -ξ) by ring]

private lemma conj_shiftBumpHat (r Δ ξ : ℝ) :
    starRingEnd ℂ (TripleDivisor.shiftBumpHat r Δ ξ) = TripleDivisor.shiftBumpHat r Δ (-ξ) := by
  unfold TripleDivisor.shiftBumpHat
  rw [map_mul, conj_eC, conj_bumpHat, show -(-(r * ξ)) = -(r * -ξ) by ring, show -(Δ * ξ) = Δ * -ξ by ring]

private lemma continuous_eC_mul (c : ℝ) : Continuous (fun ξ : ℝ => SwitchSqrt.eC (ξ * c)) := by
  unfold SwitchSqrt.eC; fun_prop

private lemma continuous_shiftBumpHat_shift (r₀ Δ ξ : ℝ) :
    Continuous (fun s : ℝ => TripleDivisor.shiftBumpHat (s - r₀) Δ ξ) := by
  unfold TripleDivisor.shiftBumpHat SwitchSqrt.eC; fun_prop

private lemma conj_intervalIntegral (a b : ℝ) (f : ℝ → ℂ) :
    starRingEnd ℂ (∫ s in a..b, f s) = ∫ s in a..b, starRingEnd ℂ (f s) := by
  rcases le_total a b with h | h
  · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, integral_conj]
  · conv_lhs => rw [intervalIntegral.integral_symm]
    conv_rhs => rw [intervalIntegral.integral_symm]
    rw [map_neg, intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, integral_conj]

private lemma conj_trapHat (A B Δ ξ : ℝ) :
    starRingEnd ℂ (TripleDivisor.trapHat A B Δ ξ) = TripleDivisor.trapHat A B Δ (-ξ) := by
  unfold TripleDivisor.trapHat
  rw [map_mul, Complex.conj_ofReal, conj_intervalIntegral]
  refine congrArg (((1 / TripleDivisor.bumpMass : ℝ) : ℂ) * ·) ?_
  exact intervalIntegral.integral_congr fun s _ => conj_shiftBumpHat (s - 3 * Δ / 2) Δ ξ

set_option maxHeartbeats 400000 in
private lemma eC_poisson_eq_phaseInv {a : ℤ} {q u : ℕ} [NeZero q] (hq : 1 ≤ q) (h : ℤ) :
    SwitchSqrt.eC (((h : ℝ) * ((((a : ZMod q) * (u : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) =
    FactorRow.diNaturalPhase u q (a * h) := by
  simp only [naturalPhase_eq]
  have hinv : FactorRow.diNaturalInv q u = ((u : ZMod q)⁻¹).val := naturalInverse_eq q u
  have hz : ((h * ((((a : ZMod q) * (u : ZMod q)⁻¹).val : ℕ) : ℤ) : ℤ) : ZMod q) =
      (((a * h) * (FactorRow.diNaturalInv q u : ℤ) : ℤ) : ZMod q) := by
    push_cast
    rw [hinv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have he := eC_div_eq_of_zmod_eq hq hz
  simpa only [Int.cast_mul, Int.cast_natCast] using he

private lemma conj_phaseInv (u q : ℕ) (c : ℤ) :
    starRingEnd ℂ (FactorRow.diNaturalPhase u q c) = FactorRow.diNaturalPhase u q (-c) := by
  simp only [naturalPhase_eq]
  rw [conj_eC]
  congr 1; push_cast; ring

set_option maxHeartbeats 2100000 in
lemma phaseInv_mul_conj_eq {a : ℤ} {q m d g k₁' k₂' j₁ j₂ : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime (m * (d * g * k₁' * k₂')) q) :
    FactorRow.diNaturalPhase (d * (g * k₁') * m) q (a * (j₁ : ℤ)) *
      starRingEnd ℂ (FactorRow.diNaturalPhase (d * (g * k₂') * m) q (a * (j₂ : ℤ))) =
    FactorRow.diNaturalPhase (m * (d * g * k₁' * k₂')) (q * 1)
      (a * ((j₁ : ℤ) * (k₂' : ℤ) - (j₂ : ℤ) * (k₁' : ℤ))) := by
  have : NeZero q := ⟨by omega⟩
  rw [mul_one, conj_phaseInv]
  simp only [naturalPhase_eq]
  rw [← SwitchSqrt.eC_add]
  have hu_all : IsUnit ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ q).mpr hcop
  have hcop1 : Nat.Coprime (d * (g * k₁') * m) q := by
    have hdvd : d * (g * k₁') * m ∣ m * (d * g * k₁' * k₂') := ⟨k₂', by ring⟩
    exact Nat.Coprime.coprime_dvd_left hdvd hcop
  have hcop2 : Nat.Coprime (d * (g * k₂') * m) q := by
    have hdvd : d * (g * k₂') * m ∣ m * (d * g * k₁' * k₂') := ⟨k₁', by ring⟩
    exact Nat.Coprime.coprime_dvd_left hdvd hcop
  have hu1 : IsUnit ((d * (g * k₁') * m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ q).mpr hcop1
  have hu2 : IsUnit ((d * (g * k₂') * m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ q).mpr hcop2
  let inv1 : ℕ := FactorRow.diNaturalInv q (d * (g * k₁') * m)
  let inv2 : ℕ := FactorRow.diNaturalInv q (d * (g * k₂') * m)
  let invP : ℕ := FactorRow.diNaturalInv q (m * (d * g * k₁' * k₂'))
  have hinv1_z : (inv1 : ZMod q) = ((d * (g * k₁') * m : ℕ) : ZMod q)⁻¹ := by
    dsimp only [inv1]; rw [naturalInverse_eq, ZMod.natCast_zmod_val]
  have hinv2_z : (inv2 : ZMod q) = ((d * (g * k₂') * m : ℕ) : ZMod q)⁻¹ := by
    dsimp only [inv2]; rw [naturalInverse_eq, ZMod.natCast_zmod_val]
  have hinvP_z : (invP : ZMod q) = ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q)⁻¹ := by
    dsimp only [invP]; rw [naturalInverse_eq, ZMod.natCast_zmod_val]
  let lhsZ : ℤ := (a * (j₁ : ℤ)) * (inv1 : ℤ) + (-(a * (j₂ : ℤ))) * (inv2 : ℤ)
  let rhsZ : ℤ := (a * ((j₁ : ℤ) * (k₂' : ℤ) - (j₂ : ℤ) * (k₁' : ℤ))) * (invP : ℤ)
  have hzeq : (lhsZ : ZMod q) = (rhsZ : ZMod q) := by
    refine hu_all.mul_left_cancel ?_
    have hl : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * (lhsZ : ZMod q) =
        (a : ZMod q) * ((j₁ : ZMod q) * (k₂' : ZMod q) - (j₂ : ZMod q) * (k₁' : ZMod q)) := by
      simp only [lhsZ, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      rw [hinv1_z, hinv2_z, mul_add]
      have h1 : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * ((a : ZMod q) * (j₁ : ZMod q) * ((d * (g * k₁') * m : ℕ) : ZMod q)⁻¹) =
          (a : ZMod q) * (j₁ : ZMod q) * (k₂' : ZMod q) := by
        have hfac : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) = ((d * (g * k₁') * m : ℕ) : ZMod q) * (k₂' : ZMod q) := by
          push_cast; ring
        rw [hfac]
        calc ((d * (g * k₁') * m : ℕ) : ZMod q) * (k₂' : ZMod q) * ((a : ZMod q) * (j₁ : ZMod q) * ((d * (g * k₁') * m : ℕ) : ZMod q)⁻¹)
            = ((d * (g * k₁') * m : ℕ) : ZMod q) * ((d * (g * k₁') * m : ℕ) : ZMod q)⁻¹ * ((a : ZMod q) * (j₁ : ZMod q) * (k₂' : ZMod q)) := by ring
          _ = 1 * ((a : ZMod q) * (j₁ : ZMod q) * (k₂' : ZMod q)) := by rw [ZMod.mul_inv_of_unit _ hu1]
          _ = (a : ZMod q) * (j₁ : ZMod q) * (k₂' : ZMod q) := one_mul _
      have h2 : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * (-((a : ZMod q) * (j₂ : ZMod q)) * ((d * (g * k₂') * m : ℕ) : ZMod q)⁻¹) =
          -((a : ZMod q) * (j₂ : ZMod q) * (k₁' : ZMod q)) := by
        have hfac : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) = ((d * (g * k₂') * m : ℕ) : ZMod q) * (k₁' : ZMod q) := by
          push_cast; ring
        rw [hfac]
        calc ((d * (g * k₂') * m : ℕ) : ZMod q) * (k₁' : ZMod q) * (-((a : ZMod q) * (j₂ : ZMod q)) * ((d * (g * k₂') * m : ℕ) : ZMod q)⁻¹)
            = -(((d * (g * k₂') * m : ℕ) : ZMod q) * ((d * (g * k₂') * m : ℕ) : ZMod q)⁻¹ * ((a : ZMod q) * (j₂ : ZMod q) * (k₁' : ZMod q))) := by ring
          _ = -(1 * ((a : ZMod q) * (j₂ : ZMod q) * (k₁' : ZMod q))) := by rw [ZMod.mul_inv_of_unit _ hu2]
          _ = -((a : ZMod q) * (j₂ : ZMod q) * (k₁' : ZMod q)) := by rw [one_mul]
      rw [h1, h2]; ring
    have hr : ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * (rhsZ : ZMod q) =
        (a : ZMod q) * ((j₁ : ZMod q) * (k₂' : ZMod q) - (j₂ : ZMod q) * (k₁' : ZMod q)) := by
      simp only [rhsZ, Int.cast_mul, Int.cast_sub, Int.cast_natCast]; rw [hinvP_z]
      calc ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * ((a : ZMod q) * ((j₁ : ZMod q) * (k₂' : ZMod q) - (j₂ : ZMod q) * (k₁' : ZMod q)) *
              ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q)⁻¹)
          = ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q) * ((m * (d * g * k₁' * k₂') : ℕ) : ZMod q)⁻¹ *
              ((a : ZMod q) * ((j₁ : ZMod q) * (k₂' : ZMod q) - (j₂ : ZMod q) * (k₁' : ZMod q))) := by ring
        _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ hu_all]
        _ = _ := one_mul _
    rw [hl, hr]
  have he := eC_div_eq_of_zmod_eq hq hzeq
  have hl_r : ((lhsZ : ℝ) / (q : ℝ)) =
      ((a * (j₁ : ℤ) : ℤ) : ℝ) * (inv1 : ℝ) / (q : ℝ) + ((-(a * (j₂ : ℤ)) : ℤ) : ℝ) * (inv2 : ℝ) / (q : ℝ) := by
    dsimp only [lhsZ]; push_cast; ring
  have hr_r : ((rhsZ : ℝ) / (q : ℝ)) =
      ((a * ((j₁ : ℤ) * (k₂' : ℤ) - (j₂ : ℤ) * (k₁' : ℤ)) : ℤ) : ℝ) * (invP : ℝ) / (q : ℝ) := by
    dsimp only [rhsZ]; push_cast; ring
  rw [← hl_r, he, hr_r]

lemma coprime_quad_iff {q m d g k₁' k₂' : ℕ} :
    (Nat.Coprime (d * (g * k₁') * m) q ∧ Nat.Coprime (d * (g * k₂') * m) q) ↔
    Nat.Coprime (m * (d * g * k₁' * k₂')) (q * 1) := by
  rw [mul_one]
  simp only [Nat.coprime_mul_iff_left]
  tauto

set_option maxHeartbeats 700000 in
lemma card_filter_mod_eq_le (J m r₀ : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc 1 J).filter (fun j => j % m = r₀)).card : ℝ) ≤ (J : ℝ) / (m : ℝ) + 1 := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  let S := (Finset.Icc 1 J).filter (fun j => j % m = r₀)
  have hinj : Set.InjOn (fun j : ℕ => j / m) (S : Set ℕ) := by
    intro j₁ h₁ j₂ h₂ hdiv
    have hr1 : j₁ % m = r₀ := (mem_filter.mp h₁).2
    have hr2 : j₂ % m = r₀ := (mem_filter.mp h₂).2
    dsimp only at hdiv
    rw [← Nat.div_add_mod j₁ m, ← Nat.div_add_mod j₂ m, hdiv, hr1, hr2]
  have hsub : S.image (fun j => j / m) ⊆ Finset.Icc 0 (J / m) := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hj).1).2⟩
  have hcard : S.card ≤ J / m + 1 := by
    calc S.card = (S.image (fun j => j / m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 0 (J / m)).card := card_le_card hsub
      _ = J / m + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
  have hdiv : ((J / m : ℕ) : ℝ) ≤ (J : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast Nat.div_mul_le_self J m
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; linarith only [hdiv])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem smoothTrunc_easy_regime_25 (a : ℤ) (ε c₂ : ℝ) (D_cut C_sm : ℕ)
    (hε : 0 < ε) (hc₂ : 0 < c₂) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q K L M : ℝ) (d : ℕ) (ηt βt : ℕ → ℂ) (L₁ L₂ : ℕ) (A_L B_L Δ_L : ℝ),
        x₀ ≤ x → 1 ≤ Q → K * L * M ≤ c₂ * x →
        1 / 2 ≤ K → x ^ ε ≤ L → 1 / 2 ≤ M → 1 / 2 ≤ K * M →
        Q ≤ L * x ^ (-(ε / 25)) →
        1 ≤ d → d ≤ ⌊y0Param x⌋₊ →
        ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        Δ_L = L / (Real.log x + 1) ^ C_sm →
        (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) →
        A_L = (L₁ : ℝ) + 5 * Δ_L →
        B_L = (L₂ : ℝ) - 5 * Δ_L →
        (∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
          x ^ (1 - ε / 40) := by
  obtain ⟨C₀, hC₀, hzero⟩ := TripleDivisor.trapBump_ap_zero_err
  obtain ⟨C₁, hC₁, hcop_sum⟩ := TripleDivisor.trapBump_coprime_sum
  obtain ⟨x_l1, _, hxl1⟩ := eventually_log_add_one_rpow_le ((2 * D_cut + C_sm + 5 : ℕ) : ℝ)
    (by positivity) (by positivity : 0 < ε / 200)
  obtain ⟨x_y0, _, hxy0⟩ := eventually_y0Param_le_rpow (by positivity : 0 < ε / 100)
  obtain ⟨x_c, _, hxc⟩ := eventually_const_le_rpow (1000 * (C₀ + C₁ + 1) * (1 + c₂)) (by positivity : 0 < ε / 200)
  let x₀ : ℝ := max (max (max x_l1 x_y0) x_c) (Real.exp (20 + Real.log (4 * c₂ + 2)))
  refine ⟨max 16 x₀, le_max_left _ _, ?_⟩
  intro x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx hQ hc2_le hK hL hM hKM1 hQ_easy hd1 hdy0 hL1 hL2
    hΔ_eq hlong hA_eq hB_eq hη hβ
  have hx16 : 16 ≤ x := (le_max_left 16 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 16 x₀).trans hx
  have hxpos : 0 < x := by linarith only [hx16]
  have hxl1' := hxl1 x ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx0)
  have hxy0' := hxy0 x ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx0)
  have hxc' : 1000 * (C₀ + C₁ + 1) * (1 + c₂) ≤ x ^ (ε / 200) :=
    hxc x (((le_max_right _ _).trans (le_max_left _ _)).trans hx0)
  have hxexp : Real.exp (20 + Real.log (4 * c₂ + 2)) ≤ x := (le_max_right _ _).trans hx0
  have hlogx_ge : 20 + Real.log (4 * c₂ + 2) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxexp; rwa [Real.log_exp] at this
  have hlog4_nn : 0 ≤ Real.log (4 * c₂ + 2) := Real.log_nonneg (by linarith only [hc₂])
  set L_x : ℝ := Real.log x + 1
  have hLx_ge20 : 20 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge, hlog4_nn]
  have hLx_pos : 0 < L_x := by linarith only [hLx_ge20]
  have hKpos : 0 < K := by linarith only [hK]
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := by linarith only [hM]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_le_x : (d : ℝ) ≤ x ^ (ε / 100) :=
    ((Nat.cast_le.mpr hdy0).trans (Nat.floor_le (by unfold y0Param; positivity))).trans hxy0'
  have hΔ_pos : 0 < Δ_L := by rw [hΔ_eq]; positivity
  let A' : ℝ := A_L / (d : ℝ)
  let B' : ℝ := B_L / (d : ℝ)
  let Δ' : ℝ := Δ_L / (d : ℝ)
  let N' : ℕ := ⌊3 * L⌋₊ / d
  have hΔ'_pos : 0 < Δ' := div_pos hΔ_pos hdpos
  have hAB' : A' ≤ B' := div_le_div_of_nonneg_right (by linarith only [hA_eq, hB_eq, hlong, hΔ_pos]) hdpos.le
  have hA4' : 4 * Δ' ≤ A' := by
    dsimp only [A', Δ']; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [hA_eq]; linarith only [hΔ_pos, (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]) hdpos.le
  have hxe200 : 1000 ≤ x ^ (ε / 200) :=
    (by nlinarith only [hC₀, hC₁, hc₂] : (1000 : ℝ) ≤ 1000 * (C₀ + C₁ + 1) * (1 + c₂)).trans hxc'
  have hΔ_le_L20 : 20 * Δ_L ≤ L := by
    by_cases hC0 : C_sm = 0
    · have hL2_le : (L₂ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity))
      have hL1_ge : L - 1 < (L₁ : ℝ) := by
        have : L - 1 < ((⌊L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one L]
        have hcast : ((⌊L⌋₊ : ℕ) : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL1
        linarith only [this, hcast]
      have hL_big : 100 ≤ L := (by norm_num : (100 : ℝ) ≤ 1000).trans
        (hxe200.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])).trans hL))
      rw [hΔ_eq, hC0, pow_zero, div_one] at hlong; linarith only [hlong, hL2_le, hL1_ge, hL_big]
    · have h1 : (20 : ℝ) ≤ L_x ^ C_sm := hLx_ge20.trans
        ((pow_one L_x).symm.le.trans (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega)))
      rw [hΔ_eq, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [h1, hLpos]
  have hd_small : 10 * ((d : ℝ) + 1) ≤ L := by
    have h20 : (20 : ℝ) ≤ x ^ (99 * ε / 100) := (by norm_num : (20 : ℝ) ≤ 1000).trans
      (hxe200.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])))
    have h1 : (1 : ℝ) ≤ x ^ (ε / 100) := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
    have hprod : 20 * x ^ (ε / 100) ≤ x ^ ε := by
      calc 20 * x ^ (ε / 100) ≤ x ^ (99 * ε / 100) * x ^ (ε / 100) := mul_le_mul_of_nonneg_right h20 (by positivity)
        _ = x ^ ε := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [hd_le_x, h1, hprod, hL]
  have hBN' : B' + 5 * Δ' ≤ (N' : ℝ) := by
    have hBL5 : B_L + 5 * Δ_L ≤ 2 * L := by
      rw [hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L))]
    have hdiv : ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 < (N' : ℝ) := by
      have hlt : ⌊3 * L⌋₊ < d * (N' + 1) := by
        have := Nat.lt_div_mul_add (a := ⌊3 * L⌋₊) (show 0 < d by omega)
        dsimp only [N']; linarith only [this]
      have hltR : ((⌊3 * L⌋₊ : ℕ) : ℝ) < (d : ℝ) * ((N' : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith only [hltR]
    have hfl : 3 * L - 1 < ((⌊3 * L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one (3 * L)]
    have hstep : (B_L + 5 * Δ_L) / (d : ℝ) ≤ ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 := by
      rw [le_sub_iff_add_le, div_add_one hdpos.ne', div_le_div_iff_of_pos_right hdpos]
      linarith only [hBL5, hfl, hd_small]
    calc B' + 5 * Δ' = (B_L + 5 * Δ_L) / (d : ℝ) := by dsimp only [B', Δ']; ring
      _ ≤ (N' : ℝ) := by linarith only [hstep, hdiv]
  have hwidth : (B' - A' + 4 * Δ') / Δ' ≤ 2 * L_x ^ C_sm := by
    have h1 : (B' - A' + 4 * Δ') / Δ' = (B_L - A_L + 4 * Δ_L) * L_x ^ C_sm / L := by
      dsimp only [A', B', Δ']; rw [hΔ_eq]; field_simp [hdpos.ne', hLpos.ne', hLx_pos.ne']
    have h2 : B_L - A_L + 4 * Δ_L ≤ 2 * L := by
      rw [hA_eq, hB_eq]
      linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L)), hΔ_pos,
        (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]
    rw [h1, div_le_iff₀ hLpos]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)

  have hper_q (q : ℕ) (hq : q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)) :
      ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖ ≤
      (2 * K * L_x ^ D_cut) * (2 * M * L_x ^ D_cut) *
        ((C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm)) := by
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
    have hqa : Nat.Coprime q a.natAbs := (mem_filter.mp hq).2
    have hinner (k m : ℕ) :
        ‖∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')‖ ≤
        (C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm) := by
      by_cases huq : Nat.Coprime (d * k * m) q
      · have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
        have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hphi_pos.ne'
        have : NeZero q := ⟨by omega⟩
        let r₀ : ℕ := ((a : ZMod q) * ((d * k * m : ℕ) : ZMod q)⁻¹).val
        have hr₀_lt : r₀ < q := ZMod.val_lt _
        have hrew :
            (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')) =
            ((∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => ℓ' % q = r₀), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
              (((B' - A' + 4 * Δ') / (q : ℝ) : ℝ) : ℂ)) -
            ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
              ((∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => Nat.Coprime ℓ' q), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
                ((((Nat.totient q : ℝ) / (q : ℝ) * (B' - A' + 4 * Δ') : ℝ) : ℂ))) := by
          have hmain_eq : ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ) * ((((Nat.totient q : ℝ) / (q : ℝ) * (B' - A' + 4 * Δ') : ℝ) : ℂ)) =
              (((B' - A' + 4 * Δ') / (q : ℝ) : ℝ) : ℂ) := by push_cast; field_simp [hphi_ne]
          rw [mul_sub, hmain_eq, sub_sub_sub_cancel_right, sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun ℓ' _ => ?_
          unfold apWeightC apWeightR
          have hdvd_iff : ((q : ℤ) ∣ (((d * k * m) * ℓ' : ℕ) : ℤ) - a) ↔ ℓ' % q = r₀ :=
            (dvd_mul_sub_iff_mod_eq (a := a) (ℓ := ℓ') hq1 huq).1
          have hcop_iff : Nat.Coprime ((d * k * m) * ℓ') q ↔ Nat.Coprime ℓ' q :=
            ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => huq.mul_left h⟩
          simp only [hcop_iff, hdvd_iff]; split_ifs <;> push_cast <;> ring
        rw [hrew]
        have he1 := hzero q r₀ N' hq1 hr₀_lt A' B' Δ' hΔ'_pos hA4' hAB' hBN'
        have he2 := hcop_sum q N' hq1 A' B' Δ' hΔ'_pos hA4' hAB' hBN'
        calc ‖_‖ ≤ ‖(∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => ℓ' % q = r₀), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
                (((B' - A' + 4 * Δ') / (q : ℝ) : ℝ) : ℂ)‖ +
              (1 / (Nat.totient q : ℝ)) *
                ‖(∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => Nat.Coprime ℓ' q), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
                  ((((Nat.totient q : ℝ) / (q : ℝ) * (B' - A' + 4 * Δ') : ℝ) : ℂ))‖ :=
              (norm_sub_le _ _).trans (add_le_add le_rfl (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]))
          _ ≤ C₀ * ((B' - A' + 4 * Δ') / Δ') + (1 / (Nat.totient q : ℝ)) * (C₁ * (q.divisors.card : ℝ) * ((B' - A' + 4 * Δ') / Δ')) := add_le_add he1 (mul_le_mul_of_nonneg_left he2 (by positivity))

          _ = (C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * ((B' - A' + 4 * Δ') / Δ') := by ring
          _ ≤ (C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm) :=
              mul_le_mul_of_nonneg_left hwidth (by positivity)
      · have h0 : (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')) = 0 :=
          sum_eq_zero fun ℓ' _ => by rw [apWeightC_mul_eq_zero_of_not_coprime hqa huq, mul_zero]
        rw [h0, norm_zero]; positivity
    unfold smoothTruncSum
    have hpull : ∀ k m, (∑ ℓ' ∈ Finset.Icc 1 N',
          ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')) =
        (ηt k * βt m) * ∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ') :=
      fun k m => by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    simp_rw [hpull]
    have hcard_K : ((dyadicIoc K).card : ℝ) ≤ 2 * K :=
      (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
    have hcard_M : ((dyadicIoc M).card : ℝ) ≤ 2 * M :=
      (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
    calc ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, (ηt k * βt m) * _‖
        ≤ ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
            ‖ηt k‖ * ‖βt m‖ * ‖∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_))
          rw [norm_mul, norm_mul]
      _ ≤ ∑ _k ∈ dyadicIoc K, ∑ _m ∈ dyadicIoc M,
            L_x ^ D_cut * L_x ^ D_cut * ((C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm)) :=
          sum_le_sum fun k hk => sum_le_sum fun m hm =>
            mul_le_mul (mul_le_mul (hη k hk) (hβ m hm) (norm_nonneg _) (by positivity)) (hinner k m) (norm_nonneg _) (by positivity)
      _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) *
            (L_x ^ D_cut * L_x ^ D_cut * ((C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm))) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * K) * (2 * M) * (L_x ^ D_cut * L_x ^ D_cut * ((C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * (2 * L_x ^ C_sm))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcard_K hcard_M (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring

  have hQ_le_x : 2 * Q ≤ (4 * c₂ + 2) * x := by
    have hL_le : L ≤ 2 * c₂ * x := by
      linarith only [hc2_le, mul_le_mul_of_nonneg_right hKM1 hLpos.le]
    have hneg : x ^ (-(ε / 25)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx16]) (by linarith only [hε])
    have hQx : Q ≤ 2 * c₂ * x := hQ_easy.trans ((mul_le_of_le_one_right hLpos.le hneg).trans hL_le)
    nlinarith only [hQx, hx16, hc₂]
  have hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * L_x := by
    have h1 := Real.log_le_log (by positivity : 0 < 2 * Q) hQ_le_x
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1
    dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog4_nn]
  have hQ_sum : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      (C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ))) ≤ 4 * (C₀ + C₁) * Q * (2 * L_x) ^ 3 := by
    have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hQ])
    have hlog2Q_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
    have hsub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
    rw [sum_add_distrib]
    have hs1 : (∑ _q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs), C₀) ≤ 2 * C₀ * Q * (2 * L_x) ^ 3 := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((card_filter_le _ _).trans (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega))).trans (Nat.floor_le (by positivity))
      have h13 : (1 : ℝ) ≤ (2 * L_x) ^ 3 := one_le_pow₀ (by linarith only [hLx_ge20])
      calc _ ≤ (2 * Q) * C₀ := mul_le_mul_of_nonneg_right hcard hC₀.le
        _ = 2 * C₀ * Q * 1 := by ring
        _ ≤ 2 * C₀ * Q * (2 * L_x) ^ 3 := mul_le_mul_of_nonneg_left h13 (by positivity)
    have hs2 : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * C₁ * Q * (2 * L_x) ^ 3 := by
      have hlog_le : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Q) :=
        Real.log_le_log (by exact_mod_cast h2Q1) (Nat.floor_le (by positivity))
      have hstep : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * C₁ * Q * (Real.log (2 * Q) + 1) ^ 3 := by
        calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (2 * C₁ * (Real.log (2 * Q) + 1)) * ((q.divisors.card : ℝ) ^ 1 / (q : ℝ)) := by
              refine sum_le_sum fun q hq => ?_
              have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
              have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
              have htot := TripleDispersion.div_totient_le_two_mul_one_add_log q hq1
              have hql : Real.log (q : ℝ) ≤ Real.log (2 * Q) :=
                (Real.log_le_log hqpos (by exact_mod_cast (mem_Icc.mp hq).2)).trans hlog_le
              have hinv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ (2 * (Real.log (2 * Q) + 1)) / (q : ℝ) := by
                rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)) hqpos]
                have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1))).mp htot
                nlinarith only [h1, hql, (Nat.cast_nonneg (Nat.totient q) : (0 : ℝ) ≤ _)]
              rw [pow_one]
              calc C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)
                  = C₁ * (q.divisors.card : ℝ) * (1 / (Nat.totient q : ℝ)) := by ring
                _ ≤ C₁ * (q.divisors.card : ℝ) * ((2 * (Real.log (2 * Q) + 1)) / (q : ℝ)) :=
                    mul_le_mul_of_nonneg_left hinv (by positivity)
                _ = (2 * C₁ * (Real.log (2 * Q) + 1)) * ((q.divisors.card : ℝ) / (q : ℝ)) := by ring
          _ = (2 * C₁ * (Real.log (2 * Q) + 1)) * ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (q.divisors.card : ℝ) ^ 1 / (q : ℝ) :=
              (mul_sum _ _ _).symm
          _ ≤ (2 * C₁ * (Real.log (2 * Q) + 1)) * (Real.log (2 * Q) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left ((sum_divisors_pow_div_le 1 ⌊2 * Q⌋₊ h2Q1).trans
                (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
                  ((harmonic_le_log_add_one h2Q1).trans (by linarith only [hlog_le])) 2)) (by positivity)
          _ = 2 * C₁ * (Real.log (2 * Q) + 1) ^ 3 := by ring
          _ ≤ 2 * C₁ * Q * (Real.log (2 * Q) + 1) ^ 3 := by
              have hnn : 0 ≤ 2 * C₁ * (Real.log (2 * Q) + 1) ^ 3 := by
                have h1 : 0 ≤ Real.log (2 * Q) + 1 := by linarith only [hlog2Q_nn]
                positivity
              nlinarith only [hQ, hnn]
      exact hstep.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlog2Q_nn]) hlog2Q_le 3) (by positivity))
    have hnn : 0 ≤ (C₀ + C₁) * Q * (2 * L_x) ^ 3 := by positivity
    linarith only [hs1, hs2, hnn]
  have hQKM : Q * K * M ≤ c₂ * x ^ (1 - ε / 25) := by
    calc Q * K * M ≤ (L * x ^ (-(ε / 25))) * K * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_easy hKpos.le) hMpos.le
      _ = (K * L * M) * x ^ (-(ε / 25)) := by ring
      _ ≤ (c₂ * x) * x ^ (-(ε / 25)) := mul_le_mul_of_nonneg_right hc2_le (Real.rpow_nonneg hxpos.le _)
      _ = c₂ * x ^ (1 - ε / 25) := by
          rw [mul_assoc]; congr 1
          rw [show (1 - ε / 25 : ℝ) = 1 + -(ε / 25) by ring, Real.rpow_add hxpos, Real.rpow_one]
  calc (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖)
      ≤ ((2 * K * L_x ^ D_cut) * (2 * M * L_x ^ D_cut) * (2 * L_x ^ C_sm)) *
          ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
            (C₀ + C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) := by
        refine (sum_le_sum hper_q).trans_eq ?_; rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ ((2 * K * L_x ^ D_cut) * (2 * M * L_x ^ D_cut) * (2 * L_x ^ C_sm)) *
          (4 * (C₀ + C₁) * Q * (2 * L_x) ^ 3) := mul_le_mul_of_nonneg_left hQ_sum (by positivity)
    _ = (256 * (C₀ + C₁)) * (Q * K * M) * L_x ^ (2 * D_cut + C_sm + 3) := by
        have hpow : L_x ^ D_cut * L_x ^ D_cut * L_x ^ C_sm * L_x ^ 3 = L_x ^ (2 * D_cut + C_sm + 3) := by
          simp only [← pow_add]; congr 1; omega
        rw [mul_pow, ← hpow]; ring
    _ ≤ (256 * (C₀ + C₁) * c₂) * x ^ (1 - ε / 25) * L_x ^ (2 * D_cut + C_sm + 5) := by
        have hpow_le : L_x ^ (2 * D_cut + C_sm + 3) ≤ L_x ^ (2 * D_cut + C_sm + 5) :=
          pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hQKM (by positivity)) hpow_le (by positivity) (by positivity)).trans_eq (by ring)
    _ ≤ x ^ (ε / 200) * x ^ (1 - ε / 25) * x ^ (ε / 200) := by
        have hC_le : 256 * (C₀ + C₁) * c₂ ≤ x ^ (ε / 200) :=
          (by nlinarith only [hC₀, hC₁, hc₂] : 256 * (C₀ + C₁) * c₂ ≤ 1000 * (C₀ + C₁ + 1) * (1 + c₂)).trans hxc'
        have hL_le : L_x ^ (2 * D_cut + C_sm + 5) ≤ x ^ (ε / 200) := by simpa only [Real.rpow_natCast] using hxl1'
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hxpos.le _)) hL_le (by positivity) (by positivity)
    _ = x ^ (1 - 3 * ε / 100) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    _ ≤ x ^ (1 - ε / 40) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma stage4_pos_freq_sep_le {a : ℤ} {Q K M A' B' Δ' T C_sep B_pos : ℝ}
    {d J : ℕ} (hQ : 1 ≤ Q) (hΔ' : 0 < Δ') (hA4' : 4 * Δ' ≤ A') (hAB' : A' ≤ B')
    (hJ : 1 ≤ J) (hT : 0 ≤ T) (hCsep : 0 < C_sep) (hBpos : 0 ≤ B_pos)
    (hsep : ∀ (r Δ Q : ℝ) (J : ℕ), 0 < Δ → 1 ≤ Q → 1 ≤ J →
      let W : ℝ := Real.log (4 * (J : ℝ)) + 1
      let H (ξ : ℝ) : ℂ := 𝓕 (logShiftKern r Δ Q W) ξ
      Integrable H ∧
      (∫ ξ : ℝ, ‖H ξ‖) ≤ C_sep * (W + 2) * (1 + (|r| + Δ) * ((J : ℝ) / Q)) ^ 2 ∧
      ∀ (j q : ℕ), 1 ≤ j → j ≤ J → q ∈ dyadicIoc Q →
        TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) =
          ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))))
    (η' β' : ℕ → ℂ) (hη' : ∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) (hβ' : ∀ m ∈ dyadicIoc M, ‖β' m‖ ≤ T)
    (hpos_bd : ∀ (φ : ℕ → ℂ), (∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖) ≤ B_pos) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      (1 / (q : ℝ)) *
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖) ≤
    ((B' - A' + 4 * Δ') / Q) *
      (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos := by
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hQpos : 0 < Q := by linarith only [hQ]
  have hbm1 : 1 ≤ TripleDivisor.bumpMass := TripleDivisor.bumpMass_bounds.1
  have hab_le : A' - 2 * Δ' ≤ B' + 2 * Δ' := by linarith only [hAB', hΔ']
  let S_int (q : ℕ) (s : ℝ) : ℂ :=
    ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
      if Nat.Coprime (d * k * m) q then
        η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
          FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
      else 0
  have hS_cont (q : ℕ) : Continuous (S_int q) := by
    dsimp only [S_int]
    refine continuous_sum_finset' _ _ fun m _ => continuous_sum_finset' _ _ fun k _ =>
      continuous_sum_finset' _ _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (continuous_shiftBumpHat_shift _ _ _)).mul continuous_const
    · exact continuous_const

  have hq_pull (q : ℕ) (hq : q ∈ QF) :
      (1 / (q : ℝ)) *
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖ ≤
      (1 / Q) * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖ := by
    have hq_gt : Q < (q : ℝ) := (Nat.floor_lt hQpos.le).mp (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hQpos hq_gt
    have heq :
        (∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) =
        ((1 / TripleDivisor.bumpMass : ℝ) : ℂ) * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), S_int q s := by
      dsimp only [S_int]
      have hterm (m k j : ℕ) :
          (if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) =
          ((1 / TripleDivisor.bumpMass : ℝ) : ℂ) *
            ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'),
              if Nat.Coprime (d * k * m) q then
                η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
                  FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0 := by
        split_ifs
        · unfold TripleDivisor.trapHat
          have hpull : (η' k * β' m * (((1 / TripleDivisor.bumpMass : ℝ) : ℂ) *
                ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'),
                  TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ))) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) =
              ((1 / TripleDivisor.bumpMass : ℝ) : ℂ) *
                ((η' k * β' m) *
                  (∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'),
                    TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ))) *
                  FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) := by ring
          rw [hpull, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        · simp
      simp_rw [hterm, ← mul_sum]
      congr 1
      have hint_j (m k : ℕ) : ∀ j ∈ Finset.Icc 1 J, IntervalIntegrable
          (fun s => if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) volume (A' - 2 * Δ') (B' + 2 * Δ') := fun j _ => by
        have hc : Continuous (fun s : ℝ => if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) := by
          split_ifs
          · exact (continuous_const.mul (continuous_shiftBumpHat_shift _ _ _)).mul continuous_const
          · exact continuous_const
        exact hc.intervalIntegrable _ _
      have hint_k (m : ℕ) : ∀ k ∈ dyadicIoc K, IntervalIntegrable
          (fun s => ∑ j ∈ Finset.Icc 1 J, if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) volume (A' - 2 * Δ') (B' + 2 * Δ') := fun k _ =>
        intervalIntegrable_sum_finset' _ _ _ _ (hint_j m k)
      have hint_m : ∀ m ∈ dyadicIoc M, IntervalIntegrable
          (fun s => ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J, if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) volume (A' - 2 * Δ') (B' + 2 * Δ') := fun m _ =>
        intervalIntegrable_sum_finset' _ _ _ _ (hint_k m)
      calc (∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'),
                if Nat.Coprime (d * k * m) q then
                  η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
                    FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                else 0)
          = ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K,
              ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ j ∈ Finset.Icc 1 J,
                if Nat.Coprime (d * k * m) q then
                  η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
                    FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                else 0 :=
            sum_congr rfl fun m _ => sum_congr rfl fun k _ =>
              (intervalIntegral_sum_finset' _ _ _ _ (hint_j m k)).symm
        _ = ∑ m ∈ dyadicIoc M,
              ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
                if Nat.Coprime (d * k * m) q then
                  η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
                    FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                else 0 :=
            sum_congr rfl fun m _ => (intervalIntegral_sum_finset' _ _ _ _ (hint_k m)).symm
        _ = ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              if Nat.Coprime (d * k * m) q then
                η' k * β' m * TripleDivisor.shiftBumpHat (s - 3 * Δ' / 2) Δ' ((j : ℝ) / (q : ℝ)) *
                  FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0 :=
            (intervalIntegral_sum_finset' _ _ _ _ hint_m).symm
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbm_le : 1 / TripleDivisor.bumpMass ≤ 1 := (div_le_one TripleDivisor.bumpMass_pos).mpr hbm1
    have hq_inv : 1 / (q : ℝ) ≤ 1 / Q := one_div_le_one_div_of_le hQpos hq_gt.le
    have hnorm_int : ‖∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), S_int q s‖ ≤
        ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab_le
    calc (1 / (q : ℝ)) * ((1 / TripleDivisor.bumpMass) * ‖∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), S_int q s‖)
        ≤ (1 / Q) * (1 * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖) :=
          mul_le_mul hq_inv (mul_le_mul hbm_le hnorm_int (norm_nonneg _) zero_le_one) (by positivity) (by positivity)
      _ = (1 / Q) * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖ := by rw [one_mul]

  have hpt_s (s : ℝ) (hs : s ∈ Set.Icc (A' - 2 * Δ') (B' + 2 * Δ')) :
      (∑ q ∈ QF, ‖S_int q s‖) ≤
      (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos := by
    let r : ℝ := s - 3 * Δ' / 2
    have hr_nn : 0 ≤ r := by dsimp only [r]; linarith only [hs.1, hA4', hΔ']
    have hr_le : |r| + Δ' ≤ B' + 3 * Δ' := by
      rw [abs_of_nonneg hr_nn]; dsimp only [r]; linarith only [hs.2, hΔ']
    obtain ⟨hH_int, hH_l1, hH_eq⟩ := hsep r Δ' Q J hΔ' hQ hJ
    let W : ℝ := Real.log (4 * (J : ℝ)) + 1
    let H (ξ : ℝ) : ℂ := 𝓕 (logShiftKern r Δ' Q W) ξ
    have hq_sep (q : ℕ) (hq : q ∈ QF) :
        ‖S_int q s‖ ≤ ∫ ξ : ℝ, ‖H ξ‖ *
          ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0‖ := by
      have hq_dy : q ∈ dyadicIoc Q := (mem_filter.mp hq).1
      let g_q (ξ : ℝ) : ℂ :=
        ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0
      have hterm_int (m k j : ℕ) : Integrable (fun ξ : ℝ =>
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) := by
        split_ifs
        · have hc : Continuous (fun ξ : ℝ => η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) := by
            have hneg : ∀ ξ : ℝ, SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) =
                SwitchSqrt.eC (ξ * (-Real.log (q : ℝ))) := fun ξ => by congr 1; ring
            simp_rw [hneg]
            exact (((continuous_const.mul (continuous_eC_mul _)).mul (continuous_eC_mul _)).mul continuous_const)
          have hmeas : AEStronglyMeasurable (fun ξ : ℝ => η' k * β' m *
              (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) volume := by
            have heq : (fun ξ : ℝ => η' k * β' m *
                (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) =
                fun ξ => H ξ * (η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))) := by
              ext ξ; ring
            rw [heq]; exact hH_int.aestronglyMeasurable.mul hc.aestronglyMeasurable
          refine (hH_int.norm.const_mul (‖η' k‖ * ‖β' m‖)).mono' hmeas (Filter.Eventually.of_forall fun ξ => ?_)
          have hph : ‖FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))‖ = 1 := by
            simp only [naturalPhase_eq]; exact SwitchSqrt.norm_eC _
          simp only [norm_mul, SwitchSqrt.norm_eC, hph, mul_one]
          exact le_of_eq (by ring)
        · exact integrable_zero _ _ _
      have hS_eq : S_int q s = ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) * g_q ξ := by
        dsimp only [S_int, g_q]
        have hstep : ∀ m ∈ dyadicIoc M, ∀ k ∈ dyadicIoc K, ∀ j ∈ Finset.Icc 1 J,
            (if Nat.Coprime (d * k * m) q then
              η' k * β' m * TripleDivisor.shiftBumpHat r Δ' ((j : ℝ) / (q : ℝ)) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0) =
            ∫ ξ : ℝ, if Nat.Coprime (d * k * m) q then
              η' k * β' m * (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0 := fun m _ k _ j hj => by
          split_ifs
          · rw [hH_eq j q (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hq_dy,
              ← integral_const_mul, ← integral_mul_const]
          · simp
        calc _ = ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
                ∫ ξ : ℝ, if Nat.Coprime (d * k * m) q then
                  η' k * β' m * (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                    SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
                    FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                else 0 := sum_congr rfl fun m hm => sum_congr rfl fun k hk => sum_congr rfl fun j hj => hstep m hm k hk j hj
          _ = ∫ ξ : ℝ, ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
                if Nat.Coprime (d * k * m) q then
                  η' k * β' m * (H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                    SwitchSqrt.eC (-(ξ * Real.log (q : ℝ)))) *
                    FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                else 0 := by
              rw [integral_sum_finset' _ _ fun m _ => integrable_sum_finset' _ _ fun k _ => integrable_sum_finset' _ _ fun j _ => hterm_int m k j]
              refine sum_congr rfl fun m _ => ?_
              rw [integral_sum_finset' _ _ fun k _ => integrable_sum_finset' _ _ fun j _ => hterm_int m k j]
              refine sum_congr rfl fun k _ => ?_
              rw [integral_sum_finset' _ _ fun j _ => hterm_int m k j]
          _ = ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
                ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
                  if Nat.Coprime (d * k * m) q then
                    η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                      FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
                  else 0 := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
              simp only [mul_sum]
              refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
      rw [hS_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
    have hq_int (q : ℕ) (_hq : q ∈ QF) : Integrable (fun ξ : ℝ => ‖H ξ‖ *
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖) := by
      let g_q (ξ : ℝ) : ℂ := ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
            FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
        else 0
      have hcont : Continuous (fun ξ : ℝ => ‖g_q ξ‖) := by
        refine Continuous.norm (continuous_sum_finset' _ _ fun m _ => continuous_sum_finset' _ _ fun k _ =>
          continuous_sum_finset' _ _ fun j _ => ?_)
        split_ifs
        · exact (continuous_const.mul (continuous_eC_mul _)).mul continuous_const
        · exact continuous_const
      let M_q : ℝ := ((dyadicIoc M).card : ℝ) * ((dyadicIoc K).card : ℝ) * (J : ℝ) * (T * T)
      have hbd (ξ : ℝ) : ‖‖H ξ‖ * ‖g_q ξ‖‖ ≤ M_q * ‖H ξ‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖g_q ξ‖ ≤ ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
                if Nat.Coprime (d * k * m) q then
                  ‖η' k‖ * ‖β' m‖ * 1 * 1
                else 0 := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
                (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)))
              split_ifs
              · have hph : ‖FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))‖ = 1 := by
                  simp only [naturalPhase_eq]; exact SwitchSqrt.norm_eC _
                simp only [norm_mul, SwitchSqrt.norm_eC, hph]; exact le_rfl
              · simp
          _ ≤ ∑ _m ∈ dyadicIoc M, ∑ _k ∈ dyadicIoc K, ∑ _j ∈ Finset.Icc 1 J, (T * T) :=
              sum_le_sum fun m hm => sum_le_sum fun k hk => sum_le_sum fun _ _ => by
                split_ifs
                · simpa only [mul_one] using mul_le_mul (hη' k hk) (hβ' m hm) (norm_nonneg _) hT
                · positivity
          _ = M_q := by
              simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              dsimp only [M_q]; ring
      exact (hH_int.norm.const_mul M_q).mono' (hH_int.norm.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbd)
    calc (∑ q ∈ QF, ‖S_int q s‖)
        ≤ ∑ q ∈ QF, ∫ ξ : ℝ, ‖H ξ‖ *
            ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              if Nat.Coprime (d * k * m) q then
                η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                  FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0‖ := sum_le_sum hq_sep
      _ = ∫ ξ : ℝ, ‖H ξ‖ * ∑ q ∈ QF,
            ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              if Nat.Coprime (d * k * m) q then
                η' k * β' m * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
                  FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0‖ := by
          rw [← integral_sum_finset' _ _ hq_int]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => (mul_sum _ _ _).symm)
      _ ≤ ∫ ξ : ℝ, ‖H ξ‖ * B_pos := by
          refine integral_mono (Integrable.congr (integrable_sum_finset' _ _ hq_int)
              (Filter.Eventually.of_forall fun ξ => (mul_sum _ _ _).symm))
            (hH_int.norm.mul_const B_pos) fun ξ => ?_
          exact mul_le_mul_of_nonneg_left (hpos_bd (fun j => SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))))
            fun _ _ => (SwitchSqrt.norm_eC _).le) (norm_nonneg _)
      _ = (∫ ξ : ℝ, ‖H ξ‖) * B_pos := integral_mul_const B_pos _
      _ ≤ (C_sep * (W + 2) * (1 + (|r| + Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos :=
          mul_le_mul_of_nonneg_right hH_l1 hBpos
      _ ≤ (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos := by
          have hW_eq : W + 2 = Real.log (4 * (J : ℝ)) + 3 := by dsimp only [W]; ring
          have hW_nn : 0 ≤ Real.log (4 * (J : ℝ)) + 3 := by
            have h1 : (1 : ℝ) ≤ 4 * (J : ℝ) := by
              have hJ1R : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
              linarith only [hJ1R]
            linarith only [Real.log_nonneg h1]
          rw [hW_eq]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hBpos
          exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr_le (by positivity))) 2

  have hsum_int :
      (∑ q ∈ QF, ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖) =
      ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ q ∈ QF, ‖S_int q s‖ :=
    (intervalIntegral_sum_finset' _ _ _ _ fun q _ => (hS_cont q).norm.intervalIntegrable _ _).symm
  have hcont_sum : Continuous (fun s : ℝ => ∑ q ∈ QF, ‖S_int q s‖) :=
    continuous_sum_finset' _ _ fun q _ => (hS_cont q).norm
  have hint_const :
      (∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ q ∈ QF, ‖S_int q s‖) ≤
      (B' - A' + 4 * Δ') * ((C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos) := by
    have hmono := intervalIntegral.integral_mono_on hab_le (hcont_sum.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun s hs => hpt_s s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
  calc (∑ q ∈ QF, (1 / (q : ℝ)) *
          ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0‖)
      ≤ ∑ q ∈ QF, (1 / Q) * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖ := sum_le_sum hq_pull
    _ = (1 / Q) * ∑ q ∈ QF, ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ‖S_int q s‖ := (mul_sum _ _ _).symm
    _ = (1 / Q) * ∫ s in (A' - 2 * Δ')..(B' + 2 * Δ'), ∑ q ∈ QF, ‖S_int q s‖ := by rw [hsum_int]
    _ ≤ (1 / Q) * ((B' - A' + 4 * Δ') *
          ((C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos)) :=
        mul_le_mul_of_nonneg_left hint_const (by positivity)
    _ = ((B' - A' + 4 * Δ') / Q) *
          (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos := by ring

set_option maxHeartbeats 700000 in
private lemma conj_stage4_Mpos_eq {a : ℤ} {K M A' B' Δ' : ℝ} {q d J : ℕ} (ηt βt : ℕ → ℂ) :
    starRingEnd ℂ (((1 / (q : ℝ) : ℝ) : ℂ) * ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
      if Nat.Coprime (d * k * m) q then
        starRingEnd ℂ (ηt k) * starRingEnd ℂ (βt m) * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
          FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
      else 0) =
    ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
      if Nat.Coprime (d * k * m) q then
        ηt k * βt m * TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) *
          FactorRow.diNaturalPhase (d * k * m) q (-(a * (j : ℤ)))
      else 0 := by
  rw [map_mul, Complex.conj_ofReal]
  refine congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·) ?_
  simp only [map_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, conj_trapHat, conj_phaseInv]
  · exact map_zero _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma stage4_poisson_reduce {a : ℤ} {Q K M A' B' Δ' T C_K C₁ C_sep B_pos : ℝ}
    {d N' K_deg J : ℕ}
    (hQ : 1 ≤ Q) (hK : 0 < K) (hM : 0 < M) (hΔ' : 0 < Δ') (hA4' : 4 * Δ' ≤ A') (hAB' : A' ≤ B')
    (hBN' : B' + 5 * Δ' ≤ (N' : ℝ)) (hJ : 1 ≤ J) (hT : 0 ≤ T)
    (hCK : 0 < C_K) (hC₁ : 0 < C₁) (hCsep : 0 < C_sep) (hBpos : 0 ≤ B_pos)
    (hpoiss : ∀ (q r N : ℕ), 1 ≤ q → r < q →
      ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
        ∀ (M' : ℕ), 1 ≤ M' →
          ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), TripleDivisor.trapBumpC A B Δ (n : ℝ)) -
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                TripleDivisor.trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (r : ℝ)) / (q : ℝ))‖ ≤
            C_K * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M' : ℝ) * Δ)) ^ K_deg)
    (hcop_sum : ∀ (q N : ℕ), 1 ≤ q → ∀ (A B Δ : ℝ), 0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) →
      ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), TripleDivisor.trapBumpC A B Δ (n : ℝ)) -
        ((((Nat.totient q : ℝ) / (q : ℝ) * (B - A + 4 * Δ) : ℝ) : ℂ))‖ ≤
        C₁ * (q.divisors.card : ℝ) * ((B - A + 4 * Δ) / Δ))
    (hsep : ∀ (r Δ Q : ℝ) (J : ℕ), 0 < Δ → 1 ≤ Q → 1 ≤ J →
      let W : ℝ := Real.log (4 * (J : ℝ)) + 1
      let H (ξ : ℝ) : ℂ := 𝓕 (logShiftKern r Δ Q W) ξ
      Integrable H ∧
      (∫ ξ : ℝ, ‖H ξ‖) ≤ C_sep * (W + 2) * (1 + (|r| + Δ) * ((J : ℝ) / Q)) ^ 2 ∧
      ∀ (j q : ℕ), 1 ≤ j → j ≤ J → q ∈ dyadicIoc Q →
        TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) =
          ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))))
    (ηt βt : ℕ → ℂ) (hη : ∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ T) (hβ : ∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ T)
    (hpos_bd : ∀ (η' β' φ : ℕ → ℂ),
      (∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) → (∀ m ∈ dyadicIoc M, ‖β' m‖ ≤ T) →
      (∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖) ≤ B_pos) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖) ≤
    (8 * Q * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) +
    (4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') *
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) +
    2 * (((B' - A' + 4 * Δ') / Q) *
      (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos) := by
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hQpos : 0 < Q := by linarith only [hQ]
  have hcard_K : ((dyadicIoc K).card : ℝ) ≤ 2 * K :=
    (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
  have hcard_M : ((dyadicIoc M).card : ℝ) ≤ 2 * M :=
    (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
  have hcard_Q : (QF.card : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega))).trans
      (Nat.floor_le (by positivity))
  let M_pos (η' β' : ℕ → ℂ) (q : ℕ) : ℂ :=
    ((1 / (q : ℝ) : ℝ) : ℂ) *
      ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
            FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
        else 0
  have hper_q (q : ℕ) (hq : q ∈ QF) :
      ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖ ≤
      (4 * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) +
      (4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') * (C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ))) +
      ‖M_pos ηt βt q‖ + ‖M_pos (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) q‖ := by
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
    have hq_le : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hq).1).2).trans (Nat.floor_le (by positivity))
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqa : Nat.Coprime q a.natAbs := (mem_filter.mp hq).2
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hphi_pos.ne'
    have : NeZero q := ⟨by omega⟩
    let r₀ (u : ℕ) : ℕ := ((a : ZMod q) * (u : ZMod q)⁻¹).val
    let E1 (u : ℕ) : ℂ :=
      (∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => ℓ' % q = r₀ u), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        TripleDivisor.trapHat A' B' Δ' ((h : ℝ) / (q : ℝ)) * SwitchSqrt.eC (((h : ℝ) * (r₀ u : ℝ)) / (q : ℝ))
    let E2 : ℂ :=
      ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        ((∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => Nat.Coprime ℓ' q), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
          ((((Nat.totient q : ℝ) / (q : ℝ) * (B' - A' + 4 * Δ') : ℝ) : ℂ)))
    have hinner_decomp (u : ℕ) :
        (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (u * ℓ')) =
        if Nat.Coprime u q then
          E1 u - E2 +
          ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
            TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) * FactorRow.diNaturalPhase u q (a * (j : ℤ)) +
          ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
            TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) * FactorRow.diNaturalPhase u q (-(a * (j : ℤ)))
        else 0 := by
      split_ifs with huq
      · have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hsplit_J :
            (∑ h ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
              TripleDivisor.trapHat A' B' Δ' ((h : ℝ) / (q : ℝ)) * SwitchSqrt.eC (((h : ℝ) * (r₀ u : ℝ)) / (q : ℝ))) =
            (((B' - A' + 4 * Δ' : ℝ) : ℂ)) +
            (∑ j ∈ Finset.Icc 1 J,
              TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) * FactorRow.diNaturalPhase u q (a * (j : ℤ))) +
            (∑ j ∈ Finset.Icc 1 J,
              TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) * FactorRow.diNaturalPhase u q (-(a * (j : ℤ)))) := by
          rw [← Finset.add_sum_erase _ _ h0_mem]
          have hzero_term : TripleDivisor.trapHat A' B' Δ' (((0 : ℤ) : ℝ) / (q : ℝ)) *
              SwitchSqrt.eC ((((0 : ℤ) : ℝ) * (r₀ u : ℝ)) / (q : ℝ)) = (((B' - A' + 4 * Δ' : ℝ) : ℂ)) := by
            simp only [Int.cast_zero, zero_div, zero_mul, SwitchSqrt.eC_zero, mul_one, TripleDivisor.trapHat_zero]
          rw [hzero_term, add_assoc]
          congr 1
          have hpart : (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0 =
              (Finset.Icc 1 J).image (fun j : ℕ => (j : ℤ)) ∪ (Finset.Icc 1 J).image (fun j : ℕ => -(j : ℤ)) := by
            ext h; simp only [mem_erase, mem_Icc, mem_union, mem_image]
            constructor
            · rintro ⟨hne, hlo, hhi⟩
              by_cases hpos : 0 < h
              · left; refine ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
              · right; refine ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩
            · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
          have hdisj : Disjoint ((Finset.Icc 1 J).image (fun j : ℕ => (j : ℤ)))
              ((Finset.Icc 1 J).image (fun j : ℕ => -(j : ℤ))) :=
            Finset.disjoint_left.mpr fun h h1 h2 => by
              obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp h1
              obtain ⟨j₂, hj₂, heq⟩ := mem_image.mp h2
              have := (mem_Icc.mp hj₁).1; have := (mem_Icc.mp hj₂).1; omega
          rw [hpart, sum_union hdisj,
            sum_image (g := fun j : ℕ => (j : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
            sum_image (g := fun j : ℕ => -(j : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine sum_congr rfl fun j _ => ?_
            have h := eC_poisson_eq_phaseInv (a := a) (u := u) hq1 (j : ℤ)
            rw [Int.cast_natCast] at h; dsimp only [r₀]; rw [Int.cast_natCast, h]
          · refine sum_congr rfl fun j _ => ?_
            have h := eC_poisson_eq_phaseInv (a := a) (u := u) hq1 (-(j : ℤ))
            rw [Int.cast_neg, Int.cast_natCast, mul_neg] at h
            dsimp only [r₀]; rw [Int.cast_neg, Int.cast_natCast, neg_div, h]
        have hmain_cancel : ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            ((((Nat.totient q : ℝ) / (q : ℝ) * (B' - A' + 4 * Δ') : ℝ) : ℂ)) =
            ((1 / (q : ℝ) : ℝ) : ℂ) * (((B' - A' + 4 * Δ' : ℝ) : ℂ)) := by
          push_cast; field_simp [hphi_ne]
        have hap_eq : (∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (u * ℓ')) =
            (∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => ℓ' % q = r₀ u), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) -
            ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
              (∑ ℓ' ∈ (Finset.Icc 1 N').filter (fun ℓ' => Nat.Coprime ℓ' q), TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ)) := by
          rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun ℓ' _ => ?_
          unfold apWeightC apWeightR
          have hdvd_iff : ((q : ℤ) ∣ ((u * ℓ' : ℕ) : ℤ) - a) ↔ ℓ' % q = r₀ u :=
            (dvd_mul_sub_iff_mod_eq (a := a) (ℓ := ℓ') hq1 huq).1
          have hcop_iff : Nat.Coprime (u * ℓ') q ↔ Nat.Coprime ℓ' q :=
            ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => huq.mul_left h⟩
          simp only [hcop_iff, hdvd_iff]; split_ifs <;> push_cast <;> ring
        dsimp only [E1, E2]
        rw [hap_eq, hsplit_J, mul_sub, hmain_cancel]; ring
      · exact sum_eq_zero fun ℓ' _ => by rw [apWeightC_mul_eq_zero_of_not_coprime hqa huq, mul_zero]

    have hsum_eq : smoothTruncSum a q d N' K M A' B' Δ' ηt βt =
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E1 (d * k * m) else 0) -
        (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E2 else 0) +
        M_pos ηt βt q +
        starRingEnd ℂ (M_pos (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) q) := by
      unfold smoothTruncSum M_pos
      have hpull : ∀ k m, (∑ ℓ' ∈ Finset.Icc 1 N',
            ηt k * βt m * TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ')) =
          (ηt k * βt m) * ∑ ℓ' ∈ Finset.Icc 1 N', TripleDivisor.trapBumpC A' B' Δ' (ℓ' : ℝ) * apWeightC a q (d * k * m * ℓ') :=
        fun k m => by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      simp_rw [hpull, hinner_decomp]
      rw [conj_stage4_Mpos_eq]
      let P_pos (u : ℕ) : ℂ := ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
        TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) * FactorRow.diNaturalPhase u q (a * (j : ℤ))
      let P_neg (u : ℕ) : ℂ := ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
        TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) * FactorRow.diNaturalPhase u q (-(a * (j : ℤ)))
      have hswap1 :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
            ηt k * βt m * if Nat.Coprime (d * k * m) q then
              E1 (d * k * m) - E2 + P_pos (d * k * m) + P_neg (d * k * m)
            else 0) =
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E1 (d * k * m) else 0) -
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E2 else 0) +
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * P_pos (d * k * m) else 0) +
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * P_neg (d * k * m) else 0) := by
        simp only [← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      have hPpos_eq :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * P_pos (d * k * m) else 0) =
          ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              ηt k * βt m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
                FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0 := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [P_pos]; rw [mul_sum]
        split_ifs
        · rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
        · simp
      have hPneg_eq :
          (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * P_neg (d * k * m) else 0) =
          ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              ηt k * βt m * TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) *
                FactorRow.diNaturalPhase (d * k * m) q (-(a * (j : ℤ)))
            else 0 := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [P_neg]; rw [mul_sum]
        split_ifs
        · rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
        · simp
      change _ = _
      rw [show (∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
            ηt k * βt m * if Nat.Coprime (d * k * m) q then
              E1 (d * k * m) - E2 +
              ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
                TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ)) +
              ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 J,
                TripleDivisor.trapHat A' B' Δ' (-((j : ℝ) / (q : ℝ))) * FactorRow.diNaturalPhase (d * k * m) q (-(a * (j : ℤ)))
            else 0) =
          ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
            ηt k * βt m * if Nat.Coprime (d * k * m) q then
              E1 (d * k * m) - E2 + P_pos (d * k * m) + P_neg (d * k * m)
            else 0 from rfl]
      rw [hswap1, hPpos_eq, hPneg_eq]
    have hE1_bd (u : ℕ) : ‖E1 u‖ ≤ C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg := by
      have h := hpoiss q (r₀ u) N' hq1 (ZMod.val_lt _) A' B' Δ' hΔ' hA4' hAB' hBN' J hJ
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hq_le (by positivity)) K_deg) (by positivity))
    have hE2_bd : ‖E2‖ ≤ (C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * ((B' - A' + 4 * Δ') / Δ') := by
      dsimp only [E2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hcop_sum q N' hq1 A' B' Δ' hΔ' hA4' hAB' hBN') (by positivity)).trans_eq (by ring)
    have hS1_le : ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E1 (d * k * m) else 0‖ ≤
        4 * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg := by
      calc _ ≤ ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
              (T * T * (C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k hk => (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
              split_ifs
              · rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hη k hk) (hβ m hm) (norm_nonneg _) hT) (hE1_bd _) (norm_nonneg _) (by positivity)
              · rw [norm_zero]; positivity))
        _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) *
              (T * T * (C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg)) := by
            simp only [sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * K) * (2 * M) * (T * T * (C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcard_K hcard_M (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    have hS2_le : ‖∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M, if Nat.Coprime (d * k * m) q then ηt k * βt m * E2 else 0‖ ≤
        4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') * (C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) := by
      calc _ ≤ ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
              (T * T * ((C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * ((B' - A' + 4 * Δ') / Δ'))) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k hk => (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
              split_ifs
              · rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hη k hk) (hβ m hm) (norm_nonneg _) hT) hE2_bd (norm_nonneg _) (by positivity)
              · rw [norm_zero]; positivity))
        _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) *
              (T * T * ((C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * ((B' - A' + 4 * Δ') / Δ'))) := by
            simp only [sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * K) * (2 * M) * (T * T * ((C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) * ((B' - A' + 4 * Δ') / Δ'))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcard_K hcard_M (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    rw [hsum_eq]
    have htri4 : ∀ w₁ w₂ w₃ w₄ : ℂ, ‖w₁ - w₂ + w₃ + w₄‖ ≤ ‖w₁‖ + ‖w₂‖ + ‖w₃‖ + ‖w₄‖ := fun w₁ w₂ w₃ w₄ =>
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    refine (htri4 _ _ _ _).trans ?_
    rw [Complex.norm_conj]
    linarith only [hS1_le, hS2_le]
  have hM_norm (η' β' : ℕ → ℂ) (q : ℕ) :
      ‖M_pos η' β' q‖ = (1 / (q : ℝ)) *
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * TripleDivisor.trapHat A' B' Δ' ((j : ℝ) / (q : ℝ)) *
              FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖ := by
    dsimp only [M_pos]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hM1 := stage4_pos_freq_sep_le hQ hΔ' hA4' hAB' hJ hT hCsep hBpos hsep ηt βt hη hβ
    (fun φ hφ => hpos_bd ηt βt φ hη hβ hφ)
  have hηc : ∀ k ∈ dyadicIoc K, ‖starRingEnd ℂ (ηt k)‖ ≤ T := fun k hk => by rw [Complex.norm_conj]; exact hη k hk
  have hβc : ∀ m ∈ dyadicIoc M, ‖starRingEnd ℂ (βt m)‖ ≤ T := fun m hm => by rw [Complex.norm_conj]; exact hβ m hm
  have hM2 := stage4_pos_freq_sep_le hQ hΔ' hA4' hAB' hJ hT hCsep hBpos hsep
    (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) hηc hβc
    (fun φ hφ => hpos_bd (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) φ hηc hβc hφ)
  calc (∑ q ∈ QF, ‖smoothTruncSum a q d N' K M A' B' Δ' ηt βt‖)
      ≤ ∑ q ∈ QF,
          ((4 * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) +
           (4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') * (C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ))) +
           ‖M_pos ηt βt q‖ + ‖M_pos (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) q‖) :=
        sum_le_sum hper_q
    _ = (QF.card : ℝ) * (4 * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) +
        (4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') * ∑ q ∈ QF, C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) +
        (∑ q ∈ QF, ‖M_pos ηt βt q‖) +
        (∑ q ∈ QF, ‖M_pos (fun k => starRingEnd ℂ (ηt k)) (fun m => starRingEnd ℂ (βt m)) q‖) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ (8 * Q * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) +
        (4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') * ∑ q ∈ QF, C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) +
        2 * (((B' - A' + 4 * Δ') / Q) *
          (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos) := by
        have h1 : (QF.card : ℝ) * (4 * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg) ≤
            8 * Q * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg :=
          (mul_le_mul_of_nonneg_right hcard_Q (by positivity)).trans_eq (by ring)
        simp_rw [hM_norm]
        linarith only [h1, hM1, hM2]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma stage4_cs_to_smooth_sq {a : ℤ} {Q K M T : ℝ} {d J : ℕ}
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hT : 0 ≤ T)
    (η' β' φ : ℕ → ℂ) (hβ' : ∀ m ∈ dyadicIoc M, ‖β' m‖ ≤ T) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * β' m * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
        else 0‖) ≤
    T * Real.sqrt (4 * Q * M) *
      Real.sqrt (∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
        FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m *
          ‖∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
            else 0‖ ^ 2) := by
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  let G (q m : ℕ) : ℂ :=
    ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
      if Nat.Coprime (d * k * m) q then
        η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
      else 0
  have hQpos : 0 < Q := by linarith only [hQ]
  have hMpos : 0 < M := by linarith only [hM]
  have hstep1 :
      (∑ q ∈ QF, ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * β' m * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
        else 0‖) ≤
      T * ∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    have hpull : (∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0) =
        ∑ m ∈ dyadicIoc M, β' m * G q m := by
      refine sum_congr rfl fun m _ => ?_
      dsimp only [G]; simp only [mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hpull, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hβ' m hm) (norm_nonneg _)
  have hcs :
      (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖) ≤
      Real.sqrt (4 * Q * M) * Real.sqrt (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (QF ×ˢ dyadicIoc M) (fun _ => (1 : ℝ)) (fun x => ‖G x.1 x.2‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul,
      Finset.sum_product] at h1
    have hcard_Q : (QF.card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((card_filter_le _ _).trans (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega))).trans
        (Nat.floor_le (by positivity))
    have hcard_M : ((dyadicIoc M).card : ℝ) ≤ 2 * M :=
      (Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))
    have hcard_prod : (QF.card : ℝ) * ((dyadicIoc M).card : ℝ) ≤ 4 * Q * M :=
      (mul_le_mul hcard_Q hcard_M (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖) ^ 2 ≤
        (4 * Q * M) * (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_right hcard_prod (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h2
  have hmaj :
      (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ ^ 2) ≤
      ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
        FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m * ‖G q m‖ ^ 2 := by
    have hsubQ : QF ⊆ Finset.Icc 1 ⌈5 * Q⌉₊ := fun q hq => by
      have hq_dy := (mem_filter.mp hq).1
      have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq_dy).1; omega
      have hq2 : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (mem_Ioc.mp hq_dy).2).trans (Nat.floor_le (by positivity))
      have hceil : 5 * Q ≤ (⌈5 * Q⌉₊ : ℝ) := Nat.le_ceil (5 * Q)
      have hq_c : (q : ℝ) ≤ (⌈5 * Q⌉₊ : ℝ) := hq2.trans (by linarith only [hQpos, hceil])
      exact mem_Icc.mpr ⟨hq1, by exact_mod_cast hq_c⟩
    have hsubM : dyadicIoc M ⊆ Finset.Icc 1 ⌈5 * M⌉₊ := fun m hm => by
      have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
      have hm2 : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
      have hceil : 5 * M ≤ (⌈5 * M⌉₊ : ℝ) := Nat.le_ceil (5 * M)
      have hm_c : (m : ℝ) ≤ (⌈5 * M⌉₊ : ℝ) := hm2.trans (by linarith only [hMpos, hceil])
      exact mem_Icc.mpr ⟨hm1, by exact_mod_cast hm_c⟩
    calc (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ ^ 2)
        = ∑ q ∈ QF, ∑ m ∈ dyadicIoc M,
            FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m * ‖G q m‖ ^ 2 := by
          refine sum_congr rfl fun q hq => sum_congr rfl fun m hm => ?_
          have hq_dy := (mem_filter.mp hq).1
          have hq_lo : Q ≤ (q : ℝ) := ((Nat.floor_lt hQpos.le).mp (mem_Ioc.mp hq_dy).1).le
          have hq_hi : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (mem_Ioc.mp hq_dy).2).trans (Nat.floor_le (by positivity))
          have hm_lo : M ≤ (m : ℝ) := ((Nat.floor_lt hMpos.le).mp (mem_Ioc.mp hm).1).le
          have hm_hi : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
          rw [FouvryCells.spectralWeight_full hQpos q hq_lo hq_hi,
            FouvryCells.spectralWeight_full hMpos m hm_lo hm_hi, one_mul, one_mul]
      _ ≤ ∑ q ∈ QF, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
            FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m * ‖G q m‖ ^ 2 :=
          sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg hsubM fun m _ _ =>
            mul_nonneg (mul_nonneg (FouvryCells.spectralWeight_bounds Q q).1
              (FouvryCells.spectralWeight_bounds M m).1) (sq_nonneg _)
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
            FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m * ‖G q m‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsubQ fun q _ _ => sum_nonneg fun m _ =>
            mul_nonneg (mul_nonneg (FouvryCells.spectralWeight_bounds Q q).1
              (FouvryCells.spectralWeight_bounds M m).1) (sq_nonneg _)
  calc _ ≤ T * (Real.sqrt (4 * Q * M) * Real.sqrt (∑ q ∈ QF, ∑ m ∈ dyadicIoc M, ‖G q m‖ ^ 2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hcs hT)
    _ ≤ T * (Real.sqrt (4 * Q * M) * Real.sqrt (∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m * ‖G q m‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmaj) (Real.sqrt_nonneg _)) hT
    _ = _ := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma stage4_expand_diag_offdiag {a : ℤ} {Q K M : ℝ} {d J : ℕ}
    (η' φ : ℕ → ℂ) :
    let P := (dyadicIoc K ×ˢ Finset.Icc 1 J) ×ˢ (dyadicIoc K ×ˢ Finset.Icc 1 J)
    let term (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
      (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
        ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
          if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
            (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
              FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
              starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
          else 0
    (∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
      FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m *
        ‖∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
          else 0‖ ^ 2) ≤
    ‖∑ x ∈ P.filter (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1), term x‖ +
    ‖∑ x ∈ P.filter (fun x => x.2.2 * x.1.1 ≠ x.1.2 * x.2.1), term x‖ := by
  intro P term
  let S_real : ℝ := ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
    FouvryCells.spectralWeight Q q * FouvryCells.spectralWeight M m *
      ‖∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
        else 0‖ ^ 2
  have hS_eq : (S_real : ℂ) = ∑ x ∈ P, term x := by
    dsimp only [S_real]
    push_cast
    have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq]
    have hinner (q m : ℕ) :
        (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
          ((∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              if Nat.Coprime (d * k * m) q then
                η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0) *
            starRingEnd ℂ (∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
              if Nat.Coprime (d * k * m) q then
                η' k * φ j * FactorRow.diNaturalPhase (d * k * m) q (a * (j : ℤ))
              else 0)) =
        ∑ x ∈ P,
          (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
            if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
              (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
            else 0 := by
      dsimp only [P]
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun k₁ _ => sum_congr rfl fun j₁ _ => sum_congr rfl fun k₂ _ => sum_congr rfl fun j₂ _ => ?_
      by_cases h1 : Nat.Coprime (d * k₁ * m) q <;> by_cases h2 : Nat.Coprime (d * k₂ * m) q
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), map_mul, map_mul]; ring
      · have h12 : ¬(Nat.Coprime (d * k₁ * m) q ∧ Nat.Coprime (d * k₂ * m) q) := fun h => h2 h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h12),
          map_zero]; ring
      · have h12 : ¬(Nat.Coprime (d * k₁ * m) q ∧ Nat.Coprime (d * k₂ * m) q) := fun h => h1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h12)]; ring
      · have h12 : ¬(Nat.Coprime (d * k₁ * m) q ∧ Nat.Coprime (d * k₂ * m) q) := fun h => h1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h12)]; ring
    simp_rw [hinner]
    rw [sum_comm]
    have hswap : (∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊, ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ x ∈ P,
          (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
            if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
              (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
            else 0) =
        ∑ x ∈ P, term x := by
      have h1 : ∀ m, (∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ x ∈ P,
            (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
              if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
                (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                  FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                  starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
              else 0) =
          ∑ x ∈ P, ∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊,
            (η' x.1.1 * φ x.1.2 * starRingEnd ℂ (η' x.2.1 * φ x.2.2)) *
              if Nat.Coprime (d * x.1.1 * m) q ∧ Nat.Coprime (d * x.2.1 * m) q then
                (FouvryCells.spectralWeight Q q : ℂ) * (FouvryCells.spectralWeight M m : ℂ) *
                  FactorRow.diNaturalPhase (d * x.1.1 * m) q (a * (x.1.2 : ℤ)) *
                  starRingEnd ℂ (FactorRow.diNaturalPhase (d * x.2.1 * m) q (a * (x.2.2 : ℤ)))
              else 0 := fun _ => sum_comm
      simp_rw [h1]; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [term]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    exact hswap
  have hS_nn : 0 ≤ S_real :=
    sum_nonneg fun q _ => sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (FouvryCells.spectralWeight_bounds Q q).1
        (FouvryCells.spectralWeight_bounds M m).1) (sq_nonneg _)
  have hnorm_eq : S_real = ‖(S_real : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
  change S_real ≤ _
  rw [hnorm_eq, hS_eq, ← sum_filter_add_sum_filter_not P (fun x => x.2.2 * x.1.1 = x.1.2 * x.2.1)]
  exact norm_add_le _ _

end
end MaynardReduction.TripleSmooth
