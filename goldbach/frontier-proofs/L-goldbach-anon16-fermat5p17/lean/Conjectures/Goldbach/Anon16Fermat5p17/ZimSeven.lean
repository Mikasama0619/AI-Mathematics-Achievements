import Conjectures.Goldbach.Anon16Fermat5p17.ZimSix
import Conjectures.Goldbach.Anon16Fermat5p17.Sel012
import Mathlib.RingTheory.Ideal.IsPrincipal

/- Adapted under Apache 2.0 from FurioLombardo.M2.ZimmertNum,
   FurioLombardo.M2.ZimmertBound, and Mathlib.NumberTheory.NumberField.ClassNumber.
   New constants and signature comparison for X^17 - 2. -/
namespace Fermat517.Field
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
open FurioLombardo.M2

theorem seventeen_S2 :
    zimmertS2 1 8 (1 / 2) (1 / 12) = 17 * Real.eulerMascheroniConstant - π / 2
      + 50 * Real.log 2 + 9 * Real.log π - 184 / 5 + Real.log (207 / 143) := by
  unfold zimmertS2
  rw [show ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, logDerivGamma_three_quarters,
    logDerivGamma_three_halves, Real.Gamma_one, log_Gamma_three_halves,
    show (1 + (1 / 12 : ℝ)⁻¹) * ((1 + (1 / 2 : ℝ)⁻¹) ^ 2)⁻¹ * (1 + (2 * (1 / 2) - 1 / 12)⁻¹)⁻¹
      = (207 / 143 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_one]
  push_cast
  ring

theorem seventeen_signature {r s : ℕ} (hd : r+2*s=17) :
    zimmertS2 1 8 (1 / 2) (1 / 12) ≤ zimmertS2 r s (1 / 2) (1 / 12) := by
  let A := -logDerivGamma ((1 + 1 / 2) / 2) - Real.log (Real.Gamma (1 / 2 + 1 / 2))
        + Real.log (Real.Gamma (1 + 1 / 2)) + Real.log π / 2
  let B := -2 * logDerivGamma (1 + 1 / 2) + 2 * Real.log 2 + Real.log (1 / 2 + 1 / 2) + Real.log π
  have hab : 0 ≤ 2*A-B := by
    unfold A B
    rw [show ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, logDerivGamma_three_quarters,
      logDerivGamma_three_halves, Real.Gamma_one, log_Gamma_three_halves, Real.log_one]
    linarith [log_pi_ge, Real.pi_lt_d6]
  have hs : (s:ℝ) ≤ 8 := by exact_mod_cast (show s ≤ 8 by omega)
  have hr : (r:ℝ)+2*s=17 := by exact_mod_cast hd
  unfold zimmertS2
  rw [sub_le_sub_iff_right, sub_le_sub_iff_right]
  simp only [Nat.cast_one,Nat.cast_ofNat]
  apply sub_nonneg.mp
  have hx : (r*A+s*B)-(1*A+8*B) = (8-(s:ℝ))*(2*A-B) := by linear_combination A*hr
  exact hx.symm ▸ mul_nonneg (sub_nonneg.mpr hs) hab

theorem log_seventeen_le : Real.log 17 ≤ 4 * Real.log 2 + 1 / 16 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 17 / 16 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),show (16:ℝ) = 2 ^ 4 by norm_num,Real.log_pow] at h
  push_cast at h
  linarith

theorem log_seventeen_discr :
    Real.log (Real.sqrt (17 ^ 17 * 2 ^ 16)) = 17 / 2 * Real.log 17 + 8 * Real.log 2 := by
  rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  push_cast
  ring

theorem log_seventeen_cap : Real.log 393216 = 17 * Real.log 2 + Real.log 3 := by
  rw [show (393216 : ℝ) = 2 ^ 17 * 3 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

theorem seventeen_S2_ge :
    Real.log (Real.sqrt (17 ^ 17 * 2 ^ 16)) - Real.log 393216 ≤ zimmertS2 1 8 (1 / 2) (1 / 12) := by
  rw [seventeen_S2, log_seventeen_discr, log_seventeen_cap]
  have h17 := log_seventeen_le
  have hπ := log_pi_ge
  have hr := log_ratio_ge
  have hγ := eulerMascheroniConstant_ge
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have hpi := Real.pi_lt_d6
  linarith

variable {K : Type*} [Field K] [NumberField K]

theorem seventeen_class_bound (hd : finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (I : Ideal (𝓞 K)).absNorm ≤ 393216 := by
  obtain ⟨I,hI,hS⟩ := Zimmert.zimmert_satz2_half C (α:=1/12) (by norm_num) (by norm_num)
  refine ⟨I,hI,?_⟩
  have hnum := seventeen_S2_ge.trans (seventeen_signature ((card_add_two_mul_card_eq_rank K).trans hd))
  have hN0 : 0 < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have hd0 : 0 < |(discr K : ℝ)| := by
    rw [abs_pos]; exact_mod_cast discr_ne_zero K
  have hdR : |(discr K : ℝ)| ≤ 17 ^ 17 * 2 ^ 16 := by
    have h1 : ((|discr K| : ℤ) : ℝ) ≤ ((17 ^ 17 * 2 ^ 16 : ℤ) : ℝ) := Int.cast_le.mpr hD
    rw [Int.cast_abs] at h1
    exact_mod_cast h1
  have hsq0 : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.mpr hd0
  have hlog : Real.log (Real.sqrt |(discr K : ℝ)|) ≤ Real.log (Real.sqrt (17 ^ 17 * 2 ^ 16)) :=
    Real.log_le_log hsq0 (Real.sqrt_le_sqrt hdR)
  rw [Real.log_div hsq0.ne' hN0.ne'] at hS
  have hle : Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ Real.log 393216 := by
    exact (sub_le_sub_iff_left _).mp ((hnum.trans hS).trans (sub_le_sub hlog le_rfl))
  have := (Real.log_le_log_iff hN0 (by norm_num)).mp hle
  exact_mod_cast this

theorem class_one_of_small_certificates (hd : finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (h : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P.absNorm ≤ 393216 →
      ∃ a ∈ P, 0 < (Algebra.norm ℤ a).natAbs ∧ (Algebra.norm ℤ a).natAbs ≤ P.absNorm) :
    NumberField.classNumber K = 1 := by
  rw [classNumber, Fintype.card_eq_one_iff]
  refine ⟨1, fun C ↦ ?_⟩
  obtain ⟨I, rfl, hI⟩ := seventeen_class_bound hd hD C
  rw [ClassGroup.mk0_eq_one_iff, ← mem_isPrincipalSubmonoid_iff,
    ← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
  refine Submonoid.multiset_prod_mem _ _ (fun J hJ ↦ mem_isPrincipalSubmonoid_iff.mp ?_)
  by_cases hJ0 : J = 0
  · simpa [hJ0] using! bot_isPrincipal
  have hP : J.IsPrime := ((mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ).1
  have hN : J.absNorm ≤ 393216 := by
    exact (Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I) <|
      absNorm_dvd_absNorm_of_le <| le_of_dvd <|
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hJ).trans hI
  obtain ⟨a,ha,hpos,hsmall⟩ := h J hJ0 hP hN
  exact principal_of_small_element a ha hpos hsmall

end Fermat517.Field
