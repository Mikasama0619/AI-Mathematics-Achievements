import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Arithmetic port of Anon16Fermat5p13 A012 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part012 by bangbangcow. -/
namespace Fermat517.Field
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]

theorem principal_of_small_element {I : Ideal (𝓞 K)} (a : 𝓞 K) (ha : a ∈ I)
    (hpos : 0 < (Algebra.norm ℤ a).natAbs)
    (hsmall : (Algebra.norm ℤ a).natAbs ≤ I.absNorm) : Submodule.IsPrincipal I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have heq : (Algebra.norm ℤ a).natAbs = I.absNorm * J.absNorm := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have hi : 0 < I.absNorm := lt_of_lt_of_le hpos hsmall
  have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (by
    intro h
    rw [heq, h, mul_zero] at hpos
    exact (lt_irrefl _ hpos))
  have hup : J.absNorm ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hi
    rw [← heq,mul_one]
    exact hsmall
  have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [htop, ← Ideal.one_eq_top, mul_one] at hJ
  exact ⟨a,hJ.symm⟩

theorem bound_seventeen (hd : finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16) :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) < 21866251 := by
  have hc : nrComplexPlaces K ≤ 8 := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hp : (4 / π) ^ nrComplexPlaces K ≤ (4 / (3.141592 : ℝ)) ^ 8 := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : 1 ≤ 4 / (3.141592 : ℝ)) hc)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d6.le
  have hs : Real.sqrt |(discr K : ℝ)| ≤ 7363016895471 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    have hl : |(discr K : ℝ)| ≤ 17^17*2^16 := by exact_mod_cast hD
    exact hl.trans (by norm_num)
  rw [hd]
  refine lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]

theorem class_one_of_certificates (hd : finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (h : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P.absNorm ≤ 21866250 →
      ∃ a ∈ P, 0 < (Algebra.norm ℤ a).natAbs ∧ (Algebra.norm ℤ a).natAbs ≤ P.absNorm) :
    NumberField.classNumber K = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 21866251 := hN.trans_lt (bound_seventeen hd hD)
  have hn : (I : Ideal (𝓞 K)).absNorm < 21866251 := by exact_mod_cast hlt
  obtain ⟨a,ha,hpos,hsmall⟩ := h I hne hI (Nat.le_of_lt_succ hn)
  exact principal_of_small_element a ha hpos hsmall
end Fermat517.Field
