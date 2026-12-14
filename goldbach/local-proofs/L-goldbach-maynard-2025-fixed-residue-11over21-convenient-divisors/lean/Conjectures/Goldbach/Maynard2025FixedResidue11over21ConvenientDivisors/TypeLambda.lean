import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VaughanRough
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZhangLone

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TypeIIPart4 and TypeIIPart5.lean, Apache-2.0. Restriction of the prime tensor to one, two, or three axes
using the private large-factor and paired Zhang kernels. Uses the
unconditional SW leaf and shifts the prime-power error to the new
per-product estimate on the smaller support.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem basicTypeII_one_prime

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C₁, hC1Pos, X₁, hX1_16, hT1⟩ := vaughan_term1_le ha hε hA hB0 hc1 hc12
  obtain ⟨C₂, hC2Pos, X₂, hX2_16, hT2⟩ := vaughan_term2_le ha hε hA hB0 hc1 hc12
  obtain ⟨C₃, hC3Pos, X₃, hX3_16, hT3⟩ := vaughan_term3_le ha hε hA hB0 hc1 hc12
  obtain ⟨C_pp, hCppPos, X_pp, hXpp_16, hPP⟩ := basicTypeII_prime_power_err_le (a := a) hε hA hB0 hc1 hc12

  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 2) ∧ (4 : ℝ) < x ^ ((3 : ℝ) / 8) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_gt_atTop (4 : ℝ)
    filter_upwards [hLL, h4, eventually_ge_atTop (16 : ℝ)] with x hll h4x hx16
    refine ⟨?_, h4x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨X_z, hXz⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max X₁ X₂) (max (max X₃ X_pp) (max 16 X_z))
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := C₁ + C₂ + C₃ + C_pp
  let C_small : ℝ := 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge4 : 4 ≤ N := (by
    have h1 := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h16] : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2)).trans hNge12
  by_cases hxBig : X₀ ≤ x
  · have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxBig)
    have hx3 : X₃ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    have hxPP : X_pp ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    obtain ⟨hzLt, h4_38⟩ := hXz x ((le_max_right 16 X_z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hxBig)))
    let S_Q := ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) ×ˢ
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    let w : (ℕ × ℕ) → ℕ → ℂ := fun qq n => ∑ m ∈ dyadicIoc M, β m * apWeightC a (qq.1 * qq.2) (n * m)

    have hPrEq : ∀ qq : ℕ × ℕ,
        (∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, w qq p) =
        ∑ n ∈ Finset.Icc L' U', ((1 / Real.log (n : ℝ) : ℝ) : ℂ) *
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) := fun qq => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hpr : n.Prime
      · have hlogPosN : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        simp only [hpr, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        have hne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogPosN.ne'
        simp only [one_div, Complex.ofReal_inv]
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · simp only [hpr, ↓reduceIte, mul_zero]
    rw [← Finset.sum_product']
    dsimp only [w] at hPrEq
    simp_rw [hPrEq]
    have hU_lt_L' : ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊ < L' := by
      have h1 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith)]; norm_num
      have h4N : 4 * N ^ ((1 : ℝ) / 4) < N := by
        nlinarith only [h1, h4_38, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      have hL'gt : N < (L' : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast hL'
        linarith [Nat.lt_floor_add_one N]
      exact_mod_cast ((Nat.floor_le (by positivity)).trans_lt (h4N.trans hL'gt))

    have hPref : ∀ v ∈ Finset.Icc L' U',
        (∑ qq ∈ S_Q, ‖∑ n ∈ Finset.Icc L' v,
          if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0‖) ≤
        C_big * x / (Real.log x) ^ A := by
      intro v hv
      have hvU' : v ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp hv).2.trans hU'
      let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
      have hSplitV : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) =
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) -
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) := fun qq => by
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtN : N < (n : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hn).1)
          linarith [Nat.lt_floor_add_one N]
        by_cases hpr : n.Prime
        · have hR : IsRoughGt (z0Param x) n := fun p hp hpn => by
            rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpn]; linarith only [hzLt, hNge12, hnGtN]
          simp only [hpr, hR, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
        · by_cases hlam : ArithmeticFunction.vonMangoldt n = 0
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
              Complex.ofReal_zero, ite_self, zero_mul, sub_self]
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte, sub_self]
      have hVaugh : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) =
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w qq n) -
          (∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w qq n) +
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w qq n) := fun qq => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtU : U < n := lt_of_lt_of_le hU_lt_L' (Finset.mem_Icc.mp hn).1
        have hId := congrArg (Complex.ofReal : ℝ → ℂ) (rough_vaughan_identity (z0Param x) U U n hnGtU)
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
          apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_intCast] at hId
        rw [hId]; ring
      dsimp only [S_Q]; rw [Finset.sum_product]
      have hTri : ∀ q₁ q₂ : ℕ,
          ‖∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w (q₁, q₂) n else 0‖ ≤
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n‖ := fun q₁ q₂ => by
        rw [hSplitV (q₁, q₂), hVaugh (q₁, q₂)]
        have h1 := norm_sub_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n) +
           (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n)
        have h2 := norm_add_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        have h3 := norm_sub_le
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n)
          (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        linarith only [h1, h2, h3]
      have hB1 := hT1 x Q₁ Q₂ N M L' v β hx1 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB2 := hT2 x Q₁ Q₂ N M L' v β hx2 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB3 := hT3 x Q₁ Q₂ N M L' v β hx3 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB4 := hPP x Q₁ Q₂ N M L' v β hxPP hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri q₁ q₂
      simp only [Finset.sum_add_distrib] at hSum
      dsimp only [w] at hSum
      linarith only [hSum, hB1, hB2, hB3, hB4, show
        C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A + C₃ * x / (Real.log x) ^ A + C_pp * x / (Real.log x) ^ A =
        C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
    have hL'ge3 : 3 ≤ L' := by have : 4 ≤ ⌊N⌋₊ := Nat.le_floor hNge4; omega
    have hAbel := abel_sum_decreasing_norm_le S_Q (B := C_big * x / (Real.log x) ^ A)
      (c := fun n : ℕ => 1 / Real.log (n : ℝ))
      (by dsimp [C_big]; positivity)
      (fun n hn => one_div_nonneg.mpr (Real.log_nonneg (by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
      (fun v hv => one_div_le_one_div_of_le
        (Real.log_pos (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 1 < v by omega)))
        (Real.log_le_log (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 0 < v by omega)) (by push_cast; linarith)))
      hPref
    refine hAbel.trans ?_
    have hFacLe1 : (if L' ≤ U' then 1 / Real.log (L' : ℝ) else 0) ≤ 1 := by
      split_ifs
      · rw [div_le_one (Real.log_pos (by exact_mod_cast (show 1 < L' by omega)))]
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans (show (3 : ℝ) ≤ (L' : ℝ) by exact_mod_cast hL'ge3))
        rwa [Real.log_exp] at h2
      · norm_num
    calc
      _ ≤ 1 * (C_big * x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hFacLe1 (by dsimp [C_big]; positivity)
      _ = C_big * x / (Real.log x) ^ A := one_mul _
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
    have hX0pos : 0 < X₀ := lt_of_lt_of_le hxPos hxLt.le
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
    have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
    have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
      have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
      linarith only [h1, hQle, hxLt]
    have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hNMhi, hNge4, hM1, hc1, hc12, hxLt]
    have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
      have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
      have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
        have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
        have h1 := norm_apWeightC_le a (q₁ * q₂) r
        have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      have hCardP : (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) ≤ 2 * N := by
        have hSub : (Finset.Icc L' U').filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun p hp => by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith only [hNge4])
          exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU'⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hNge4]))
      have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
        have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hM1]))
      calc
        _ ≤ ∑ _p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M
          have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
              Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
          have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
            ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
          have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
            (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
              ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
          rw [norm_mul]
          calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
            _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
        _ = (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
        _ ≤ (2 * N) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCardP hCardM (Nat.cast_nonneg _) (by linarith only [hNge4])) (by positivity)
        _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
        _ ≤ 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
          have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
          nlinarith only [hNMhi, hnn]
    have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
      (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
          (by positivity))
    refine hSumLe.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    calc (2 * X₀) * (2 * X₀) * (8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
          = 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
      _ ≤ 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
      _ = (32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le

set_option maxHeartbeats 2100000 in
private lemma one_prime_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x Q₁ Q₂ N M : ℝ} {L' U' : ℕ} {β : ℕ → ℂ}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (hNMhi : N * M ≤ c₂ * x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊)
    (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime,
          ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
      (32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hNMhi, hN1, hM1, hc2, hxLt]
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
        8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hCardP : (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) ≤ 2 * N := by
      have hSub : (Finset.Icc L' U').filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun p hp => by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor hN1
        exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU'⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
      have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    calc
      _ ≤ ∑ _p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans h2M
        have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
          ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
        have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
        have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
          (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
            ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
        rw [norm_mul]
        calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
          _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
      _ = (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
      _ ≤ (2 * N) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCardP hCardM (Nat.cast_nonneg _) (by linarith)) (by positivity)
      _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
      _ ≤ 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
        have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
        nlinarith only [hNMhi, hnn]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
        = 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
    _ ≤ 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma two_primes_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x Q₁ Q₂ P₁ P₂ M : ℝ} {L₁ U₁ L₂ U₂ : ℕ} {β : ℕ → ℂ}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : 1 ≤ P₁) (hP2 : 1 ≤ P₂) (hM1 : 1 ≤ M) (hProdHi : P₁ * P₂ * M ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hL2 : ⌊P₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * P₂⌋₊)
    (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
      (64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1, hP2]
  have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hProdHi, hP12ge1, hM1, hc2, hxLt]
  have hCardPr : ∀ {R : ℝ} {L U : ℕ}, 1 ≤ R → ⌊R⌋₊ < L → U ≤ ⌊2 * R⌋₊ →
      (((Finset.Icc L U).filter Nat.Prime).card : ℝ) ≤ 2 * R := fun {R L U} hR hL hU => by
    have hSub : (Finset.Icc L U).filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun p hp => by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hfl : 1 ≤ ⌊R⌋₊ := Nat.le_floor hR
      exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
    have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
        16 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ _p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ _p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
              ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)))
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans h2M
        have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
          ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
        have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
        have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
          (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
            ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
        rw [norm_mul]
        calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
          _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
      _ = (((Finset.Icc L₁ U₁).filter Nat.Prime).card : ℝ) * (((Finset.Icc L₂ U₂).filter Nat.Prime).card : ℝ) *
          ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
      _ ≤ (2 * P₁) * (2 * P₂) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (hCardPr hP1 hL1 hU1) (hCardPr hP2 hL2 hU2) (Nat.cast_nonneg _) (by linarith))
            hCardM (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 16 * (P₁ * P₂ * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
      _ ≤ 16 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
        have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
        nlinarith only [hProdHi, hnn]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (16 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (16 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
        = 64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
    _ ≤ 64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma three_primes_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x Q₁ Q₂ P₁ P₂ P₃ M : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ} {β : ℕ → ℂ}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : 1 ≤ P₁) (hP2 : 1 ≤ P₂) (hP3 : 1 ≤ P₃) (hM1 : 1 ≤ M) (hProdHi : P₁ * P₂ * P₃ * M ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hL2 : ⌊P₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * P₂⌋₊)
    (hL3 : ⌊P₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * P₃⌋₊)
    (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
      (128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hP123ge1 : 1 ≤ P₁ * P₂ * P₃ := by
    have h12 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1, hP2]
    nlinarith only [h12, hP3]
  have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hProdHi, hP123ge1, hM1, hc2, hxLt]
  have hCardPr : ∀ {R : ℝ} {L U : ℕ}, 1 ≤ R → ⌊R⌋₊ < L → U ≤ ⌊2 * R⌋₊ →
      (((Finset.Icc L U).filter Nat.Prime).card : ℝ) ≤ 2 * R := fun {R L U} hR hL hU => by
    have hSub : (Finset.Icc L U).filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun p hp => by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hfl : 1 ≤ ⌊R⌋₊ := Nat.le_floor hR
      exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
    have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
        32 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ _p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ _p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
              ∑ _p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))))
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans h2M
        have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
          ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
        have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
        have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
          (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
            ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
        rw [norm_mul]
        calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
          _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
      _ = (((Finset.Icc L₁ U₁).filter Nat.Prime).card : ℝ) * (((Finset.Icc L₂ U₂).filter Nat.Prime).card : ℝ) *
          (((Finset.Icc L₃ U₃).filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) *
          (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
      _ ≤ (2 * P₁) * (2 * P₂) * (2 * P₃) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul (hCardPr hP1 hL1 hU1) (hCardPr hP2 hL2 hU2) (Nat.cast_nonneg _) (by linarith))
            (hCardPr hP3 hL3 hU3) (Nat.cast_nonneg _) (by positivity))
            hCardM (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 32 * (P₁ * P₂ * P₃ * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
      _ ≤ 32 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
        have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
        nlinarith only [hProdHi, hnn]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (32 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (32 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
        = 128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
    _ ≤ 128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem basicTypeII_two_primes

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ M : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * M → P₁ * P₂ * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ P₁ * P₂ →
        P₁ * P₂ ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw, hCswPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  let B₁ : ℝ := max B₀ 1
  obtain ⟨C_comb, hCcombPos, hBox⟩ := q1q2_combined_box_le ha hε hA (le_max_right B₀ 1) hc1 hc12 (C_SW := C_sw)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (20 * ε₁) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < 20 * ε₁)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_small : ℝ := 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_comb C_small, lt_of_lt_of_le hCcombPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ M L₁ U₁ L₂ U₂ β hx16 hReg hQlo hP1z hP2z hM1 hProdLo hProdHi hQRS hRShi
    hL1 hU1 hL2 hU2 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hP1_3 : 3 ≤ P₁ := h3_17.trans hP1_17
    have hP2_3 : 3 ≤ P₂ := h3_17.trans hP2_17
    have hP12le2x : P₁ * P₂ ≤ 2 * x := by
      have h1 : P₁ * P₂ ≤ x := hRShi.trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
            (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
      linarith
    have hP1le2x : P₁ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₁ ≤ P₁ * P₂).trans hP12le2x
    have hP2le2x : P₂ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₂ ≤ P₁ * P₂).trans hP12le2x
    have hRt4 : (4 * (P₁ * P₂)) ^ ((1 : ℝ) / 4) ≤ z1Param x ε := by
      calc (4 * (P₁ * P₂)) ^ ((1 : ℝ) / 4)
            ≤ (x ^ (20 * ε₁) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul h4eps hRShi (by positivity) (by positivity)) (by norm_num)
        _ = (x ^ ((4 : ℝ) / 7 + (35 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ = x ^ ((1 : ℝ) / 7 + (35 : ℝ) / 8 * ε₁) := by rw [← Real.rpow_mul hxPos.le]; congr 1; ring
        _ ≤ z1Param x ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let f₁ : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₁ U₁ then f₀ n else 0
    let f₂ : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₂ U₂ then f₀ n else 0
    have hDivF : ∀ L U, DivisorBounded B₁ (fun n => if n ∈ Finset.Icc L U then f₀ n else 0) := fun L U n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have h1 : ‖if n ∈ Finset.Icc L U then f₀ n else 0‖ ≤ 1 := by
        dsimp [f₀]; split_ifs <;> simp
      exact h1.trans (Real.one_le_rpow hd1 (by dsimp [B₁]; linarith [le_max_right B₀ 1]))
    have hRoughF : ∀ L U, RoughSupported (z0Param x) (fun n => if n ∈ Finset.Icc L U then f₀ n else 0) := fun L U n hne => by
      have hf0 : f₀ n ≠ 0 := by intro h0; apply hne; simp [h0]
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hf0 (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * m)) =
        ∑ r ∈ Finset.Ioc ⌊P₁⌋₊ ⌊(2 : ℝ) ^ 1 * P₁⌋₊,
          ∑ s ∈ Finset.Ioc ⌊P₂⌋₊ ⌊(2 : ℝ) ^ 1 * P₂⌋₊,
            ∑ m ∈ dyadicIoc M, f₁ r * f₂ s * β m * apWeightC a q (r * s * m) := fun q => by
      have hSub1 : (Finset.Icc L₁ U₁).filter Nat.Prime ⊆ Finset.Ioc ⌊P₁⌋₊ ⌊(2 : ℝ) ^ 1 * P₁⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL1 hlo, hhi.trans hU1⟩
      have hSub2 : (Finset.Icc L₂ U₂).filter Nat.Prime ⊆ Finset.Ioc ⌊P₂⌋₊ ⌊(2 : ℝ) ^ 1 * P₂⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL2 hlo, hhi.trans hU2⟩
      rw [← Finset.sum_subset hSub1]
      · refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        obtain ⟨hp1I, hp1Pr⟩ := Finset.mem_filter.mp hp₁
        have hp1GtZ : z0Param x < (p₁ : ℝ) := by
          have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp1I).1)
          linarith [Nat.lt_floor_add_one P₁]
        rw [← Finset.sum_subset hSub2]
        · refine Finset.sum_congr rfl fun p₂ hp₂ => Finset.sum_congr rfl fun m _ => ?_
          obtain ⟨hp2I, hp2Pr⟩ := Finset.mem_filter.mp hp₂
          have hp2GtZ : z0Param x < (p₂ : ℝ) := by
            have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp2I).1)
            linarith [Nat.lt_floor_add_one P₂]
          simp only [f₁, f₂, f₀, hp1I, hp1Pr, hp1GtZ, hp2I, hp2Pr, hp2GtZ, and_self, ↓reduceIte, one_mul]
        · intro s _ hsNot
          have h0 : f₂ s = 0 := by
            dsimp [f₂, f₀]; split_ifs with hI hP
            · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hsNot
            · rfl
            · rfl
          exact Finset.sum_eq_zero fun m _ => by simp [h0]
      · intro r _ hrNot
        have h0 : f₁ r = 0 := by
          dsimp [f₁, f₀]; split_ifs with hI hP
          · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hrNot
          · rfl
          · rfl
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h0]
    simp_rw [hSumEq]
    have hQRS2 : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ P₁ * P₂ :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by nlinarith [hReg.1, hReg.2.1])).trans hQRS
    have hRShi2 : P₁ * P₂ ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) :=
      hRShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hMain := hBox x Q₁ Q₂ P₁ P₂ M 1 1 f₁ f₂ β hx16 hReg hQlo le_rfl (by omega) le_rfl (by omega)
      hP1ge1 hP2ge1 hM1 hProdLo hProdHi hQRS2 hRShi2 (hRt4.trans hP1z) (hRt4.trans hP2z)
      (hDivF L₁ U₁) (hDivF L₂ U₂) (typeII_divisorBounded_mono (le_max_left B₀ 1) hDivβ)
      (hRoughF L₁ U₁) (hRoughF L₂ U₂)
      (fun i hi => by
        have hi0 : i = 0 := by have := Finset.mem_range.mp hi; omega
        subst hi0; rw [pow_zero, one_mul]
        exact typeII_siegelWalfiszAt_mono (le_max_right B₀ 1) (fun A' _ => ⟨(hCswPos A').le, le_rfl⟩) hP1ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₁ hx16 hP1_3 hP1_17 hP1le2x) L₁ U₁))
      (fun j hj => by
        have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
        subst hj0; rw [pow_zero, one_mul]
        exact typeII_siegelWalfiszAt_mono (le_max_right B₀ 1) (fun A' _ => ⟨(hCswPos A').le, le_rfl⟩) hP2ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₂ hx16 hP2_3 hP2_17 hP2le2x) L₂ U₂))
    exact hMain.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := two_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hDivβ
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_comb C_small := by
      have : C_small ≤ max C_comb C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem basicTypeII_three_primes

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ M : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * P₃ * M → P₁ * P₂ * P₃ * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ P₁ * P₂ * P₃ →
        P₁ * P₂ * P₃ ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                  ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun A' _ => hCswP A')
  let C_sw_tot : ℝ → ℝ := fun A' => max (C_sw_p A') (C_sw_c A')
  let B_tot : ℝ := max B₀ 2
  obtain ⟨C_comb, hCcombPos, hBox⟩ := q1q2_combined_box_le ha hε hA
    ((show (1 : ℝ) ≤ 2 by norm_num).trans (le_max_right B₀ 2)) hc1 hc12 (C_SW := C_sw_tot)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (20 * ε₁) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < 20 * ε₁)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_small : ℝ := 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_comb C_small, lt_of_lt_of_le hCcombPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ M L₁ U₁ L₂ U₂ L₃ U₃ β hx16 hReg hQlo hP1z hP2z hP3z hM1 hProdLo hProdHi hQRS hRShi
    hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP3_17 : x ^ ((1 : ℝ) / 7) ≤ P₃ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP3z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  have hP3ge1 : 1 ≤ P₃ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP3_17
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hP1_3 : 3 ≤ P₁ := h3_17.trans hP1_17
    have hP3_3 : 3 ≤ P₃ := h3_17.trans hP3_17
    have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
    have hP123leX : P₁ * P₂ * P₃ ≤ x :=
      hRShi.trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
            (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
    have hP12leX : P₁ * P₂ ≤ x := (by nlinarith only [hP12ge1, hP3ge1] : P₁ * P₂ ≤ P₁ * P₂ * P₃).trans hP123leX
    have hP1le2x : P₁ ≤ 2 * x := ((by nlinarith only [hP1ge1, hP2ge1] : P₁ ≤ P₁ * P₂).trans hP12leX).trans (by linarith)
    have hP2le2x : P₂ ≤ 2 * x := ((by nlinarith only [hP1ge1, hP2ge1] : P₂ ≤ P₁ * P₂).trans hP12leX).trans (by linarith)
    have hP3le2x : P₃ ≤ 2 * x := ((by nlinarith only [hP12ge1, hP3ge1] : P₃ ≤ P₁ * P₂ * P₃).trans hP123leX).trans (by linarith)
    have hRt4 : (4 * (P₁ * P₂ * P₃)) ^ ((1 : ℝ) / 4) ≤ z1Param x ε := by
      calc (4 * (P₁ * P₂ * P₃)) ^ ((1 : ℝ) / 4)
            ≤ (x ^ (20 * ε₁) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul h4eps hRShi (by positivity) (by positivity)) (by norm_num)
        _ = (x ^ ((4 : ℝ) / 7 + (35 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ = x ^ ((1 : ℝ) / 7 + (35 : ℝ) / 8 * ε₁) := by rw [← Real.rpow_mul hxPos.le]; congr 1; ring
        _ ≤ z1Param x ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let f_R : ℕ → ℂ := restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₀ f₀
    let f_S : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₃ U₃ then f₀ n else 0
    have hDivF0 : DivisorBounded 0 f₀ := fun n _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
    have hDivF1 : DivisorBounded 1 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
    have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hDivFR : DivisorBounded B_tot f_R := by
      have h1 := divisorBounded_restrictedConv (B₁ := 1) (B₂ := 0)
        (I₁ := Finset.Icc L₁ U₁) (I₂ := Finset.Icc L₂ U₂) (by norm_num) le_rfl
        (fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
        (fun v hv => by have := (Finset.mem_Icc.mp hv).1; omega) hDivF1 hDivF0
      exact typeII_divisorBounded_mono (show (1 : ℝ) + 0 + 1 ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2]) h1
    have hDivFS : DivisorBounded B_tot f_S := fun n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have h1 : ‖f_S n‖ ≤ 1 := by dsimp [f_S, f₀]; split_ifs <;> simp
      exact h1.trans (Real.one_le_rpow hd1 (by dsimp [B_tot]; linarith [le_max_right B₀ 2]))
    have hRoughFR : RoughSupported (z0Param x) f_R := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hRoughFS : RoughSupported (z0Param x) f_S := fun n hne => hRoughF0 n (by intro h0; apply hne; simp [f_S, h0])
    have hMemR : ∀ p₁ ∈ Finset.Icc L₁ U₁, ∀ p₂ ∈ Finset.Icc L₂ U₂,
        p₁ * p₂ ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊ := fun p₁ hp₁ p₂ hp₂ => by
      have hp1gt : P₁ < (p₁ : ℝ) := by
        have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one P₁]
      have hp2gt : P₂ < (p₂ : ℝ) := by
        have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one P₂]
      have hp1le : (p₁ : ℝ) ≤ 2 * P₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans hU1)).trans (Nat.floor_le (by linarith))
      have hp2le : (p₂ : ℝ) ≤ 2 * P₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans hU2)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · have hgt : (⌊P₁ * P₂⌋₊ : ℝ) < (p₁ * p₂ : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt (mul_lt_mul'' hp1gt hp2gt (by linarith) (by linarith))
        exact_mod_cast hgt
      · push_cast
        have hle := mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith)
        linarith only [hle, show (2 * P₁) * (2 * P₂) = (2 : ℝ) ^ 2 * (P₁ * P₂) by ring]
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * p₃ * m)) =
        ∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
          ∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊,
            ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m) := fun q => by
      have hSub3 : (Finset.Icc L₃ U₃).filter Nat.Prime ⊆ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL3 hlo, hhi.trans hU3⟩
      have hInner : ∀ r : ℕ,
          (∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊, ∑ m ∈ dyadicIoc M, f_S s * β m * apWeightC a q (r * s * m)) =
          ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m) := fun r => by
        symm
        rw [← Finset.sum_subset hSub3]
        · refine Finset.sum_congr rfl fun p₃ hp₃ => Finset.sum_congr rfl fun m _ => ?_
          obtain ⟨hp3I, hp3Pr⟩ := Finset.mem_filter.mp hp₃
          have hp3GtZ : z0Param x < (p₃ : ℝ) := by
            have : (⌊P₃⌋₊ : ℝ) + 1 ≤ (p₃ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL3 (Finset.mem_Icc.mp hp3I).1)
            linarith [Nat.lt_floor_add_one P₃]
          simp only [f_S, f₀, hp3I, hp3Pr, hp3GtZ, and_self, ↓reduceIte, one_mul]
        · intro s _ hsNot
          have h0 : f_S s = 0 := by
            dsimp [f_S, f₀]; split_ifs with hI hP
            · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hsNot
            · rfl
            · rfl
          exact Finset.sum_eq_zero fun m _ => by simp [h0]
      have hRhs :
          (∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
            ∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊,
              ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m)) =
          ∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
            f_R r * (∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← hInner r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hRhs, ← sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
        (w := fun r => ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m)) hMemR]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      rw [Finset.sum_filter]
      by_cases hp1Pr : p₁.Prime
      · have hp1GtZ : z0Param x < (p₁ : ℝ) := by
          have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
          linarith [Nat.lt_floor_add_one P₁]
        simp only [hp1Pr, ↓reduceIte]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        by_cases hp2Pr : p₂.Prime
        · have hp2GtZ : z0Param x < (p₂ : ℝ) := by
            have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
            linarith [Nat.lt_floor_add_one P₂]
          simp only [hp2Pr, ↓reduceIte, f₀, hp1Pr, hp1GtZ, hp2GtZ, and_self, mul_one, one_mul]
        · simp only [hp2Pr, ↓reduceIte, f₀, false_and, mul_zero, zero_mul]
      · simp only [hp1Pr, ↓reduceIte, f₀, false_and, zero_mul, Finset.sum_const_zero]
    simp_rw [hSumEq]
    have hQRS2 : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ P₁ * P₂ * P₃ :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by nlinarith [hReg.1, hReg.2.1])).trans hQRS
    have hRShi2 : P₁ * P₂ * P₃ ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) :=
      hRShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hMain := hBox x Q₁ Q₂ (P₁ * P₂) P₃ M 2 1 f_R f_S β hx16 hReg hQlo (by omega) le_rfl le_rfl (by omega)
      hP12ge1 hP3ge1 hM1 hProdLo hProdHi hQRS2 hRShi2
      (hRt4.trans (hP1z.trans (by nlinarith only [hP1ge1, hP2ge1]))) (hRt4.trans hP3z)
      hDivFR hDivFS (typeII_divisorBounded_mono (le_max_left B₀ 2) hDivβ) hRoughFR hRoughFS
      (fun i hi => by
        have hi2 : i < 2 := Finset.mem_range.mp hi
        have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
        have hP1le12 : P₁ ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
        have hN3 : 3 ≤ (2 : ℝ) ^ i * (P₁ * P₂) := by nlinarith only [hP1_3, hP1le12, h2iGe1]
        have hN17 : x ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ i * (P₁ * P₂) :=
          hP1_17.trans (by nlinarith only [hP1ge1, hP1le12, h2iGe1])
        have hN2x : (2 : ℝ) ^ i * (P₁ * P₂) ≤ 2 * x := by nlinarith only [hP12leX, h2iLe2, hP12ge1]
        have hSW1 := hSWc x P₁ P₂ ((2 : ℝ) ^ i * (P₁ * P₂)) L₁ U₁ L₂ U₂ f₀ f₀ hx16 hP1_3 hP2ge1 hN3
          hP1_17 hP1le2x hP2le2x hN17 hN2x (by nlinarith only [h2iGe1, hP12ge1])
          hL1 hU1 (by have := Nat.le_floor hP2ge1; omega) hU2 hDivF1 hDivF0 hRoughF0 hRoughF0
          (hSWp x P₁ hx16 hP1_3 hP1_17 hP1le2x)
        exact typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 0 + 1 ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2])
          (fun A' _ => ⟨(hCswC A').le, le_max_right _ _⟩) (by linarith only [hN3]) hSW1)
      (fun j hj => by
        have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
        subst hj0; rw [pow_zero, one_mul]
        exact typeII_siegelWalfiszAt_mono (show (1 : ℝ) ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2])
          (fun A' _ => ⟨(hCswP A').le, le_max_left _ _⟩) hP3ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₃ hx16 hP3_3 hP3_17 hP3le2x) L₃ U₃))
    exact hMain.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := three_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hP3ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
    have hCsmLe : 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_comb C_small := by
      have : C_small ≤ max C_comb C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 2100000 in
private lemma zhang_window_bounds {x ε Q₁ Q₂ N N' : ℝ}
    (hε : 0 < ε) (hx16 : 16 ≤ x) (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (h4eps : (4 : ℝ) ≤ x ^ (internalEps ε / 2)) (h3_13 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 3))
    (hNlo : x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂))
    (hN'lo : N ≤ N') (hN'hi : N' ≤ 4 * N) :
    Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) ∧
    Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * internalEps ε) ∧
    3 ≤ N' ∧
    x ^ ((1 : ℝ) / 7) ≤ N' ∧
    N' ≤ 2 * x ∧
    x ^ internalEps ε * Q₂ < N' ∧
    N' < x ^ (1 - 6 * internalEps ε) / Q₂ := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, h100ε1⟩ := internalEps_props hε
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  obtain ⟨hQ1, hQ2, hC1, hC2, _⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hQprodPos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
  have hQ12_7 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε₁) :=
    hC2.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos]))
  have hNge13 : x ^ ((1 : ℝ) / 3) ≤ N' := by
    have h1 : x ^ ((1 : ℝ) / 3) ≤ x ^ (1 - 3 * ε₁) / (Q₁ * Q₂) := by
      rw [le_div_iff₀ hQprodPos]
      calc x ^ ((1 : ℝ) / 3) * (Q₁ * Q₂)
            ≤ x ^ ((1 : ℝ) / 3) * x ^ ((11 : ℝ) / 21) := mul_le_mul_of_nonneg_left hQ11 (by positivity)
        _ = x ^ ((1 : ℝ) / 3 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ (1 - 3 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
    exact h1.trans (hNlo.trans hN'lo)
  have hN'3 : 3 ≤ N' := h3_13.trans hNge13
  have hN'17 : x ^ ((1 : ℝ) / 7) ≤ N' :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 7 ≤ 1 / 3)).trans hNge13
  have hN'2x : N' ≤ 2 * x := by
    have h1 : N' ≤ x := by
      calc N' ≤ 4 * (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) := by linarith only [hN'hi, hNhi]
        _ ≤ x ^ (ε₁ / 2) * (x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((11 : ℝ) / 21)) :=
          mul_le_mul h4eps (mul_le_mul_of_nonneg_left hQ11 (by positivity)) (by positivity) (by positivity)
        _ = x ^ (ε₁ / 2 + (5 : ℝ) / 2 * ε₁ + 11 / 21) := by
          rw [← mul_assoc, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    linarith
  have hQ2ltN' : x ^ ε₁ * Q₂ < N' := by
    have h1 : x ^ ε₁ * Q₂ < x ^ (1 - 3 * ε₁) / (Q₁ * Q₂) := by
      rw [lt_div_iff₀ hQprodPos]
      calc (x ^ ε₁ * Q₂) * (Q₁ * Q₂) = x ^ ε₁ * (Q₁ * Q₂ ^ 2) := by ring
        _ < x ^ ε₁ * x ^ (1 - 100 * ε) := mul_lt_mul_of_pos_left hC1 (by positivity)
        _ = x ^ (ε₁ + (1 - 100 * ε)) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ (1 - 3 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
    exact h1.trans_le (hNlo.trans hN'lo)
  have hN'ltQ2 : N' < x ^ (1 - 6 * ε₁) / Q₂ := by
    rw [lt_div_iff₀ (by linarith)]
    calc N' * Q₂ ≤ (4 * (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂))) * Q₂ :=
          mul_le_mul_of_nonneg_right (by linarith only [hN'hi, hNhi]) (by linarith)
      _ = (4 * x ^ ((5 : ℝ) / 2 * ε₁)) * (Q₁ * Q₂ ^ 2) := by ring
      _ < (x ^ (ε₁ / 2) * x ^ ((5 : ℝ) / 2 * ε₁)) * x ^ (1 - 100 * ε) := by
        have hA' : 4 * x ^ ((5 : ℝ) / 2 * ε₁) ≤ x ^ (ε₁ / 2) * x ^ ((5 : ℝ) / 2 * ε₁) :=
          mul_le_mul_of_nonneg_right h4eps (by positivity)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA' (by positivity))
          (mul_lt_mul_of_pos_left hC1 (by positivity))
      _ = x ^ (ε₁ / 2 + (5 : ℝ) / 2 * ε₁ + (1 - 100 * ε)) := by
        rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
      _ ≤ x ^ (1 - 6 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
  exact ⟨hQ11, hQ12_7, hN'3, hN'17, hN'2x, hQ2ltN', hN'ltQ2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem zhangTypeII_one_prime

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw, hCswPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  let B₁ : ℝ := max B₀ 1
  obtain ⟨C_z, hCzPos, hZ⟩ := propZhang a ha ε₁ A B₁ c₁ c₂ C_sw
    hε1Pos (hε1Le.trans (by norm_num)) hA (le_max_right B₀ 1) hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_small : ℝ := 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_z C_small, lt_of_lt_of_le hCzPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hNge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ x ^ (1 - 3 * ε₁) / (Q₁ * Q₂) := by
      rw [le_div_iff₀ (by nlinarith [hReg.1, hReg.2.1]), one_mul]
      exact hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le]))
    exact h1.trans hNlo
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_13⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    obtain ⟨hQ11', hQ12_7, hN3, hN17, hN2x, hQ2ltN, hNltQ2⟩ :=
      zhang_window_bounds hε hx16 hReg h4eps h3_13 hNlo hNhi le_rfl (by linarith)
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let α : ℕ → ℂ := fun n => if n ∈ Finset.Icc L' U' then f₀ n else 0
    have hDivα : DivisorBounded B₁ α := fun n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have h1 : ‖α n‖ ≤ 1 := by dsimp [α, f₀]; split_ifs <;> simp
      exact h1.trans (Real.one_le_rpow hd1 (by dsimp [B₁]; linarith [le_max_right B₀ 1]))
    have hRoughα : RoughSupported (z0Param x) α := fun n hne => by
      have hf0 : f₀ n ≠ 0 := by intro h0; apply hne; simp [α, h0]
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hf0 (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hSWα : SiegelWalfiszAt B₁ C_sw N α :=
      typeII_siegelWalfiszAt_mono (le_max_right B₀ 1) (fun A' _ => ⟨(hCswPos A').le, le_rfl⟩) hNge1
        (siegelWalfiszSubinterval_restrict_Icc (hSWp x N hx16 hN3 hN17 hN2x) L' U')
    have hSumEq : ∀ q : ℕ,
        (∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p * m)) =
        bilinearDisc a q M N α β := fun q => by
      dsimp [bilinearDisc]
      symm; rw [Finset.sum_comm]; symm
      have hSub : (Finset.Icc L' U').filter Nat.Prime ⊆ dyadicIoc N := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL' hlo, hhi.trans hU'⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m _ => ?_
        obtain ⟨hpI, hpPr⟩ := Finset.mem_filter.mp hp
        have hpGtZ : z0Param x < (p : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hpI).1)
          linarith [Nat.lt_floor_add_one N]
        simp only [α, f₀, hpI, hpPr, hpGtZ, and_self, ↓reduceIte, one_mul, Nat.mul_comm p m]
      · intro n _ hnNot
        have h0 : α n = 0 := by
          dsimp [α, f₀]; split_ifs with hI hP
          · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hnNot
          · rfl
          · rfl
        exact Finset.sum_eq_zero fun m _ => by simp [h0]
    simp_rw [hSumEq]
    have hMain := hZ x N M Q₁ Q₂ hx16 hReg.1 hReg.2.1 hN3 hM1 hQlo hQ11' hNMlo hNMhi hQ12_7
      hQ2ltN hNltQ2 α β hDivα (typeII_divisorBounded_mono (le_max_left B₀ 1) hDivβ) hRoughα hSWα
    exact hMain.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hQleX : Q₁ * Q₂ ≤ x :=
      hQ11.trans (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 ≤ 1 by norm_num)))
    have hSmall := one_prime_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hNge1 hM1 hNMhi hL' hU' hDivβ
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_z C_small := by
      have : C_small ≤ max C_z C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem zhangTypeII_two_primes

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ M : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * M → P₁ * P₂ * M ≤ c₂ * x →
        x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ P₁ * P₂ →
        P₁ * P₂ ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun A' _ => hCswP A')
  let B_z : ℝ := max B₀ 2
  obtain ⟨C_z, hCzPos, hZ⟩ := propZhang a ha ε₁ A B_z c₁ (2 * c₂) C_sw_c
    hε1Pos (hε1Le.trans (by norm_num)) hA ((show (1 : ℝ) ≤ 2 by norm_num).trans (le_max_right B₀ 2))
    hc1 (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 2 * C_z
  let C_small : ℝ := 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ M L₁ U₁ L₂ U₂ β hx16 hReg hQlo hP1z hP2z hM1 hProdLo hProdHi hNlo hNhi
    hL1 hU1 hL2 hU2 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have h3_13 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 3) :=
      h3_17.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hP1_3 : 3 ≤ P₁ := h3_17.trans hP1_17
    have hP12_2x : P₁ * P₂ ≤ 2 * x := (zhang_window_bounds hε hx16 hReg h4eps h3_13 hNlo hNhi le_rfl (by linarith)).2.2.2.2.1
    have hP1le2x : P₁ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₁ ≤ P₁ * P₂).trans hP12_2x
    have hP2le2x : P₂ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₂ ≤ P₁ * P₂).trans hP12_2x
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let α : ℕ → ℂ := restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₀ f₀
    have hDivF0 : DivisorBounded 0 f₀ := fun n _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
    have hDivF1 : DivisorBounded 1 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
    have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hDivα : DivisorBounded B_z α := by
      have h1 := divisorBounded_restrictedConv (B₁ := 1) (B₂ := 0)
        (I₁ := Finset.Icc L₁ U₁) (I₂ := Finset.Icc L₂ U₂) (by norm_num) le_rfl
        (fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
        (fun v hv => by have := (Finset.mem_Icc.mp hv).1; omega) hDivF1 hDivF0
      exact typeII_divisorBounded_mono (show (1 : ℝ) + 0 + 1 ≤ B_z by dsimp [B_z]; linarith [le_max_right B₀ 2]) h1
    have hRoughα : RoughSupported (z0Param x) α := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hMemR : ∀ p₁ ∈ Finset.Icc L₁ U₁, ∀ p₂ ∈ Finset.Icc L₂ U₂,
        p₁ * p₂ ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊ := fun p₁ hp₁ p₂ hp₂ => by
      have hp1gt : P₁ < (p₁ : ℝ) := by
        have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one P₁]
      have hp2gt : P₂ < (p₂ : ℝ) := by
        have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one P₂]
      have hp1le : (p₁ : ℝ) ≤ 2 * P₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans hU1)).trans (Nat.floor_le (by linarith))
      have hp2le : (p₂ : ℝ) ≤ 2 * P₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans hU2)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (mul_lt_mul'' hp1gt hp2gt (by linarith) (by linarith))
      · push_cast; linarith only [mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith),
          show (2 * P₁) * (2 * P₂) = (2 : ℝ) ^ 2 * (P₁ * P₂) by ring]
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * m)) =
        ∑ j ∈ Finset.range 2, bilinearDisc a q M ((2 : ℝ) ^ j * (P₁ * P₂)) α β := fun q => by
      have h1 : (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * m)) =
          ∑ n ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
            α n * (∑ m ∈ dyadicIoc M, β m * apWeightC a q (m * n)) := by
        rw [← sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀) (w := fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (m * n)) hMemR]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        rw [Finset.sum_filter]
        by_cases hp1Pr : p₁.Prime
        · have hp1GtZ : z0Param x < (p₁ : ℝ) := by
            have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
            linarith [Nat.lt_floor_add_one P₁]
          simp only [hp1Pr, ↓reduceIte]
          refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          by_cases hp2Pr : p₂.Prime
          · have hp2GtZ : z0Param x < (p₂ : ℝ) := by
              have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
              linarith [Nat.lt_floor_add_one P₂]
            simp only [hp2Pr, ↓reduceIte, f₀, hp1Pr, hp1GtZ, hp2GtZ, and_self, mul_one, one_mul]
            exact Finset.sum_congr rfl fun m _ => by rw [Nat.mul_comm m (p₁ * p₂)]
          · simp only [hp2Pr, ↓reduceIte, f₀, false_and, mul_zero, zero_mul]
        · simp only [hp1Pr, ↓reduceIte, f₀, false_and, zero_mul, Finset.sum_const_zero]
      rw [h1, Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) 2,
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [bilinearDisc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hEachJ : ∀ j ∈ Finset.range 2,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂)) α β‖) ≤
        C_z * x / (Real.log x) ^ A := by
      intro j hj
      have hj2 : j < 2 := Finset.mem_range.mp hj
      have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2jLe2 : (2 : ℝ) ^ j ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
      let N' : ℝ := (2 : ℝ) ^ j * (P₁ * P₂)
      have hPMnn : 0 ≤ (P₁ * P₂) * M := by positivity
      obtain ⟨hQ11', hQ12_7, hN'3, hN'17, hN'2x, hQ2ltN', hN'ltQ2⟩ :=
        zhang_window_bounds (N' := N') hε hx16 hReg h4eps h3_13 hNlo hNhi
          (by dsimp [N']; nlinarith only [h2jGe1, hP12ge1])
          (by dsimp [N']; nlinarith only [h2jLe2, hP12ge1])
      have hSW1 := hSWc x P₁ P₂ N' L₁ U₁ L₂ U₂ f₀ f₀ hx16 hP1_3 hP2ge1 hN'3
        hP1_17 hP1le2x hP2le2x hN'17 hN'2x (by dsimp [N']; nlinarith only [h2jGe1, hP12ge1])
        hL1 hU1 (by have := Nat.le_floor hP2ge1; omega) hU2 hDivF1 hDivF0 hRoughF0 hRoughF0
        (hSWp x P₁ hx16 hP1_3 hP1_17 hP1le2x)
      have hSWα : SiegelWalfiszAt B_z C_sw_c N' α :=
        typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 0 + 1 ≤ B_z by dsimp [B_z]; linarith [le_max_right B₀ 2])
          (fun A' _ => ⟨(hCswC A').le, le_rfl⟩) (by linarith only [hN'3]) hSW1
      exact hZ x N' M Q₁ Q₂ hx16 hReg.1 hReg.2.1 hN'3 hM1 hQlo hQ11'
        (by dsimp [N']; rw [mul_assoc]; nlinarith only [hProdLo, h2jGe1, hPMnn])
        (by dsimp [N']; rw [mul_assoc]; nlinarith only [hProdHi, h2jLe2, hPMnn])
        hQ12_7 hQ2ltN' hN'ltQ2 α β hDivα (typeII_divisorBounded_mono (le_max_left B₀ 2) hDivβ) hRoughα hSWα
    simp_rw [hSumEq]
    have hSwap :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range 2, ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂)) α β‖) =
        ∑ j ∈ Finset.range 2,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂)) α β‖ := by
      calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ j ∈ Finset.range 2, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                  ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂)) α β‖ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc
      _ ≤ ∑ j ∈ Finset.range 2, (C_z * x / (Real.log x) ^ A) :=
        ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq hSwap).trans
          (Finset.sum_le_sum hEachJ)
      _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; simp; ring
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := two_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hDivβ
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem zhangTypeII_three_primes

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ M : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * P₃ * M → P₁ * P₂ * P₃ * M ≤ c₂ * x →
        x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ P₁ * P₂ * P₃ →
        P₁ * P₂ * P₃ ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                  ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 1) (c₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hCswP A')
  let B_z : ℝ := max B₀ 3
  obtain ⟨C_z, hCzPos, hZ⟩ := propZhang a ha ε₁ A B_z c₁ (4 * c₂) C_sw_c
    hε1Pos (hε1Le.trans (by norm_num)) hA ((show (1 : ℝ) ≤ 3 by norm_num).trans (le_max_right B₀ 3))
    hc1 (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 3 * C_z
  let C_small : ℝ := 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ M L₁ U₁ L₂ U₂ L₃ U₃ β hx16 hReg hQlo hP1z hP2z hP3z hM1 hProdLo hProdHi hNlo hNhi
    hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP3_17 : x ^ ((1 : ℝ) / 7) ≤ P₃ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP3z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  have hP3ge1 : 1 ≤ P₃ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP3_17
  have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
  have hP123ge1 : 1 ≤ P₁ * P₂ * P₃ := by nlinarith only [hP12ge1, hP3ge1]
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have h3_13 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 3) :=
      h3_17.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hP3_3 : 3 ≤ P₃ := h3_17.trans hP3_17
    have h2Nle2x : 2 * (P₁ * P₂ * P₃) ≤ 2 * x :=
      (zhang_window_bounds hε hx16 hReg h4eps h3_13 hNlo hNhi (by linarith) (by linarith)).2.2.2.2.1
    have hP3le2x : P₃ ≤ 2 * x := (by nlinarith only [hP12ge1, hP3ge1] : P₃ ≤ P₁ * P₂ * P₃).trans (by linarith)
    have h2P12le2x : 2 * (P₁ * P₂) ≤ 2 * x :=
      (by nlinarith only [hP12ge1, hP3ge1] : 2 * (P₁ * P₂) ≤ 2 * (P₁ * P₂ * P₃)).trans h2Nle2x
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let α₁₂ : ℕ → ℂ := restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₀ f₀
    let J₁₂ := Finset.Icc 1 ⌊4 * (P₁ * P₂)⌋₊
    let α : ℕ → ℂ := restrictedConv (Finset.Icc L₃ U₃) J₁₂ f₀ α₁₂
    have hDivF0 : DivisorBounded 0 f₀ := fun n _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
    have hDivF1 : DivisorBounded 1 f₀ := typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
    have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hDivα12 : DivisorBounded 1 α₁₂ := by
      have h1 := divisorBounded_restrictedConv (B₁ := 0) (B₂ := 0)
        (I₁ := Finset.Icc L₁ U₁) (I₂ := Finset.Icc L₂ U₂) le_rfl le_rfl
        (fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
        (fun v hv => by have := (Finset.mem_Icc.mp hv).1; omega) hDivF0 hDivF0
      simpa only [zero_add] using h1
    have hRoughα12 : RoughSupported (z0Param x) α₁₂ := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hDivα : DivisorBounded B_z α := by
      have h1 := divisorBounded_restrictedConv (B₁ := 1) (B₂ := 1)
        (I₁ := Finset.Icc L₃ U₃) (I₂ := J₁₂) (by norm_num) (by norm_num)
        (fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
        (fun v hv => (Finset.mem_Icc.mp hv).1) hDivF1 hDivα12
      exact typeII_divisorBounded_mono (show (1 : ℝ) + 1 + 1 ≤ B_z by dsimp [B_z]; linarith [le_max_right B₀ 3]) h1
    have hRoughα : RoughSupported (z0Param x) α := roughSupported_restrictedConv hRoughF0 hRoughα12
    have hMem12 : ∀ p₁ ∈ Finset.Icc L₁ U₁, ∀ p₂ ∈ Finset.Icc L₂ U₂, p₁ * p₂ ∈ J₁₂ := fun p₁ hp₁ p₂ hp₂ => by
      have hp1_1 : 1 ≤ p₁ := by have := (Finset.mem_Icc.mp hp₁).1; omega
      have hp2_1 : 1 ≤ p₂ := by have := (Finset.mem_Icc.mp hp₂).1; omega
      have hp1le : (p₁ : ℝ) ≤ 2 * P₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans hU1)).trans (Nat.floor_le (by linarith))
      have hp2le : (p₂ : ℝ) ≤ 2 * P₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans hU2)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1_1 hp2_1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith),
        show (2 * P₁) * (2 * P₂) = 4 * (P₁ * P₂) by ring]
    have hMemAll : ∀ p₃ ∈ Finset.Icc L₃ U₃, ∀ u ∈ J₁₂,
        α₁₂ u ≠ 0 → p₃ * u ∈ Finset.Ioc ⌊P₁ * P₂ * P₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P₁ * P₂ * P₃)⌋₊ := fun p₃ hp₃ u hu hαu => by
      have hex : ∃ p₁ ∈ Finset.Icc L₁ U₁, ∃ p₂ ∈ Finset.Icc L₂ U₂, p₁ * p₂ = u := by
        by_contra hall; push Not at hall; apply hαu; dsimp [α₁₂, restrictedConv]
        exact Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => by simp [hall p₁ hp₁ p₂ hp₂]
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hex
      have hp1gt : P₁ < (p₁ : ℝ) := by
        have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one P₁]
      have hp2gt : P₂ < (p₂ : ℝ) := by
        have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one P₂]
      have hp3gt : P₃ < (p₃ : ℝ) := by
        have : (⌊P₃⌋₊ : ℝ) + 1 ≤ (p₃ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL3 (Finset.mem_Icc.mp hp₃).1)
        linarith [Nat.lt_floor_add_one P₃]
      have hp3le : (p₃ : ℝ) ≤ 2 * P₃ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₃).2.trans hU3)).trans (Nat.floor_le (by linarith))
      have hule : ((p₁ * p₂ : ℕ) : ℝ) ≤ 4 * (P₁ * P₂) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · have hgt1 : P₁ * P₂ < (p₁ : ℝ) * (p₂ : ℝ) := mul_lt_mul'' hp1gt hp2gt (by linarith) (by linarith)
        have hgt2 : P₁ * P₂ * P₃ < ((p₃ * (p₁ * p₂) : ℕ) : ℝ) := by
          push_cast; linarith only [mul_lt_mul'' hp3gt hgt1 (by positivity) (by linarith),
            show P₃ * (P₁ * P₂) = P₁ * P₂ * P₃ by ring]
        exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hgt2
      · push_cast
        have hle := mul_le_mul hp3le (by push_cast at hule; exact hule) (by positivity) (by linarith)
        linarith only [hle, show (2 * P₃) * (4 * (P₁ * P₂)) = (2 : ℝ) ^ 3 * (P₁ * P₂ * P₃) by ring]
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * p₃ * m)) =
        ∑ j ∈ Finset.range 3, bilinearDisc a q M ((2 : ℝ) ^ j * (P₁ * P₂ * P₃)) α β := fun q => by
      let W : ℕ → ℂ := fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (m * n)
      have h1 :
          (∑ n ∈ Finset.Ioc ⌊P₁ * P₂ * P₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P₁ * P₂ * P₃)⌋₊, α n * W n) =
          ∑ p₃ ∈ Finset.Icc L₃ U₃, ∑ u ∈ J₁₂, f₀ p₃ * α₁₂ u * W (p₃ * u) := by
        dsimp [α, restrictedConv]
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        have hSw :
            (∑ p₃ ∈ Finset.Icc L₃ U₃, ∑ n ∈ Finset.Ioc ⌊P₁ * P₂ * P₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P₁ * P₂ * P₃)⌋₊,
              ∑ u ∈ J₁₂, if p₃ * u = n then f₀ p₃ * α₁₂ u * W n else 0) =
            ∑ p₃ ∈ Finset.Icc L₃ U₃, ∑ u ∈ J₁₂,
              ∑ n ∈ Finset.Ioc ⌊P₁ * P₂ * P₃⌋₊ ⌊(2 : ℝ) ^ 3 * (P₁ * P₂ * P₃)⌋₊,
                if p₃ * u = n then f₀ p₃ * α₁₂ u * W n else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hSw]
        refine Finset.sum_congr rfl fun p₃ hp₃ => Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_ite_eq]
        by_cases hαu : α₁₂ u = 0
        · simp [hαu]
        · simp only [hMemAll p₃ hp₃ u hu hαu, ↓reduceIte]
      have h2 :
          (∑ p₃ ∈ Finset.Icc L₃ U₃, ∑ u ∈ J₁₂, f₀ p₃ * α₁₂ u * W (p₃ * u)) =
          ∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * p₃ * m) := by
        have hIn : ∀ p₃ ∈ Finset.Icc L₃ U₃,
            (∑ u ∈ J₁₂, f₀ p₃ * α₁₂ u * W (p₃ * u)) =
            ∑ p₁ ∈ Finset.Icc L₁ U₁, ∑ p₂ ∈ Finset.Icc L₂ U₂,
              f₀ p₁ * f₀ p₂ * (f₀ p₃ * W (p₃ * (p₁ * p₂))) := fun p₃ _ => by
          have hStep := sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
            (w := fun u => f₀ p₃ * W (p₃ * u)) hMem12
          symm; rw [hStep]; exact Finset.sum_congr rfl fun u _ => by dsimp only [α₁₂]; ring
        rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
        have hSw2 :
            (∑ p₁ ∈ Finset.Icc L₁ U₁, ∑ p₃ ∈ Finset.Icc L₃ U₃, ∑ p₂ ∈ Finset.Icc L₂ U₂,
              f₀ p₁ * f₀ p₂ * (f₀ p₃ * W (p₃ * (p₁ * p₂)))) =
            ∑ p₁ ∈ Finset.Icc L₁ U₁, ∑ p₂ ∈ Finset.Icc L₂ U₂, ∑ p₃ ∈ Finset.Icc L₃ U₃,
              f₀ p₁ * f₀ p₂ * (f₀ p₃ * W (p₃ * (p₁ * p₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hSw2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        by_cases hp1Pr : p₁.Prime
        · have hp1GtZ : z0Param x < (p₁ : ℝ) := by
            have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
            linarith [Nat.lt_floor_add_one P₁]
          simp only [hp1Pr, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          by_cases hp2Pr : p₂.Prime
          · have hp2GtZ : z0Param x < (p₂ : ℝ) := by
              have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
              linarith [Nat.lt_floor_add_one P₂]
            simp only [hp2Pr, ↓reduceIte]
            refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
            by_cases hp3Pr : p₃.Prime
            · have hp3GtZ : z0Param x < (p₃ : ℝ) := by
                have : (⌊P₃⌋₊ : ℝ) + 1 ≤ (p₃ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL3 (Finset.mem_Icc.mp hp₃).1)
                linarith [Nat.lt_floor_add_one P₃]
              simp only [hp3Pr, ↓reduceIte, f₀, hp1Pr, hp1GtZ, hp2Pr, hp2GtZ, hp3GtZ, and_self, mul_one, one_mul, W]
              exact Finset.sum_congr rfl fun m _ => by rw [show m * (p₃ * (p₁ * p₂)) = p₁ * p₂ * p₃ * m by ring]
            · simp only [hp3Pr, ↓reduceIte, f₀, false_and, zero_mul, mul_zero]
          · simp only [hp2Pr, ↓reduceIte, f₀, false_and, mul_zero, zero_mul, Finset.sum_const_zero]
        · simp only [hp1Pr, ↓reduceIte, f₀, false_and, zero_mul, Finset.sum_const_zero]
      rw [← h2, ← h1, Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) 3,
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) 3)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [bilinearDisc, W]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hEachJ : ∀ j ∈ Finset.range 3,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂ * P₃)) α β‖) ≤
        C_z * x / (Real.log x) ^ A := by
      intro j hj
      have hj3 : j < 3 := Finset.mem_range.mp hj
      have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2jLe4 : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ 2 by omega)).trans_eq (by norm_num)
      let N' : ℝ := (2 : ℝ) ^ j * (P₁ * P₂ * P₃)
      have hPMnn : 0 ≤ (P₁ * P₂ * P₃) * M := by positivity
      obtain ⟨hQ11', hQ12_7, hN'3, hN'17, hN'2x, hQ2ltN', hN'ltQ2⟩ :=
        zhang_window_bounds (N' := N') hε hx16 hReg h4eps h3_13 hNlo hNhi
          (by dsimp [N']; nlinarith only [h2jGe1, hP123ge1])
          (by dsimp [N']; nlinarith only [h2jLe4, hP123ge1])
      have hSW1 := hSWc x P₃ (2 * (P₁ * P₂)) N' L₃ U₃ 1 ⌊4 * (P₁ * P₂)⌋₊ f₀ α₁₂ hx16 hP3_3
        (by linarith) hN'3 hP3_17 hP3le2x h2P12le2x hN'17 hN'2x
        (by dsimp [N']; nlinarith only [h2jGe1, hP123ge1,
          show P₃ * (2 * (P₁ * P₂)) = 2 * (P₁ * P₂ * P₃) by ring])
        hL3 hU3 le_rfl (by rw [show 2 * (2 * (P₁ * P₂)) = 4 * (P₁ * P₂) by ring])
        hDivF1 hDivα12 hRoughF0 hRoughα12 (hSWp x P₃ hx16 hP3_3 hP3_17 hP3le2x)
      have hSWα : SiegelWalfiszAt B_z C_sw_c N' α :=
        typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 1 + 1 ≤ B_z by dsimp [B_z]; linarith [le_max_right B₀ 3])
          (fun A' _ => ⟨(hCswC A').le, le_rfl⟩) (by linarith only [hN'3]) hSW1
      exact hZ x N' M Q₁ Q₂ hx16 hReg.1 hReg.2.1 hN'3 hM1 hQlo hQ11'
        (by dsimp [N']; rw [mul_assoc]; nlinarith only [hProdLo, h2jGe1, hPMnn])
        (by dsimp [N']; rw [mul_assoc]; nlinarith only [hProdHi, h2jLe4, hPMnn])
        hQ12_7 hQ2ltN' hN'ltQ2 α β hDivα (typeII_divisorBounded_mono (le_max_left B₀ 3) hDivβ) hRoughα hSWα
    simp_rw [hSumEq]
    have hSwap :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range 3, ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂ * P₃)) α β‖) =
        ∑ j ∈ Finset.range 3,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂ * P₃)) α β‖ := by
      calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ j ∈ Finset.range 3, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                  ‖bilinearDisc a (q₁ * q₂) M ((2 : ℝ) ^ j * (P₁ * P₂ * P₃)) α β‖ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc
      _ ≤ ∑ j ∈ Finset.range 3, (C_z * x / (Real.log x) ^ A) :=
        ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq hSwap).trans
          (Finset.sum_le_sum hEachJ)
      _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; simp; ring
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := three_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hP3ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
    have hCsmLe : 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

end
end MaynardReduction.TypeBox
