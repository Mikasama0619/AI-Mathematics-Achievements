import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BrunType
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BoxSeparation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallType

/- Adapted from SieveAsymptoticPart1 and Part2 by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
The Brun contribution uses the private exponential marking bound. The
first rough branch uses the unconditional prime windows and the two
physical bilinear dispersion estimates, via TypePrep.vBounds. -/

namespace MaynardReduction.Sieve
open Finset Filter TripleBoxes TripleDispersion TypePrep RoughWindows
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_brun_typeI_smooth_q1q2_le
    {a : ℤ} {A B₀ c₂ : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc2 : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U L : ℝ) (U₁ U₂ L₁ L₂ : ℕ) (η : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
        (1 : ℝ) / 2 ≤ U → 1 ≤ L → U * L ≤ c₂ * x →
        (Q₁ * Q₂) * U ≤ x ^ ((1 : ℝ) - 1 / 200) →
        1 ≤ U₁ → U₂ ≤ ⌊2 * U⌋₊ → 1 ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η u * apWeightC a (q₁ * q₂) (u * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let B_f : ℝ := B₀ + 1
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity
  obtain ⟨C_br, hCbrPos, hBr⟩ := brun_typeI_smooth_apC a (ε := (1 : ℝ) / 400) (B₀ := B₀)
    (c_x := 2 * c₂) (A := A_up) (by norm_num) hB0 (by linarith) hAupPos
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 4 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      2 ≤ z0Param x ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 400) ∧ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 := z0Param_eventually_ge_log_rpow 1
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (2 : ℝ)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx3 hx16
    have hLog2 : 2 ≤ Real.log (2 * x) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    rw [Real.rpow_one] at hx1
    exact ⟨hLog2.trans hx1, hx2, hx3⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  refine ⟨2 * (C_br + C_div), by positivity, max 16 x₁, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ U L U₁ U₂ L₁ L₂ η hx0 hQ1 hQ2 hQ11 hUhalf hL1 hUL hQU hU1 hU2 hL1_1 hL2 hDivη
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hx0
  obtain ⟨hz2, h4_400, h2_10⟩ := hx₁ x ((le_max_right 16 x₁).trans hx0)
  have hxPos : 0 < x := by linarith
  let I_U := Finset.Icc U₁ U₂
  let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
  let X : ℕ := ⌊4 * c₂ * x⌋₊
  let f_tot : ℕ → ℂ := restrictedConv I_U I_L η (fun _ => 1)
  have hXmem : ∀ u ∈ I_U, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
    have hu1 : 1 ≤ u := hU1.trans (Finset.mem_Icc.mp hu).1
    have hℓ1 : 1 ≤ ℓ := hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have huLe : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hu).2.trans hU2)).trans (Nat.floor_le (by linarith))
    have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2)).trans (Nat.floor_le (by linarith))
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
    push_cast; linarith only [mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by linarith), hUL, show (2 * U) * (2 * L) = 4 * (U * L) by ring]
  have hSumEqTot : ∀ q : ℕ,
      (∑ u ∈ I_U, ∑ ℓ ∈ I_L, η u * apWeightC a q (u * ℓ)) = ∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n := fun q => by
    have h1 := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := fun _ => (1 : ℂ)) (w := apWeightC a q) hXmem
    simpa only [mul_one] using h1
  have hDivTot : DivisorBounded B_f f_tot := by
    have h := divisorBounded_restrictedConv (I₁ := I_U) (I₂ := I_L) (β := fun _ => (1 : ℂ)) hB0 le_rfl
      (fun u hu => hU1.trans (Finset.mem_Icc.mp hu).1)
      (fun ℓ hℓ => hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1)
      hDivη (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])
    simpa only [add_zero, B_f] using h
  have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖) ≤
      C_br * x / (Real.log x) ^ A_up := by
    intro Q hQge hQle
    have hQleX : Q ≤ x := by
      calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x := by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) / 10 + 11 / 21 ≤ 1 by norm_num))
    have hKbrQ : (2 * U) * Q ≤ x ^ ((1 : ℝ) - 1 / 400) := by
      calc (2 * U) * Q ≤ (2 * U) * (2 * (Q₁ * Q₂)) := mul_le_mul_of_nonneg_left (by linarith only [hQle]) (by linarith)
        _ = 4 * ((Q₁ * Q₂) * U) := by ring
        _ ≤ x ^ ((1 : ℝ) / 400) * x ^ ((1 : ℝ) - 1 / 200) := mul_le_mul h4_400 hQU (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) - 1 / 400) := by rw [← Real.rpow_add hxPos]; congr 1; ring
    have hKbrLeX : 2 * U ≤ x := by
      have hQge1 : 1 ≤ Q := (one_le_mul_of_one_le_of_one_le hQ1 hQ2).trans hQge
      exact ((le_mul_of_one_le_right (by linarith only [hUhalf]) hQge1).trans hKbrQ).trans
        (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) - 1 / 400 ≤ 1 by norm_num)))
    have hEqBr : ∀ q : ℕ,
        (∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n) =
        ∑ u ∈ Finset.Icc U₁ U₂, η u * ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          apWeightC a q (u * ℓ) := fun q => by
      rw [← hSumEqTot q]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
    simp_rw [hEqBr]
    exact hBr x (z0Param x) Q (2 * U) L U₁ U₂ L₁ L₂ η hx16 hz2 le_rfl
      (by nlinarith only [hQge, hQ1, hQ2]) hQleX (by linarith) hKbrLeX hL1
      (by linarith only [hUL, show (2 * U) * L = 2 * (U * L) by ring]) hKbrQ hU1
      (hU2.trans (Nat.floor_mono (by linarith))) hL1_1 hL2 hDivη
  have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))) le_rfl hDivTot
  have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (by
      calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    le_rfl hDivTot
  dsimp only [I_U, I_L] at hSumEqTot
  simp_rw [hSumEqTot]
  exact sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
    (C_single := C_br) (C_div := C_div) hx16 hQ1 hQ2
    (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
    (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
    hDiv1 hDiv2

lemma z0Param_eventually_le_rpow_17 :
    ∀ᶠ x : ℝ in atTop, z0Param x ≤ x ^ ((1 : ℝ) / 7) := by
  have hLogBig : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2)
  filter_upwards [hLogBig, eventually_ge_atTop (16 : ℝ)] with x hLog2 hx16
  have hLL2 : 2 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 2) hLog2
    rwa [Real.log_exp] at this
  have hCube : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hLL2 3
    linarith only [h1, show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hExp : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 / 7 := by
    have h1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hCube
    linarith only [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hExp

set_option maxHeartbeats 1800000 in
lemma y1Param_bounds_of_region {x ε Q₁ Q₂ : ℝ} (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂) :
    x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ ∧
    y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * internalEps ε) ∧
    y1Param x ε Q₁ Q₂ ≤ z1Param x ε ∧
    (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * internalEps ε) := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQpos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hQ15hi : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
    have h := Real.rpow_le_rpow hQpos.le hQ11 (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    simpa only [show (11 : ℝ) / 21 * (15 / 8) = 55 / 56 by norm_num] using h
  have hQ15lo : x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hQ78lo : x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 7 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hY1lo : x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ := by
    dsimp [y1Param]
    calc x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 56 - 20 * ε₁) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])
      _ = x ^ (1 - 20 * ε₁) / x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
      _ ≤ x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15hi
  have hY1hi : y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    calc x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ x ^ (1 - 20 * ε₁) / x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15lo
      _ = x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  have hY1z1 : y1Param x ε Q₁ Q₂ ≤ z1Param x ε :=
    hY1hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
  have hQY1 : (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    have hPowSplit : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
      calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) + (7 : ℝ) / 8) := by norm_num
        _ = (Q₁ * Q₂) ^ (1 : ℝ) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := Real.rpow_add hQpos _ _
        _ = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by rw [Real.rpow_one]
    calc (Q₁ * Q₂) * (x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))
          = x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
            rw [hPowSplit]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hQpos _).ne']
      _ ≤ x ^ (1 - 20 * ε₁) / x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ78lo
      _ = x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  exact ⟨hY1lo, hY1hi, hY1z1, hQY1⟩

set_option maxHeartbeats 1800000 in
lemma buchstab_tterm_sum_eq {z₀ z₁ y : ℝ} (hy : 1 ≤ y) {u L U : ℕ} (hu : 1 ≤ u) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if u * d * ℓ ∈ Finset.Icc L U then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * ℓ) else 0 := by
  have h1 :
      (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ x ∈ ((Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U)).sigma
          (fun m => (m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y)).filter (fun d => IsRoughGt z₀ (m / d))),
        (buchstabAlpha z₀ z₁ x.2 : ℂ) * w (u * x.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]; symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if u * d * ℓ ∈ Finset.Icc L U then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * ℓ) else 0) =
      ∑ y' ∈ ((Finset.Icc 1 ⌊y⌋₊) ×ˢ (Finset.Icc 1 U).filter (IsRoughGt z₀)).filter
          (fun p => u * p.1 * p.2 ∈ Finset.Icc L U),
        (buchstabAlpha z₀ z₁ y'.1 : ℂ) * w (u * y'.1 * y'.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_nbij (fun x => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hmd
    obtain ⟨hmF, hdF⟩ := Finset.mem_sigma.mp hmd
    obtain ⟨hmI, humI⟩ := Finset.mem_filter.mp hmF
    obtain ⟨hdF1, hRough⟩ := Finset.mem_filter.mp hdF
    obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hdF1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hdDvd : d ∣ m := (Nat.mem_divisors.mp hdDiv).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdDvd hm1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdDvd
    have hℓ1 : 1 ≤ m / d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hℓU : m / d ≤ U := (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hmI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdy⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓU⟩, hRough⟩⟩, ?_⟩
    rwa [mul_assoc, hmul]
  · rintro ⟨m₁, d₁⟩ h1 ⟨m₂, d₂⟩ h2 heq
    dsimp only at heq
    obtain ⟨hdEq, hdivEq⟩ := Prod.mk.inj heq
    have hd1Dvd : d₁ ∣ m₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).1).1
    have hd2Dvd : d₂ ∣ m₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1).1).1
    have hmEq : m₁ = m₂ := by rw [← Nat.mul_div_cancel' hd1Dvd, ← Nat.mul_div_cancel' hd2Dvd, hdivEq, hdEq]
    subst hmEq; subst hdEq; rfl
  · rintro ⟨d, ℓ⟩ hp
    obtain ⟨hpP, hudℓ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hdI, hℓF⟩ := Finset.mem_product.mp hpP
    obtain ⟨hℓI, hRough⟩ := Finset.mem_filter.mp hℓF
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓI).1
    have hm1 : 1 ≤ d * ℓ := Nat.mul_pos hd1 hℓ1
    have hmU : d * ℓ ≤ U := (Nat.le_mul_of_pos_left (d * ℓ) hu).trans (by rw [← mul_assoc]; exact (Finset.mem_Icc.mp hudℓ).2)
    have hdy : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by linarith only [hy]))
    refine ⟨⟨d * ℓ, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmU⟩,
      by rwa [← mul_assoc]⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d ℓ, Nat.mul_ne_zero (by omega) (by omega)⟩, hdy⟩,
      by rwa [Nat.mul_div_cancel_left ℓ hd1]⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel_left ℓ hd1]
  · rintro ⟨m, d⟩ hmd
    have hdDvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmd).2).1).1).1
    rw [mul_assoc, Nat.mul_div_cancel' hdDvd]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma buchstab_vterm_sum_eq {z₀ z₁ y : ℝ} (_hz : z₀ ≤ z₁) (hy : 1 ≤ y) {u L U : ℕ} (hu : 1 ≤ u) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ u * d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * p * n) else 0 := by
  have h1 :
      (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ x ∈ (((Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U)).sigma
          (fun m => m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))).sigma
          (fun mp => ((mp.1 / mp.2).divisors.filter
            (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (mp.2 : ℝ) ∧ IsRoughGt (mp.2 : ℝ) d)).filter
            (fun d => RoughWindows.IsRoughGe (mp.2 : ℝ) (mp.1 / (d * mp.2)))),
        (buchstabAlpha z₀ z₁ x.2 : ℂ) * w (u * x.1.1) := by
    rw [Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]; symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ u * d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * p * n) else 0) =
      ∑ t ∈ (((Finset.Icc 1 ⌊y⌋₊) ×ˢ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ))) ×ˢ Finset.Icc 1 U).filter
          (fun t => y < (t.1.1 : ℝ) * (t.1.2 : ℝ) ∧ IsRoughGt (t.1.2 : ℝ) t.1.1 ∧
            RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2 ∧ u * t.1.1 * t.1.2 * t.2 ∈ Finset.Icc L U),
        (buchstabAlpha z₀ z₁ t.1.1 : ℂ) * w (u * t.1.1 * t.1.2 * t.2) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_nbij (fun x => ((x.2, x.1.2), x.1.1 / (x.2 * x.1.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, p⟩, d⟩ hx
    obtain ⟨hmp, hdF⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hmF, hpF⟩ := Finset.mem_sigma.mp hmp
    obtain ⟨hmI, humI⟩ := Finset.mem_filter.mp hmF
    obtain ⟨hpPf, hpGt, hpLe⟩ := Finset.mem_filter.mp hpF
    obtain ⟨hdF1, hRoughN⟩ := Finset.mem_filter.mp hdF
    obtain ⟨hdDiv, hdy, hdpy, hRoughD⟩ := Finset.mem_filter.mp hdF1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpPf
    have hpDvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpPf
    have hdDvdMp : d ∣ m / p := (Nat.mem_divisors.mp hdDiv).1
    have hdpDvd : d * p ∣ m := by
      obtain ⟨k, hk⟩ := hdDvdMp
      exact ⟨k, by have := Nat.mul_div_cancel' hpDvd; rw [hk] at this; linarith⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ((dvd_mul_right d p).trans hdpDvd) hm1
    have hmul : (d * p) * (m / (d * p)) = m := Nat.mul_div_cancel' hdpDvd
    have hn1 : 1 ≤ m / (d * p) := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hnU : m / (d * p) ≤ U := (Nat.div_le_self m (d * p)).trans (Finset.mem_Icc.mp hmI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdy⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.pos, Nat.le_floor hpLe⟩, hpPr, hpGt⟩⟩,
      Finset.mem_Icc.mpr ⟨hn1, hnU⟩⟩, hdpy, hRoughD, hRoughN, ?_⟩
    have hEq : u * d * p * (m / (d * p)) = u * m := by
      calc u * d * p * (m / (d * p)) = u * ((d * p) * (m / (d * p))) := by ring
        _ = u * m := by rw [hmul]
    rwa [hEq]
  · rintro ⟨⟨m₁, p₁⟩, d₁⟩ h1 ⟨⟨m₂, p₂⟩, d₂⟩ h2 heq
    dsimp only at heq
    obtain ⟨hdpEq, hdivEq⟩ := Prod.mk.inj heq
    obtain ⟨hdEq, hpEq⟩ := Prod.mk.inj hdpEq
    have hDvd : ∀ (m p d : ℕ), p ∣ m → d ∣ m / p → d * p ∣ m := fun m p d hpm hdmp => by
      obtain ⟨k, hk⟩ := hdmp; exact ⟨k, by have := Nat.mul_div_cancel' hpm; rw [hk] at this; linarith⟩
    have h1Dvd : d₁ * p₁ ∣ m₁ := hDvd m₁ p₁ d₁
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h1).1).2).1)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).1).1
    have h2Dvd : d₂ * p₂ ∣ m₂ := hDvd m₂ p₂ d₂
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h2).1).2).1)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1).1).1
    have hmEq : m₁ = m₂ := by rw [← Nat.mul_div_cancel' h1Dvd, ← Nat.mul_div_cancel' h2Dvd, hdivEq, hdEq, hpEq]
    subst hmEq; subst hpEq; subst hdEq; rfl
  · rintro ⟨⟨d, p⟩, n⟩ ht
    obtain ⟨htP, hdpy, hRoughD, hRoughN, hudpn⟩ := Finset.mem_filter.mp ht
    obtain ⟨hdpP, hnI⟩ := Finset.mem_product.mp htP
    obtain ⟨hdI, hpF⟩ := Finset.mem_product.mp hdpP
    obtain ⟨hpI, hpPr, hpGt⟩ := Finset.mem_filter.mp hpF
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hm1 : 1 ≤ d * p * n := Nat.mul_pos (Nat.mul_pos hd1 hpPr.pos) hn1
    have hmU : d * p * n ≤ U :=
      (Nat.le_mul_of_pos_left (d * p * n) hu).trans (by
        have hEq : u * (d * p * n) = u * d * p * n := by ring
        rw [hEq]; exact (Finset.mem_Icc.mp hudpn).2)
    have hdy : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by linarith only [hy]))
    have hpz1 : (p : ℝ) ≤ z₁ := by
      have hz1nn : 0 ≤ z₁ := by
        by_contra hlt
        have hfl0 : ⌊z₁⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [hlt])
        have := (Finset.mem_Icc.mp hpI).2; rw [hfl0] at this; have := hpPr.pos; omega
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hz1nn)
    have hDivP : (d * p * n) / p = d * n := by
      rw [show d * p * n = p * (d * n) by ring, Nat.mul_div_cancel_left _ hpPr.pos]
    have hDivDP : (d * p * n) / (d * p) = n := Nat.mul_div_cancel_left n (Nat.mul_pos hd1 hpPr.pos)
    refine ⟨⟨⟨d * p * n, p⟩, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmU⟩, by rwa [show u * (d * p * n) = u * d * p * n by ring]⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, show p ∣ d * p * n from ⟨d * n, by ring⟩, (Nat.pos_iff_ne_zero.mp hm1)⟩, hpGt, hpz1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hDivP]; exact dvd_mul_right d n,
        by rw [hDivP]; exact Nat.mul_ne_zero (by omega) (by omega)⟩, hdy, hdpy, hRoughD⟩,
        by rwa [hDivDP]⟩⟩, ?_⟩
    simp only [hDivDP]
  · rintro ⟨⟨m, p⟩, d⟩ hx
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).1).2).1
    have hdmp : d ∣ m / p := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1).1
    have hdp : d * p ∣ m := by obtain ⟨k, hk⟩ := hdmp; exact ⟨k, by have := Nat.mul_div_cancel' hpm; rw [hk] at this; linarith⟩
    have hEq : u * d * p * (m / (d * p)) = u * m := by
      calc u * d * p * (m / (d * p)) = u * ((d * p) * (m / (d * p))) := by ring
        _ = u * m := by rw [Nat.mul_div_cancel' hdp]
    rw [hEq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sep_prod2_Icc_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 4) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_box : ℝ) (L U : ℕ) (f : ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → x ^ ((1 : ℝ) / 10) ≤ B_sc → A_sc * B_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ‖f u v‖ ≤ ((u * v).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, f u v * apWeightC a (q₁ * q₂) (u * v)‖ ≤
            C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
              if u * v ∈ Finset.Icc L U then f u v * apWeightC a (q₁ * q₂) (u * v) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 2) B₀ 64 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_box L U f hx hQ1 hQ2 hQ34 hA1 hB10 hProd hL1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hB1 : 1 ≤ B_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hB10
  let N : Fin 2 → ℝ := ![A_sc, B_sc]
  let cUp : MonomialConstraint 2 := ⟨![1, 1], (U : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 2 := ⟨![-1, -1], ((L : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 2) := [cUp, cLo]
  let α : (Fin 2 → ℕ) → ℂ := fun n => f (n 0) (n 1)
  have hN1 : ∀ i : Fin 2, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 2, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_two] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 64 := by
    have h1 : cUp.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_two]; norm_num
    have h2 : cLo.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_two]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ B_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hB10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 2, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_two] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0) (n 1) (Fintype.mem_piFinset.mp hn 1)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L U := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos h0pos h1pos) (by exact_mod_cast hL1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 2, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
      { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
        ∑ t ∈ dyadicIoc A_sc ×ˢ dyadicIoc B_sc,
          if t.1 * t.2 ∈ Finset.Icc L U then f t.1 t.2 * apWeightC a q (t.1 * t.2) else 0 := by rw [Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn; exact ⟨e.symm n, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht; exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 2, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 2, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 2, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v) := fun q => by
      let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
        { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v)) =
          ∑ t ∈ Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1), f t.1 t.2 * apWeightC a q (t.1 * t.2) by rw [Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        exact ⟨e.symm n, Finset.mem_product.mpr ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
          by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
      · intro t _; simp [e, α, Fin.prod_univ_two]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
  have hCardG : (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (2 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 2 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 2
      _ = (Real.log x) ^ (2 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (2 * C_K) * (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (2 : ℝ) * (C_K : ℝ) = ((2 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (2 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sep_prod3_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo : ℝ) (L U : ℕ) (checkY dropFirst : Bool) (f : ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → x ^ ((1 : ℝ) / 10) ≤ C_sc → A_sc * B_sc * C_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 300) ≤ max A_sc B_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc,
          ‖f u v w‖ ≤ ((u * v * w).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂,
                f u v w * apWeightC a (q₁ * q₂) (u * v * w)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
              if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
                 (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
              then f u v w * apWeightC a (q₁ * q₂) (u * v * w) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 3) B₀ 120 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 300) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 300)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo L U checkY dropFirst f hx hQ1 hQ2 hQ34 hA1 hB1 hC10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hC1 : 1 ≤ C_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hC10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 300) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleC : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ C_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hC10)
  let N : Fin 3 → ℝ := ![A_sc, B_sc, C_sc]
  let cUp : MonomialConstraint 3 := ⟨if dropFirst then ![0, 1, 1] else ![1, 1, 1], (U : ℝ), false, 2, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨if dropFirst then ![0, -1, -1] else ![-1, -1, -1], ((L : ℝ))⁻¹, false, 2, by split_ifs <;> norm_num⟩
  let pivY : Fin 3 := if B_sc ≤ A_sc then 0 else 1
  let cY : MonomialConstraint 3 := ⟨![-1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 3) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 120 := by
    have h1 : cUp.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h2 : cLo.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleC
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hBA
        · exact hKle300.trans ((max_eq_left hBA) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hBA)) ▸ hMax300)
      · exact hKleC
      · exact hKleC
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_three] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 0 : ℝ) * (n 1 : ℝ) else True) ∧
       (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ≤ U := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_neg_one, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h1pos h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 0 : ℝ) * (n 1 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h0pos h1pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
        ∑ t ∈ (dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc,
          if (if checkY then y_lo < (t.1.1 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if dropFirst then t.1.2 * t.2 else t.1.1 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) by rw [Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _; simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sep_prod4_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo : ℝ) (L U : ℕ) (checkY tail2 : Bool) (f : ℕ → ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → 1 ≤ C_sc → x ^ ((1 : ℝ) / 10) ≤ D_sc → A_sc * B_sc * C_sc * D_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 300) ≤ max B_sc C_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc, ∀ z ∈ dyadicIoc D_sc,
          ‖f u v w z‖ ≤ ((u * v * w * z).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂, ∑ z ∈ Finset.Icc D₁ D₂,
                f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
              if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
                 (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
              then f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 4) B₀ 150 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 300) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 300)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo L U checkY tail2 f hx hQ1 hQ2 hQ34 hA1 hB1 hC1 hD10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hD1 : 1 ≤ D_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hD10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 300) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleD : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ D_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hD10)
  let N : Fin 4 → ℝ := ![A_sc, B_sc, C_sc, D_sc]
  let cUp : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, 1, 1] else ![0, 1, 1, 1], (U : ℝ), false, 3, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, -1, -1] else ![0, -1, -1, -1], ((L : ℝ))⁻¹, false, 3, by split_ifs <;> norm_num⟩
  let pivY : Fin 4 := if C_sc ≤ B_sc then 1 else 2
  let cY : MonomialConstraint 4 := ⟨![0, -1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 4) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2) (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 150 := by
    have h1 : cUp.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h2 : cLo.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleD
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hCB
        · exact hKle300.trans ((max_eq_left hCB) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hCB)) ▸ hMax300)
      · exact hKleD
      · exact hKleD
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 1 : ℝ) * (n 2 : ℝ) else True) ∧
       (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have h3pos : (0 : ℝ) < (n 3 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 3)).1; exact_mod_cast (show 0 < n 3 by omega)
    have hUp : cUp.holds n ↔ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ≤ U := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h1pos h2pos) h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h2pos h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 1 : ℝ) * (n 2 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, one_mul, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h1pos h2pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
        ∑ t ∈ ((dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc) ×ˢ dyadicIoc D_sc,
          if (if checkY then y_lo < (t.1.1.2 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if tail2 then t.1.2 * t.2 else t.1.1.2 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3),
            f u v w z * apWeightC a q (u * v * w * z) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3), f u v w z * apWeightC a q (u * v * w * z)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

lemma h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

lemma h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2 {α β γ δ : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (F : α → β → γ → δ → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ j ∈ J, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_3 {α β γ δ ι : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (T : Finset ι) (F : α → β → γ → δ → ι → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t :=
          Finset.sum_congr rfl fun i _ => h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2 S₁ S₂ J T (fun a b j t => F a b i j t)

lemma h5SieveAsymptotic_nat_log2_add_one_le_three_log {x : ℝ} {N : ℕ} (hx16 : 16 ≤ x) (hN : N ≤ ⌊x⌋₊) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hLogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hN0 : N = 0
  · subst hN0; simp; linarith only [hLogGe2]
  · have hPow : (2 : ℝ) ^ (Nat.log 2 N) ≤ x :=
      ((by exact_mod_cast Nat.pow_log_le_self 2 hN0 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ))).trans
        ((Nat.cast_le.mpr hN).trans (Nat.floor_le hxPos.le))
    have hLog := Real.log_le_log (by positivity) hPow
    rw [Real.log_pow] at hLog
    have hLog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    nlinarith only [hLog, hLog2, hLogGe2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

lemma h5SieveAsymptotic_nat_log2_add_one_le_four_log {x : ℝ} {N : ℕ} (hx16 : 16 ≤ x) (hN : (N : ℝ) ≤ 8 * x) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hLogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hN0 : N = 0
  · subst hN0; simp; linarith only [hLogGe2]
  · have hPow : (2 : ℝ) ^ (Nat.log 2 N) ≤ 8 * x :=
      ((by exact_mod_cast Nat.pow_log_le_self 2 hN0 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ))).trans hN
    have h8x : (8 * x : ℝ) ≤ x ^ 2 := by nlinarith only [hx16]
    have hLog := Real.log_le_log (by positivity) (hPow.trans h8x)
    rw [Real.log_pow, Real.log_pow] at hLog
    push_cast at hLog
    have hLog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 N : ℝ) ≤ 3 * Real.log x := by
      nlinarith only [hLog, hLog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    push_cast; linarith only [h1, hLogGe2]

lemma h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc (N : ℕ) :
    Finset.Ioc 1 N ⊆ (Finset.range (Nat.log 2 N + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := by
  rw [← Ioc_pow2_eq_biUnion_dyadicIoc (by norm_num : (0 : ℝ) ≤ 1) (Nat.log 2 N + 1)]
  intro u hu
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu
  have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  have hNlt : N ≤ ⌊(2 : ℝ) ^ (Nat.log 2 N + 1) * 1⌋₊ := by
    rw [mul_one]
    exact Nat.le_floor (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le)
  exact Finset.mem_Ioc.mpr ⟨hfl1 ▸ h1, h2.trans hNlt⟩

set_option maxHeartbeats 1800000 in
lemma h5SieveAsymptotic_buchstabAlpha_restrict_props
    {x z₁ y₁ B₀ : ℝ} {C_SW_d C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀) (_hx16 : 16 ≤ x)
    (hCSWdPos : ∀ A', 0 < C_SW_d A') (hCSWle : ∀ A', C_SW_d A' ≤ C_SW A')
    (hSWd : ∀ (N P' : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 300) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_d N
        (fun d => if IsRoughGt (z0Param x) d ∧ RoughWindows.IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0)) :
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    DivisorBounded B₀ α_d ∧
    RoughSupported (z0Param x) α_d ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α_d d else 0)) := by
  intro α_d
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1
    have hdDiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    dsimp [α_d]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_buchstabAlpha_le_one _ _ d).trans (Real.one_le_rpow hdDiv1 (by linarith only [hB0]))
    · rw [norm_zero]; positivity
  · intro d hne
    dsimp [α_d] at hne
    split_ifs at hne with hI
    · dsimp [buchstabAlpha] at hne
      split_ifs at hne with hcond
      · intro p hp hpd
        exact (hcond.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
      · simp at hne
    · exact (hne rfl).elim
  · intro D P' hD300 hD3 hD2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWd D P' hD3 hD300 hD2x) 1 ⌊y₁⌋₊
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWdPos A').le) (by linarith only [hD3]) h1
    have hFunEq : (fun d : ℕ => if RoughWindows.IsRoughGe P' d then α_d d else 0) =
        (fun d : ℕ => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then
          (if IsRoughGt (z0Param x) d ∧ RoughWindows.IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0) := by
      funext d; dsimp [α_d]
      by_cases hI : d ∈ Finset.Icc 1 ⌊y₁⌋₊
      · by_cases hP' : RoughWindows.IsRoughGe P' d
        · by_cases hZ0 : IsRoughGt (z0Param x) d
          · simp [hI, hP', hZ0]
          · simp only [hI, hP', hZ0, false_and, ↓reduceIte]
            have hZero : buchstabAlpha (z0Param x) z₁ d = 0 := by
              dsimp [buchstabAlpha]; split_ifs with hc
              · exfalso; apply hZ0; intro p hp hpd
                exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := hc.1; omega⟩)).1
              · rfl
            simp [hZero]
        · simp [hI, hP']
      · simp [hI]
    rw [hFunEq]
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hD3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hD3])) A'))

lemma h5SieveAsymptotic_prime_restrict_props
    {x B₀ : ℝ} {L_p U_p : ℕ} {C_SW_p C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWpPos : ∀ A', 0 < C_SW_p A') (hCSWle : ∀ A', C_SW_p A' ≤ C_SW A')
    (hSWp : ∀ (N : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 300) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_p N (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0)) :
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0
    DivisorBounded B₀ π_p ∧
    RoughSupported (z0Param x) π_p ∧
    (∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) := by
  intro π_p
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1
    have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
    dsimp [π_p]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
  · intro p hne
    dsimp [π_p] at hne
    split_ifs at hne with hI hPr
    · intro q hq hqp; rw [(Nat.prime_dvd_prime_iff_eq hq hPr.1).mp hqp]; exact hPr.2
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro P hP300 hP3 hP2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWp P hP3 hP300 hP2x) L_p U_p
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWpPos A').le) (by linarith only [hP3]) h1
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hP3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hP3])) A'))

lemma h5SieveAsymptotic_one1_restrict_props {x B₀ : ℝ} {C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWPos : ∀ A', 0 < C_SW A') :
    let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
    DivisorBounded B₀ one1 ∧
    RoughSupported (z0Param x) one1 ∧
    (∀ (E : ℝ), x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1) ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if RoughWindows.IsRoughGe P' d then one1 d else 0)) := by
  intro one1
  have hDiv : DivisorBounded B₀ one1 := fun u hu => by
    have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩
    dsimp [one1]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
  have hRough : RoughSupported (z0Param x) one1 := fun u hu => by
    have hu1 : u = 1 := by by_contra h; exact hu (by simp only [one1, h, ↓reduceIte])
    subst hu1; intro q hq hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  have hSW : ∀ (E : ℝ), x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1 := fun E _ hE3 _ => by
    intro A' _ L' U' hL' _ d q _ _ b _
    have hZero : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), one1 n * apWeightC b q n) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h1 : 1 < n := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have : 3 ≤ ⌊E⌋₊ := Nat.le_floor hE3; omega
        simp [one1, show n ≠ 1 by omega]
    rw [hZero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (hCSWPos A').le (by linarith only [hE3])) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hE3])) A')
  refine ⟨hDiv, hRough, hSW, fun D P' hD300 hD3 hD2x => ?_⟩
  have hEq : (fun d => if RoughWindows.IsRoughGe P' d then one1 d else 0) = one1 := by
    funext d; dsimp [one1]; by_cases hd1 : d = 1
    · subst hd1
      have hR : RoughWindows.IsRoughGe P' 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      simp [hR]
    · simp [hd1]
  rw [hEq]; exact hSW D hD300 hD3 hD2x

set_option maxHeartbeats 1800000 in
private lemma sieveAsymptotic_vterm_r0_part1_rewrite
    {a : ℤ} {x y₁ z₁ : ℝ} {L U q : ℕ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hLgeX4 : x / 4 ≤ (L : ℝ)) (hz1Lt : z₁ < x / 4) :
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let π₁ : ℕ → ℂ := fun p =>
      if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
    (∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
      ∑ n ∈ Finset.Icc 1 U,
        if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a q (p * n) else 0) =
    ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
  intro k_P k_N π₁ ν
  have hSw1 :
      (∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0) =
      ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
        ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
    calc _ = ∑ jP ∈ Finset.range k_P, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
          refine Finset.sum_congr rfl fun jP _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
            (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
      _ = _ := (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
  rw [hSw1]
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    fun p hp => h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN : Finset.Ioc 1 U ⊆ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubP]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
    have hNoN1 : (if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) 1 ∧ p * 1 ∈ Finset.Icc L U then apWeightC a q (p * 1) else 0) = 0 := by
      split_ifs with hc
      · exfalso
        have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
        have hLleP : x / 4 ≤ (p : ℝ) := hLgeX4.trans (by exact_mod_cast (show L ≤ p by simpa using (Finset.mem_Icc.mp hc.2.2).1))
        linarith only [hpLe, hLleP, hz1Lt]
      · rfl
    by_cases hU0 : U = 0
    · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      refine (Finset.sum_eq_zero fun n _ => ?_).symm
      have hNotI : n ∉ Finset.Icc 1 0 := by simp
      split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
    · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add]
      rw [← Finset.sum_subset hSubN]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
        have hyIff : y₁ < (p : ℝ) ↔ ⌊y₁⌋₊ + 1 ≤ p := by
          constructor
          · intro h; exact Nat.succ_le_of_lt ((Nat.floor_lt hY1pos.le).mpr h)
          · intro h; exact (Nat.floor_lt hY1pos.le).mp (by omega)
        by_cases hpy : y₁ < (p : ℝ)
        · have hpIn : p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := Finset.mem_Icc.mpr ⟨hyIff.mp hpy, (Finset.mem_Icc.mp hpI).2⟩
          simp only [π₁, ν, hpy, true_and, hpIn, hpPr, hpZ0, and_self, hnI, ↓reduceIte, mul_one]
          by_cases hR : RoughWindows.IsRoughGe (p : ℝ) n <;> by_cases hLU : p * n ∈ Finset.Icc L U <;>
            simp only [hR, hLU, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul]
        · have hpNot : p ∉ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := fun hm => hpy (hyIff.mpr (Finset.mem_Icc.mp hm).1)
          simp only [π₁, hpy, false_and, hpNot, ↓reduceIte, zero_mul, ite_self]
      · intro n hn hnNot
        have hnGt1 : 1 < n := by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
          have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
          exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
        have hnNotI : n ∉ Finset.Icc 1 U := fun hm => hnNot (Finset.mem_Ioc.mpr ⟨hnGt1, (Finset.mem_Icc.mp hm).2⟩)
        split_ifs <;> simp only [ν, hnNotI, ↓reduceIte, mul_zero, zero_mul]
  · intro p _ hpNot
    refine Finset.sum_eq_zero fun n _ => ?_
    have hπ0 : π₁ p = 0 := by
      dsimp [π₁]; split_ifs with hI hPr
      · exfalso; apply hpNot
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
          (Finset.mem_Icc.mp hI).2⟩, hPr⟩
      · rfl
      · rfl
    split_ifs <;> simp [hπ0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma sieveAsymptotic_vterm_r0_part1_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊2 * x⌋₊ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
                then apWeightC a (q₁ * q₂) (p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 300)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW_p A' := fun A' _ => hCSWpPos A'
  let A_dy : ℝ := A + 3
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s2, hCs2Pos, x_s2, hxs2_16, hSep2⟩ := h5SieveAsymptotic_sep_prod2_Icc_le 1 a A_dy 2 hAdyPos (by norm_num)
  let C_K2 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 1 + 4) + 300⌉₊
  let A_vb : ℝ := A_dy + (2 * C_K2 : ℝ)
  have hAvbPos : 0 < A_vb := by dsimp [A_vb]; positivity
  obtain ⟨C_vb, hCvbPos, hVb⟩ := TypePrep.vBounds ha hε hAvbPos le_rfl
    (by norm_num : (0 : ℝ) < 1 / 128) (by norm_num : (1 : ℝ) / 128 ≤ 1) hCSW
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (5 * ε₁) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 300) ∧ (64 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 5 * ε₁ by positivity)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (64 : ℝ)
    filter_upwards [h1, h2, h3] with x h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max x_s2 (max 16 x_ev)
  refine ⟨12 * (C_s2 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hxS2 : x_s2 ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := (le_max_left 16 x_ev).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h8eps, h4_300, h64_half⟩ := hxEv x ((le_max_right 16 x_ev).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, _, hY1z1, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hZ1ge1 : 1 ≤ z₁ := hY1ge1.trans hY1z1
  have hLgeX4 : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLlo
    linarith only [h1, h2, hx16]
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  have hUle2X : (U : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le (by linarith only [hxPos]))
  have hZ1leX : z₁ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (show (1 : ℝ) / 7 + 5 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hz1Lt : z₁ < x / 4 := by
    have h1 : 4 * z₁ < x := by
      calc 4 * z₁ ≤ x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 7 + 5 * ε₁) :=
            mul_le_mul_of_nonneg_right h4_300 (by positivity)
        _ = x ^ ((1 : ℝ) / 300 + 1 / 7 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    linarith only [h1]
  let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, hSWOneP'⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 1) le_rfl hCSWpPos
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
  have hDivν : DivisorBounded 1 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs <;> simp [hd1]
  let π₁ : ℕ → ℂ := fun p =>
    if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  obtain ⟨hDivπ1, hRoughπ1, hSWπ1⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := ⌊y₁⌋₊ + 1) (U_p := ⌊z₁⌋₊)
    (C_SW := C_SW_p) le_rfl hCSWpPos (fun _ => le_rfl) (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hZ1leX)
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 (by linarith only [hUle2X, hxPos])
  have hEach1 : ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖) ≤
      (C_s2 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jP _ jN _
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N, p * n ∈ Finset.Icc L U ∧ π₁ p ≠ 0
    · obtain ⟨p₀, hp0, n₀, hn0, hp0n0, hπ0ne⟩ := hNonzero
      have hp0In : p₀ ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := by by_contra h; exact hπ0ne (by simp only [π₁, h, ↓reduceIte])
      have hp0GtP : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0GtN : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hp0Le2P : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2N : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hp0LeZ1 : (p₀ : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity))
      have hPleZ1 : P ≤ z₁ := (hp0GtP.trans_le hp0LeZ1).le
      have hY1lt2P : y₁ < 2 * P := by
        have h1 : y₁ < (p₀ : ℝ) := (Nat.floor_lt hY1pos.le).mp (by have := (Finset.mem_Icc.mp hp0In).1; omega)
        linarith only [h1, hp0Le2P]
      have hPNhi : P * N ≤ 2 * x := by
        have h1 : P * N < (p₀ : ℝ) * (n₀ : ℝ) := mul_lt_mul'' hp0GtP hn0GtN (by linarith only [hP1]) (by linarith only [hN1])
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0n0).2
        linarith only [h1, h2, hUle2X]
      have hPNlo : x / 16 ≤ P * N := by
        have h1 : (L : ℝ) ≤ (p₀ : ℝ) * (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0n0).1
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ 4 * (P * N) := by nlinarith only [hp0Le2P, hn0Le2N, hP1, hN1]
        linarith only [hLgeX4, h1, h2]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * P ≤ N * P := by
          calc x ^ ((1 : ℝ) / 10) * P ≤ x ^ ((1 : ℝ) / 10) * z₁ := mul_le_mul_of_nonneg_left hPleZ1 (by positivity)
            _ = x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) := by dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x / 16 := by
              rw [le_div_iff₀ (by norm_num)]
              have h16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by linarith only [h64_half]
              calc x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) * 16 ≤ x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left h16 (by positivity)
                _ = x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁ + 1 / 2) := by rw [← Real.rpow_add hxPos]
                _ ≤ x := by
                    simpa only [Real.rpow_one] using
                      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                        (show (1 : ℝ) / 10 + 1 / 7 + 5 * ε₁ + 1 / 2 ≤ 1 by linarith only [hε1Le]))
            _ ≤ N * P := by linarith only [hPNlo]
        exact le_of_mul_le_mul_right h1 (by linarith only [hP1])
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]
          rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt2P]
      have hSep := hSep2 x Q₁ Q₂ P N C_vb L U (fun p n => if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0)
        hxS2 hQ1 hQ2 hQ34 hP1 hN10 (by linarith only [hPNhi]) hL1 hCvbPos.le
      refine hSep ?_ ?_
      · intro p hp n hn
        have hpn1 : 1 ≤ p * n := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hp).1; omega) (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have hd1 : (1 : ℝ) ≤ ((p * n).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
        split_ifs
        · rw [norm_mul]; dsimp [π₁, ν]
          have h1 : ‖(if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0 else 0)‖ ≤ 1 := by
            split_ifs <;> simp
          have h2 : ‖(if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
            _ ≤ ((p * n).divisors.card : ℝ) ^ 1 := by rw [pow_one]; exact hd1
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro P₁ P₂ N₁ N₂ hP1_lt hP2le hN1_lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n)) =
            ∑ d ∈ Finset.Icc 1 1, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                then one1 d * one1 e * π₁ p * one1 m * ν n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, one_mul, mul_one]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
          have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
          simp only [hR1, true_and]; split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x ((1 : ℝ) / 2) ((1 : ℝ) / 2) P ((1 : ℝ) / 2) N Q₁ Q₂ 1 1 1 1 P₁ P₂ 1 1 N₁ N₂
          one1 one1 π₁ one1 ν true hx16 hReg hQlo le_rfl le_rfl hP1 le_rfl (by linarith only [hN1])
          (by linarith only [hZ1ge1]) (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hPNlo, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = P * N / 8 by ring])
          (by linarith only [hPNhi, hxPos, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = P * N / 8 by ring])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP1_lt hP2le
          (by norm_num) (by norm_num) hN1_lt hN2le
          hDivOne hDivOne hDivπ1 hDivOne hDivν hRoughOne hRoughOne hRoughπ1
          (fun P' => hSWOneP' ((1 : ℝ) / 2) P') (hSWOne ((1 : ℝ) / 2)) (hSWπ1 P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases hLU : p * n ∈ Finset.Icc L U
          · simp [hLU, hNonzero p hp n hn hLU]
          · simp [hLU]
      dsimp only [P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_r0_part1_rewrite hY1pos (by positivity) hLgeX4 hz1Lt]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖ ≤
      ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jP jN =>
      ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if p * n ∈ Finset.Icc L U then (if RoughWindows.IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖)
  calc _ ≤ ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach1 jP hjP jN hjN)
    _ = (k_P : ℝ) * (k_N : ℝ) * ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkPle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 12 * (C_s2 + C_vb) * x * ((Real.log x) ^ 2 / (Real.log x) ^ (A + 3)) := by dsimp [A_dy]; ring
    _ ≤ 12 * (C_s2 + C_vb) * x * (1 / (Real.log x) ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
          ← Real.rpow_two (Real.log x), ← Real.rpow_add hlogPos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith only [hA])
    _ = 12 * (C_s2 + C_vb) * x / (Real.log x) ^ A := by ring

end
end MaynardReduction.Sieve
