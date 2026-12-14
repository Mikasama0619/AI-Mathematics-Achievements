import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VaughanSmooth

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TypeIIPart2.lean, Apache-2.0. Vaughan middle shell. Adapted to unconditional restricted
convolution and prime-window estimates. Both physical boxes
are taken from the private branch, retaining the sharp rough cutoff.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term2_pieceA_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep2 C_sm x_sep2 x Q₁ Q₂ N M : ℝ} {k₀ C_K2 L' U' U : ℕ}
    {f_Λ f_1 β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep2Pos : 0 < C_sep2) (hCsmPos : 0 < C_sm)
    (hBcomb1 : 1 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep2Le : (A + 4) + (3 * C_K2 : ℝ) ≤ A_box)
    (hUdef : U = ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊)
    (hxSep2 : x_sep2 ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (h128_320 : (128 : ℝ) ≤ x ^ ((3 : ℝ) / 20))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge12 : x ^ ((1 : ℝ) / 2) ≤ N) (hNge1 : 1 ≤ N)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hKuLe : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hf1Def : f_1 = fun ℓ => if IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0)
    (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1) (hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1)
    (hDivΛ : DivisorBounded 1 f_Λ) (hDivβ : DivisorBounded B₀ β)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSep2 : ∀ (x' Q₁' Q₂' K_s L_s M' C_box : ℝ) (L'' U'' : ℕ) (f₁ f₂ β' : ℕ → ℂ),
      x_sep2 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ K_s → x' ^ ((1 : ℝ) / 10) ≤ L_s → 1 ≤ M' → K_s * L_s * M' ≤ (2 * c₂) * x' →
      1 ≤ L'' → 0 ≤ C_box →
      (∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M',
        ‖f₁ k * f₂ ℓ * β' m‖ ≤ ((k * ℓ * m).divisors.card : ℝ) ^ k₀) →
      (∀ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ,
        ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ → ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
        ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
              f₁ k * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (k * ℓ * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 4) + (3 * C_K2 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M',
            if k * ℓ ∈ Finset.Icc L'' U'' then f₁ k * f₂ ℓ * β' m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖ ≤
        (C_sep2 + C_box) * x' / (Real.log x') ^ (A + 4))
    (hSm : ∀ (x' Q₁' Q₂' K_s L_s M' : ℝ) (K₁ K₂ L₁ L₂ M₁ M₂ : ℕ) (f₁ β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      (1 : ℝ) / 2 ≤ K_s → 1 ≤ L_s → 1 ≤ M' →
      (c₁ / 8) * x' ≤ K_s * L_s * M' → K_s * L_s * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ K_s * L_s →
      K_s * L_s ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      K_s ≤ 8 * (K_s * L_s) ^ ((1 : ℝ) / 4) →
      ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ → ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
      ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
      DivisorBounded B_comb f₁ → DivisorBounded B_comb β' →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x')),
              f₁ k * β' m * apWeightC a (q₁ * q₂) (k * m * ℓ)‖ ≤
        C_sm * x' / (Real.log x') ^ A_box) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if k * ℓ ∈ Finset.Icc L' U'
          then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖) ≤
    16 * (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 1) := by
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_u : ℕ := Nat.log 2 U + 1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  have hDyadA : ∀ q : ℕ,
      (∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
        if k * ℓ ∈ Finset.Icc L' U'
        then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (k * ℓ * m) else 0) =
      ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_ℓ,
        ∑ k ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if k * ℓ ∈ Finset.Icc L' U'
          then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a q (k * ℓ * m) else 0 := by
    intro q
    have h1 : Finset.Ioc 1 U = Finset.Ioc ⌊(1 : ℝ)⌋₊ U := by simp
    have h2 : Finset.Ioc 1 U' = Finset.Ioc ⌊(1 : ℝ)⌋₊ U' := by simp
    rw [h1, sum_Ioc_eq_sum_dyadic_filter le_rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIn : ∀ k ∈ dyadicIoc ((2 : ℝ) ^ i * 1),
        (if k ≤ U then ∑ ℓ ∈ Finset.Ioc 1 U',
          if k * ℓ ∈ Finset.Icc L' U'
          then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (k * ℓ * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if k * ℓ ∈ Finset.Icc L' U'
          then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a q (k * ℓ * m) else 0 := by
      intro k _
      rw [h2, sum_Ioc_eq_sum_dyadic_filter le_rfl]
      by_cases hkU : k ≤ U
      · simp only [hkU, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_one]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hℓU' : ℓ ≤ U'
        · simp only [hℓU', ↓reduceIte]; split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          · simp
        · simp only [hℓU', ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
      · simp only [hkU, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    simp only [mul_one] at hIn ⊢
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachA : ∀ i ∈ Finset.range K_u, ∀ j ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
            if k * ℓ ∈ Finset.Icc L' U'
            then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖) ≤
      (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 4) := by
    intro i _ j _
    let K_s : ℝ := (2 : ℝ) ^ i
    let L_s : ℝ := (2 : ℝ) ^ j
    have hK1 : 1 ≤ K_s := one_le_pow₀ (by norm_num)
    have hL1 : 1 ≤ L_s := one_le_pow₀ (by norm_num)
    by_cases hAct : K_s ≤ (U : ℝ) ∧ N / 4 ≤ K_s * L_s ∧ K_s * L_s ≤ 2 * N
    · obtain ⟨hKU, hKLlo, hKLhi⟩ := hAct
      have hUle : (U : ℝ) ≤ 4 * N ^ ((1 : ℝ) / 4) := by rw [hUdef]; exact Nat.floor_le (by positivity)
      have hLge10 : x ^ ((1 : ℝ) / 10) ≤ L_s := by
        have h1 : N ^ ((3 : ℝ) / 4) / 16 ≤ L_s := by
          have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
          have h2 : 16 * (K_s * L_s) ≤ (4 * N ^ ((1 : ℝ) / 4)) * (16 * L_s) := by nlinarith only [hKU, hUle, hL1]
          nlinarith only [h2, hKLlo, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
        have h2 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
          have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          rw [← Real.rpow_mul hxPos.le] at this
          simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
        have h16_320 : (16 : ℝ) ≤ x ^ ((3 : ℝ) / 20) := (by norm_num : (16 : ℝ) ≤ 128).trans h128_320
        calc x ^ ((1 : ℝ) / 10) ≤ x ^ ((3 : ℝ) / 8 - 3 / 20) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
          _ = x ^ ((3 : ℝ) / 8) / x ^ ((3 : ℝ) / 20) := Real.rpow_sub hxPos _ _
          _ ≤ N ^ ((3 : ℝ) / 4) / 16 := div_le_div₀ (by positivity) h2 (by norm_num) h16_320
          _ ≤ L_s := h1
      have hBd : ∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M,
          ‖(if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m‖ ≤ ((k * ℓ * m).divisors.card : ℝ) ^ k₀ := by
        intro k hk ℓ hℓ m hm
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖if k ≤ U then f_Λ k else 0‖ ≤ 1 := by split_ifs; exact hNormΛ k; simp
        have h2 : ‖if ℓ ≤ U' then f_1 ℓ else 0‖ ≤ 1 := by split_ifs; exact hNorm1 ℓ; simp
        rw [norm_mul, norm_mul]
        calc _ ≤ (1 * 1) * ((k * ℓ * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                (hβk0 m hm (k * ℓ * m) (dvd_mul_left m (k * ℓ)) (Nat.mul_pos (Nat.mul_pos hk1 hℓ1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep2 x Q₁ Q₂ K_s L_s M C_sm L' U' (fun k => if k ≤ U then f_Λ k else 0) (fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0) β
        hxSep2 hQ1 hQ2 hQ34 hK1 hLge10 hM1 (by nlinarith only [hKLhi, hNMhi, hM1]) hL'1 hCsmPos.le hBd ?_
      intro K₁ K₂ L₁ L₂ M₁ M₂ hK1' hK2' hL1' hL2' hM1' hM2'
      have hEqSm : ∀ q : ℕ,
          (∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a q (k * ℓ * m)) =
          ∑ k ∈ Finset.Icc K₁ (min K₂ U), ∑ m ∈ Finset.Icc M₁ M₂,
            ∑ ℓ ∈ (Finset.Icc L₁ (min L₂ U')).filter (IsRoughGt (z0Param x)),
              f_Λ k * β m * apWeightC a q (k * m * ℓ) := fun q => by
        symm
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkU : k ≤ U := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left L₂ U'))]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hℓU' : ℓ ≤ U' := (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)
            by_cases hr : IsRoughGt (z0Param x) ℓ
            · simp only [hkU, hℓU', hf1Def, hr, ↓reduceIte, mul_one]
              exact Finset.sum_congr rfl fun m _ => by rw [show k * m * ℓ = k * ℓ * m by ring]
            · simp only [hkU, hℓU', hf1Def, hr, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
          · intro ℓ hℓ hNot
            have hgt : ¬ ℓ ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 h⟩)
            exact Finset.sum_eq_zero fun m _ => by simp only [hgt, ↓reduceIte, mul_zero, zero_mul]
        · intro k hk hNot
          have hgt : ¬ k ≤ U := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
          exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [hgt, ↓reduceIte, zero_mul]
      simp_rw [hEqSm]
      have hQKL : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ K_s * L_s := by
        calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 4) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
              have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 4 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
              have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
              nlinarith only [h1, hnn]
          _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 4 := by
              rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
          _ ≤ N / 4 := div_le_div_of_nonneg_right hNlo (by norm_num)
          _ ≤ K_s * L_s := hKLlo
      have hKLhi' : K_s * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
        calc K_s * L_s ≤ 2 * N := hKLhi
          _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
              mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
          _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      have hK8 : K_s ≤ 8 * (K_s * L_s) ^ ((1 : ℝ) / 4) := by
        have h1 : N ^ ((1 : ℝ) / 4) ≤ (4 * (K_s * L_s)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith only [hNge1]) (by linarith only [hKLlo]) (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h4rt : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
          have h := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
        calc K_s ≤ 4 * N ^ ((1 : ℝ) / 4) := hKU.trans hUle
          _ ≤ 4 * (2 * (K_s * L_s) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h4rt (by positivity))) (by norm_num)
          _ = 8 * (K_s * L_s) ^ ((1 : ℝ) / 4) := by ring
      have hCall := hSm x Q₁ Q₂ K_s L_s M K₁ (min K₂ U) L₁ (min L₂ U') M₁ M₂ f_Λ β
        hx16 hReg hQlo (by linarith only [hK1]) hL1 hM1
        (by nlinarith only [hKLlo, hNMlo, hM1, hc1, hxPos])
        (by nlinarith only [hKLhi, hNMhi, hM1, hc1, hc12, hxPos]) hQKL hKLhi' hK8
        hK1' ((min_le_left _ _).trans hK2') hL1' ((min_le_left _ _).trans hL2') hM1' hM2'
        (typeII_divisorBounded_mono hBcomb1 hDivΛ)
        (typeII_divisorBounded_mono hB0leBcomb hDivβ)
      exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep2Le))
    · have hZero : ∀ q : ℕ,
          (∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
            if k * ℓ ∈ Finset.Icc L' U'
            then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a q (k * ℓ * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun ℓ hℓ => Finset.sum_eq_zero fun m _ => ?_
        by_cases hmem : k * ℓ ∈ Finset.Icc L' U'
        · by_cases hkU : k ≤ U
          · exfalso
            have hkGt : K_s < (k : ℝ) := by
              have : (⌊K_s⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
              linarith [Nat.lt_floor_add_one K_s]
            have hkLe : (k : ℝ) ≤ 2 * K_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith only [hK1]))
            have hℓGt : L_s < (ℓ : ℝ) := by
              have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ).1
              linarith [Nat.lt_floor_add_one L_s]
            have hℓLe : (ℓ : ℝ) ≤ 2 * L_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by linarith only [hL1]))
            have hpGt : N < (k : ℝ) * (ℓ : ℝ) := by
              have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((k * ℓ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
              push_cast at h1; linarith [Nat.lt_floor_add_one N]
            have hpLe : (k : ℝ) * (ℓ : ℝ) ≤ 2 * N := by
              have h1 : ((k * ℓ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
              push_cast at h1; exact h1.trans (Nat.floor_le (by linarith only [hNge1]))
            apply hAct
            refine ⟨hkGt.le.trans (by exact_mod_cast hkU), ?_, ?_⟩
            · have := mul_le_mul hkLe hℓLe (Nat.cast_nonneg _) (by linarith only [hK1]); linarith only [hpGt, this]
            · have := mul_lt_mul'' hkGt hℓGt (by linarith only [hK1]) (by linarith only [hL1]); linarith only [this, hpLe]
          · simp only [hmem, hkU, ↓reduceIte, zero_mul]
        · simp only [hmem, ↓reduceIte]
      dsimp only [K_s, L_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriA : ∀ q₁ q₂ : ℕ,
      ‖∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
        if k * ℓ ∈ Finset.Icc L' U'
        then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_ℓ,
        ‖∑ k ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if k * ℓ ∈ Finset.Icc L' U'
          then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖ :=
    fun q₁ q₂ => by rw [hDyadA]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwapA :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_ℓ,
            ‖∑ k ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
              if k * ℓ ∈ Finset.Icc L' U'
              then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖) =
      ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_ℓ,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
              if k * ℓ ∈ Finset.Icc L' U'
              then (if k ≤ U then f_Λ k else 0) * (if ℓ ≤ U' then f_1 ℓ else 0) * β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖ := by
    calc
      _ = ∑ q₁ ∈ _, ∑ i ∈ _, ∑ q₂ ∈ _, ∑ j ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ _, ∑ q₁ ∈ _, ∑ j ∈ _, ∑ q₂ ∈ _, _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_ℓ, ((C_sep2 + C_sm) * x / (Real.log x) ^ (A + 4)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriA q₁ q₂).trans_eq hSwapA).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hEachA i hi j hj)
    _ = (K_u : ℝ) * (K_ℓ : ℝ) * ((C_sep2 + C_sm) * x / (Real.log x) ^ (A + 4)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * ((C_sep2 + C_sm) * x / (Real.log x) ^ (A + 4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hKuLe hKℓLe (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 16 * (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 4 = (A + 2) + 2 by ring, Real.rpow_add hlogPos (A + 2) 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 16 * (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term2_pieceB_box_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sm C_comb x Q₁ Q₂ N M D_s K_s L_s : ℝ}
    {C_K3 U U' D₁ D₂ L₁ L₂ K₁ K₂ M₁ M₂ : ℕ}
    {C_rough C_conv1 C_conv2 C_SW_all : ℝ → ℝ} {f_μ f_Λ f_1 β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsmPos : 0 < C_sm) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_rough A') (max (C_conv1 A') (C_conv2 A')))
    (hCroughPos : ∀ A', 0 < C_rough A')
    (hCconv1Pos : ∀ A', 0 < C_conv1 A')
    (hCconv2Pos : ∀ A', 0 < C_conv2 A')
    (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (h256_8 : (256 : ℝ) ≤ x ^ ((1 : ℝ) / 8))
    (h3_16 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 16))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge12 : x ^ ((1 : ℝ) / 2) ≤ N) (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hD1 : 1 ≤ D_s) (hK1 : 1 ≤ K_s) (hL1 : 1 ≤ L_s)
    (hDKLlo : N / 8 ≤ D_s * K_s * L_s) (hDKLhi : D_s * K_s * L_s ≤ 2 * N)
    (hLloN : N ^ ((1 : ℝ) / 2) / 128 ≤ L_s) (hLge10 : x ^ ((1 : ℝ) / 10) ≤ L_s)
    (hD1' : ⌊D_s⌋₊ < D₁) (hD2' : D₂ ≤ ⌊2 * D_s⌋₊)
    (hL1' : ⌊L_s⌋₊ < L₁) (hL2' : L₂ ≤ ⌊2 * L_s⌋₊)
    (hK1' : ⌊K_s⌋₊ < K₁) (hK2' : K₂ ≤ ⌊2 * K_s⌋₊)
    (hM1' : ⌊M⌋₊ < M₁) (hM2' : M₂ ≤ ⌊2 * M⌋₊)
    (hf1Def : f_1 = fun ℓ => if IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hSWrough : ∀ L' : ℝ, 3 ≤ L' → x ^ ((1 : ℝ) / 20) ≤ L' → L' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_rough L' f_1)
    (hSWconv1 : ∀ (D' K' R' : ℝ) (D₁' D₂' K₁' K₂' : ℕ),
      3 ≤ D' → 1 ≤ K' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → K' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * K' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ K₁' → K₂' ≤ ⌊2 * K'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv1 R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc K₁' K₂') f_μ f_Λ))
    (hSWconv2 : ∀ (K' D' R' : ℝ) (K₁' K₂' D₁' D₂' : ℕ),
      3 ≤ K' → 1 ≤ D' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → D' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → K' * D' ≤ R' →
      ⌊K'⌋₊ < K₁' → K₂' ≤ ⌊2 * K'⌋₊ → 1 ≤ D₁' → D₂' ≤ ⌊2 * D'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv2 R' (restrictedConv (Finset.Icc K₁' K₂') (Finset.Icc D₁' D₂') f_Λ f_μ))
    (hSm : ∀ (x' Q₁' Q₂' R_s L_s' M' : ℝ) (R₁ R₂ L₁' L₂' M₁' M₂' : ℕ) (f₁ β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      (1 : ℝ) / 2 ≤ R_s → 1 ≤ L_s' → 1 ≤ M' →
      (c₁ / 8) * x' ≤ R_s * L_s' * M' → R_s * L_s' * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ R_s * L_s' →
      R_s * L_s' ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      R_s ≤ 8 * (R_s * L_s') ^ ((1 : ℝ) / 4) →
      ⌊R_s⌋₊ < R₁ → R₂ ≤ ⌊2 * R_s⌋₊ → ⌊L_s'⌋₊ < L₁' → L₂' ≤ ⌊2 * L_s'⌋₊ →
      ⌊M'⌋₊ < M₁' → M₂' ≤ ⌊2 * M'⌋₊ →
      DivisorBounded B_comb f₁ → DivisorBounded B_comb β' →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc R₁ R₂, ∑ m ∈ Finset.Icc M₁' M₂',
            ∑ ℓ ∈ (Finset.Icc L₁' L₂').filter (IsRoughGt (z0Param x')),
              f₁ u * β' m * apWeightC a (q₁ * q₂) (u * m * ℓ)‖ ≤
        C_sm * x' / (Real.log x') ^ A_box)
    (hCombBox : ∀ (x' Q₁' Q₂' R_s S_s M' : ℝ) (k_R k_S : ℕ) (f_R f_S β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      1 ≤ k_R → k_R ≤ 2 → 1 ≤ k_S → k_S ≤ 2 →
      1 ≤ R_s → 1 ≤ S_s → 1 ≤ M' →
      (c₁ / 8) * x' ≤ R_s * S_s * M' → R_s * S_s * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ R_s * S_s →
      R_s * S_s ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ R_s →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ S_s →
      DivisorBounded B_comb f_R → DivisorBounded B_comb f_S → DivisorBounded B_comb β' →
      RoughSupported (z0Param x') f_R → RoughSupported (z0Param x') f_S →
      (∀ i' ∈ Finset.range k_R, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * R_s) f_R) →
      (∀ j' ∈ Finset.range k_S, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * S_s) f_S) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Ioc ⌊R_s⌋₊ ⌊(2 : ℝ) ^ k_R * R_s⌋₊,
            ∑ ℓ ∈ Finset.Ioc ⌊S_s⌋₊ ⌊(2 : ℝ) ^ k_S * S_s⌋₊,
              ∑ m ∈ dyadicIoc M', f_R u * f_S ℓ * β' m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
        C_comb * x' / (Real.log x') ^ A_box) :
    let g_D : ℕ → ℂ := fun d => if d ≤ U then f_μ d else 0
    let g_K : ℕ → ℂ := fun k => if k ≤ U then f_Λ k else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_L ℓ * g_K k * β m * apWeightC a (q₁ * q₂) (d * ℓ * k * m)‖) ≤
    max (2 * C_sm) C_comb * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by
  intro g_D g_K g_L
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let I_D := Finset.Icc D₁ (min D₂ U)
  let I_K := Finset.Icc K₁ (min K₂ U)
  let I_L := Finset.Icc L₁ (min L₂ U')
  let I_M := Finset.Icc M₁ M₂
  let f_DK : ℕ → ℂ := restrictedConv I_D I_K f_μ f_Λ
  have hI_D1 : ∀ d ∈ I_D, 1 ≤ d := fun d hd => by
    have : 1 ≤ ⌊D_s⌋₊ := Nat.le_floor hD1; have := (Finset.mem_Icc.mp hd).1; omega
  have hI_K1 : ∀ k ∈ I_K, 1 ≤ k := fun k hk => by
    have : 1 ≤ ⌊K_s⌋₊ := Nat.le_floor hK1; have := (Finset.mem_Icc.mp hk).1; omega
  have hDivDK : DivisorBounded 3 f_DK := by
    simpa only [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using
      divisorBounded_restrictedConv (I₁ := I_D) (I₂ := I_K) zero_le_one zero_le_one hI_D1 hI_K1 hDivμ hDivΛ
  have hRoughDK : RoughSupported (z0Param x) f_DK := roughSupported_restrictedConv hRoughμ hRoughΛ
  have hDKmem : ∀ d ∈ I_D, ∀ k ∈ I_K, d * k ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊ := fun d hd k hk => by
    have hdGt : D_s < (d : ℝ) := by
      have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD1' (Finset.mem_Icc.mp hd).1)
      linarith [Nat.lt_floor_add_one D_s]
    have hdLe : (d : ℝ) ≤ 2 * D_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans ((min_le_left _ _).trans hD2'))).trans (Nat.floor_le (by linarith only [hD1]))
    have hkGt : K_s < (k : ℝ) := by
      have : (⌊K_s⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le hK1' (Finset.mem_Icc.mp hk).1)
      linarith [Nat.lt_floor_add_one K_s]
    have hkLe : (k : ℝ) ≤ 2 * K_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans ((min_le_left _ _).trans hK2'))).trans (Nat.floor_le (by linarith only [hK1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · by_contra hle; push Not at hle
      have h1 : ((d * k : ℕ) : ℝ) ≤ D_s * K_s := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      push_cast at h1
      have h2 := mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1])
      linarith only [h1, h2]
    · push_cast
      have h1 := mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1])
      linarith only [h1, show (2 * D_s) * (2 * K_s) = (2 : ℝ) ^ 2 * (D_s * K_s) by ring]
  have hCollapse : ∀ q : ℕ,
      (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
        g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m)) =
      ∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
        ∑ ℓ ∈ I_L, ∑ m ∈ I_M, f_DK u * f_1 ℓ * β m * apWeightC a q (u * ℓ * m) := by
    intro q
    have hTrim :
        (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m)) =
        ∑ ℓ ∈ I_L, ∑ m ∈ I_M, ∑ d ∈ I_D, ∑ k ∈ I_K, f_μ d * f_Λ k * (f_1 ℓ * β m * apWeightC a q (d * k * ℓ * m)) := by
      have hStep1 :
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m)) =
          ∑ d ∈ I_D, ∑ ℓ ∈ I_L, ∑ k ∈ I_K, ∑ m ∈ I_M,
            f_μ d * f_Λ k * (f_1 ℓ * β m * apWeightC a q (d * k * ℓ * m)) := by
        symm
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left D₂ U))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left L₂ U'))]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hℓU' : ℓ ≤ U' := (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U))]
            · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m _ => ?_
              have hkU : k ≤ U := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
              simp only [g_D, g_L, g_K, hdU, hℓU', hkU, ↓reduceIte]
              rw [show d * ℓ * k * m = d * k * ℓ * m by ring]; ring
            · intro k hk hNot
              have hgt : ¬ k ≤ U := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
              exact Finset.sum_eq_zero fun m _ => by simp only [g_K, hgt, ↓reduceIte, mul_zero, zero_mul]
          · intro ℓ hℓ hNot
            have hgt : ¬ ℓ ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 h⟩)
            exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [g_L, hgt, ↓reduceIte, mul_zero, zero_mul]
        · intro d hd hNot
          have hgt : ¬ d ≤ U := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
          exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
      rw [hStep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      calc
        (∑ d ∈ I_D, ∑ k ∈ I_K, ∑ m ∈ I_M, f_μ d * f_Λ k * (f_1 ℓ * β m * apWeightC a q (d * k * ℓ * m)))
            = ∑ d ∈ I_D, ∑ m ∈ I_M, ∑ k ∈ I_K, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hTrim]
    have hIn : ∀ ℓ ∈ I_L, ∀ m ∈ I_M,
        (∑ d ∈ I_D, ∑ k ∈ I_K, f_μ d * f_Λ k * (f_1 ℓ * β m * apWeightC a q (d * k * ℓ * m))) =
        ∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
          f_DK u * f_1 ℓ * β m * apWeightC a q (u * ℓ * m) := fun ℓ _ m _ =>
      (sum_mul_eq_sum_restrictedConv hDKmem (w := fun u => f_1 ℓ * β m * apWeightC a q (u * ℓ * m))).trans
        (Finset.sum_congr rfl fun u _ => by ring)
    calc
      _ = ∑ ℓ ∈ I_L, ∑ m ∈ I_M, ∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
            f_DK u * f_1 ℓ * β m * apWeightC a q (u * ℓ * m) :=
        Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun m hm => hIn ℓ hℓ m hm
      _ = ∑ ℓ ∈ I_L, ∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊, ∑ m ∈ I_M, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp_rw [hCollapse]
  by_cases hDKsmall : D_s * K_s ≤ 2 * N ^ ((1 : ℝ) / 4)
  · have hSplit2 : ∀ q : ℕ,
        (∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
          ∑ ℓ ∈ I_L, ∑ m ∈ I_M, f_DK u * f_1 ℓ * β m * apWeightC a q (u * ℓ * m)) =
        ∑ r ∈ Finset.range 2,
          ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊,
            ∑ m ∈ I_M, ∑ ℓ ∈ I_L.filter (IsRoughGt (z0Param x)),
              f_DK u * β m * apWeightC a q (u * m * ℓ) := fun q => by
      rw [Ioc_pow2_eq_biUnion_dyadicIoc (by positivity) 2,
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by positivity) 2)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hIoc : dyadicIoc ((2 : ℝ) ^ r * (D_s * K_s)) =
          Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊ := by
        ext u; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hR : IsRoughGt (z0Param x) ℓ
      · simp only [hf1Def, hR, ↓reduceIte, mul_one]; rw [show u * ℓ * m = u * m * ℓ by ring]
      · simp only [hf1Def, hR, ↓reduceIte, mul_zero, zero_mul]
    have hEachR : ∀ r ∈ Finset.range 2,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊,
              ∑ m ∈ I_M, ∑ ℓ ∈ I_L.filter (IsRoughGt (z0Param x)),
                f_DK u * β m * apWeightC a (q₁ * q₂) (u * m * ℓ)‖) ≤
        C_sm * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by
      intro r hr
      have hrLt : r < 2 := Finset.mem_range.mp hr
      let R_s : ℝ := (2 : ℝ) ^ r * (D_s * K_s)
      have hQ1 := hReg.1
      have hQ2 := hReg.2.1
      have hDK1 : 1 ≤ D_s * K_s := one_le_mul_of_one_le_of_one_le hD1 hK1
      have hDKL1 : 1 ≤ D_s * K_s * L_s := one_le_mul_of_one_le_of_one_le hDK1 hL1
      have h2rGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h2rLe2 : (2 : ℝ) ^ r ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r ≤ 1 by omega)).trans_eq (pow_one 2)
      have hR1 : 1 ≤ R_s := by dsimp [R_s]; exact one_le_mul_of_one_le_of_one_le h2rGe1 hDK1
      have hRLlo : N / 8 ≤ R_s * L_s := by
        have : D_s * K_s * L_s ≤ R_s * L_s := by
          dsimp [R_s]; rw [mul_assoc ((2 : ℝ) ^ r)]; exact le_mul_of_one_le_left (show 0 ≤ D_s * K_s * L_s by positivity) h2rGe1
        linarith only [hDKLlo, this]
      have hRLhi : R_s * L_s ≤ 4 * N := by
        have : R_s * L_s ≤ 2 * (D_s * K_s * L_s) := by
          dsimp [R_s]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2rLe2 (by positivity)
        linarith only [this, hDKLhi]
      have hQRL : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ R_s * L_s := by
        calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 8) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
              have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
              have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
              nlinarith only [h1, hnn]
          _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 8 := by
              rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
          _ ≤ N / 8 := div_le_div_of_nonneg_right hNlo (by norm_num)
          _ ≤ R_s * L_s := hRLlo
      have hRL47 : R_s * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
        calc R_s * L_s ≤ 4 * N := hRLhi
          _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
              mul_le_mul ((by norm_num : (4 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
          _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      have hR8 : R_s ≤ 8 * (R_s * L_s) ^ ((1 : ℝ) / 4) := by
        have h1 : N ^ ((1 : ℝ) / 4) ≤ (8 * (R_s * L_s)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith only [hNge1]) (by linarith only [hRLlo]) (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
          have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
        calc R_s ≤ 2 * (D_s * K_s) := by dsimp [R_s]; exact mul_le_mul_of_nonneg_right h2rLe2 (by positivity)
          _ ≤ 4 * N ^ ((1 : ℝ) / 4) := by linarith only [hDKsmall]
          _ ≤ 4 * (2 * (R_s * L_s) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by positivity) _))) (by norm_num)
          _ = 8 * (R_s * L_s) ^ ((1 : ℝ) / 4) := by ring
      have hCall := hSm x Q₁ Q₂ R_s L_s M (⌊R_s⌋₊ + 1) ⌊2 * R_s⌋₊ L₁ (min L₂ U') M₁ M₂ f_DK β
        hx16 hReg hQlo (by linarith only [hR1]) hL1 hM1
        (by nlinarith only [hRLlo, hNMlo, hM1, hc1, hxPos]) (by nlinarith only [hRLhi, hNMhi, hM1, hc1, hc12, hxPos])
        hQRL hRL47 hR8 (Nat.lt_succ_self _) le_rfl hL1' ((min_le_left _ _).trans hL2') hM1' hM2'
        (typeII_divisorBounded_mono hBcomb3 hDivDK) (typeII_divisorBounded_mono hB0leBcomb hDivβ)
      exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep3Le))
    have hSum2 :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
              ∑ ℓ ∈ I_L, ∑ m ∈ I_M, f_DK u * f_1 ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖) ≤
        2 * C_sm * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by
      have hTri : ∀ q₁ q₂ : ℕ,
          ‖∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
            ∑ ℓ ∈ I_L, ∑ m ∈ I_M, f_DK u * f_1 ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
          ∑ r ∈ Finset.range 2,
            ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊,
              ∑ m ∈ I_M, ∑ ℓ ∈ I_L.filter (IsRoughGt (z0Param x)),
                f_DK u * β m * apWeightC a (q₁ * q₂) (u * m * ℓ)‖ := fun q₁ q₂ => by
        rw [hSplit2]; exact norm_sum_le _ _
      have hSw :
          (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ∑ r ∈ Finset.range 2,
                ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊,
                  ∑ m ∈ I_M, ∑ ℓ ∈ I_L.filter (IsRoughGt (z0Param x)),
                    f_DK u * β m * apWeightC a (q₁ * q₂) (u * m * ℓ)‖) =
          ∑ r ∈ Finset.range 2,
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ r * (D_s * K_s)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ r * (D_s * K_s))⌋₊,
                  ∑ m ∈ I_M, ∑ ℓ ∈ I_L.filter (IsRoughGt (z0Param x)),
                    f_DK u * β m * apWeightC a (q₁ * q₂) (u * m * ℓ)‖ := by
        calc _ = ∑ q₁ ∈ _, ∑ r ∈ _, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      calc _ ≤ ∑ r ∈ Finset.range 2, (C_sm * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ))) :=
            ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
              (Finset.sum_le_sum hEachR)
        _ = 2 * C_sm * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by simp; ring
    exact hSum2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hDKbig : 2 * N ^ ((1 : ℝ) / 4) < D_s * K_s := lt_of_not_ge hDKsmall
    let f_S : ℕ → ℂ := fun ℓ => if ℓ ∈ I_L then f_1 ℓ else 0
    let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
    have hSubL : I_L ⊆ Finset.Ioc ⌊L_s⌋₊ ⌊(2 : ℝ) ^ 1 * L_s⌋₊ := fun ℓ hℓ => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
      exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hL2')⟩
    have hSubM : I_M ⊆ dyadicIoc M := fun m hm =>
      Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1' (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hM2'⟩
    have hEqComb : ∀ q : ℕ,
        (∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
          ∑ ℓ ∈ I_L, ∑ m ∈ I_M, f_DK u * f_1 ℓ * β m * apWeightC a q (u * ℓ * m)) =
        ∑ u ∈ Finset.Ioc ⌊D_s * K_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * K_s)⌋₊,
          ∑ ℓ ∈ Finset.Ioc ⌊L_s⌋₊ ⌊(2 : ℝ) ^ 1 * L_s⌋₊,
            ∑ m ∈ dyadicIoc M, f_DK u * f_S ℓ * β' m * apWeightC a q (u * ℓ * m) := fun q => by
      refine Finset.sum_congr rfl fun u _ => ?_
      symm; rw [← Finset.sum_subset hSubL]
      · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [← Finset.sum_subset hSubM]
        · refine Finset.sum_congr rfl fun m hm => by simp only [f_S, β', hℓ, hm, ↓reduceIte]
        · intro m _ hmNot; simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul]
      · intro ℓ _ hℓNot; exact Finset.sum_eq_zero fun m _ => by simp only [f_S, hℓNot, ↓reduceIte, mul_zero, zero_mul]
    simp_rw [hEqComb]
    have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
    have hQ1 := hReg.1
    have hQ2 := hReg.2.1
    have hDK1 : 1 ≤ D_s * K_s := one_le_mul_of_one_le_of_one_le hD1 hK1
    have hKL1 : 1 ≤ K_s * L_s := one_le_mul_of_one_le_of_one_le hK1 hL1
    have h4RSle : (4 * ((D_s * K_s) * L_s)) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
      have h1 : (4 * ((D_s * K_s) * L_s)) ^ ((1 : ℝ) / 4) ≤ (8 * N) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hDKLhi]) (by norm_num)
      have h2 : (8 * N) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
        Real.mul_rpow (by norm_num) (by linarith only [hNge1])
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by linarith only [hNge1]) _))
    have hR4 : (4 * ((D_s * K_s) * L_s)) ^ ((1 : ℝ) / 4) ≤ D_s * K_s := h4RSle.trans hDKbig.le
    have hS4 : (4 * ((D_s * K_s) * L_s)) ^ ((1 : ℝ) / 4) ≤ L_s := by
      have hN14 : (256 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := by
        have h1 : x ^ ((1 : ℝ) / 8) ≤ N ^ ((1 : ℝ) / 4) := by
          have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul hxPos.le] at this
          simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
        exact h256_8.trans h1
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) = N ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
      have h2N : 2 * N ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2) / 128 := by
        nlinarith only [hN14, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      exact h4RSle.trans (h2N.trans hLloN)
    have hQRS : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (D_s * K_s) * L_s := by
      calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 8) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
            have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
            have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
            nlinarith only [h1, hnn]
        _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 8 := by
            rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
        _ ≤ N / 8 := div_le_div_of_nonneg_right hNlo (by norm_num)
        _ ≤ (D_s * K_s) * L_s := hDKLlo
    have hRShi : (D_s * K_s) * L_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
      calc (D_s * K_s) * L_s ≤ 2 * N := hDKLhi
        _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
        _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
    have hSW_S : ∀ j' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * L_s) f_S := fun j' hj' => by
      have hj0 : j' = 0 := by have := Finset.mem_range.mp hj'; omega
      subst hj0; simp only [pow_zero, one_mul]
      have hL3 : 3 ≤ L_s := (h3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))).trans hLge10
      have hL20 : x ^ ((1 : ℝ) / 20) ≤ L_s := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hLge10
      have hL2x : L_s ≤ 2 * x := by
        have : L_s ≤ D_s * K_s * L_s := le_mul_of_one_le_left (by linarith only [hL1]) hDK1
        linarith only [this, hDKLhi, h4Nle2x, hNge1]
      have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWrough L_s hL3 hL20 hL2x) L₁ (min L₂ U')
      exact typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hCroughPos A').le, by rw [hCSWdef]; exact le_max_left _ _⟩) hL1 h1
    have hSW_R : ∀ i' ∈ Finset.range 2, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * (D_s * K_s)) f_DK := by
      intro i' hi'
      have hiLt : i' < 2 := Finset.mem_range.mp hi'
      let R' : ℝ := (2 : ℝ) ^ i' * (D_s * K_s)
      have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i' := one_le_pow₀ (by norm_num)
      have h2iLe2 : (2 : ℝ) ^ i' ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i' ≤ 1 by omega)).trans_eq (pow_one 2)
      have hDKge18 : x ^ ((1 : ℝ) / 8) ≤ D_s * K_s := by
        have h1 : x ^ ((1 : ℝ) / 8) ≤ N ^ ((1 : ℝ) / 4) := by
          have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul hxPos.le] at this
          simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
        linarith only [h1, hDKbig, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      have hR'3 : 3 ≤ R' := by
        have : (3 : ℝ) ≤ D_s * K_s := (h3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))).trans hDKge18
        dsimp [R']; nlinarith only [h2iGe1, this]
      have hR'20 : x ^ ((1 : ℝ) / 20) ≤ R' := by
        have h1 : x ^ ((1 : ℝ) / 20) ≤ D_s * K_s := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hDKge18
        dsimp [R']; nlinarith only [h2iGe1, h1, show (0 : ℝ) < x ^ ((1 : ℝ) / 20) by positivity]
      have hR'2x : R' ≤ 2 * x := by
        have h1 : R' ≤ 2 * (D_s * K_s * L_s) := by
          dsimp [R']
          have h2 : D_s * K_s ≤ D_s * K_s * L_s := le_mul_of_one_le_right (by positivity) hL1
          exact (mul_le_mul_of_nonneg_right h2iLe2 (by positivity)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
        linarith only [h1, hDKLhi, h4Nle2x, hNge1]
      have hD2x : D_s ≤ 2 * x := by
        have : D_s ≤ D_s * K_s * L_s := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hD1]) hKL1
        linarith only [this, hDKLhi, h4Nle2x, hNge1]
      have hK2x : K_s ≤ 2 * x := by
        have : K_s ≤ D_s * K_s * L_s := (le_mul_of_one_le_left (by linarith only [hK1]) hD1).trans (le_mul_of_one_le_right (by positivity) hL1)
        linarith only [this, hDKLhi, h4Nle2x, hNge1]
      have hMaxGe : x ^ ((1 : ℝ) / 16) ≤ max D_s K_s := by
        have hSq : (x ^ ((1 : ℝ) / 16)) ^ 2 ≤ (max D_s K_s) ^ 2 := by
          have h1 : (x ^ ((1 : ℝ) / 16)) ^ 2 = x ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; norm_num
          rw [h1]
          exact hDKge18.trans (by
            rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by linarith only [hK1]) (by positivity))
        have hRt := Real.sqrt_le_sqrt hSq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hRt
      by_cases hKleD : K_s ≤ D_s
      · have hD16 : x ^ ((1 : ℝ) / 16) ≤ D_s := by rwa [max_eq_left hKleD] at hMaxGe
        have hD3 : 3 ≤ D_s := h3_16.trans hD16
        have hD20 : x ^ ((1 : ℝ) / 20) ≤ D_s := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hD16
        have hConv := hSWconv1 D_s K_s R' D₁ (min D₂ U) K₁ (min K₂ U)
          hD3 hK1 hR'3 hD20 hD2x hK2x hR'20 hR'2x
          (by dsimp [R']; exact le_mul_of_one_le_left (by positivity) h2iGe1)
          hD1' ((min_le_left _ _).trans hD2') (by have : 1 ≤ ⌊K_s⌋₊ := Nat.le_floor hK1; omega) ((min_le_left _ _).trans hK2')
        exact typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 1 + 1 ≤ B_comb by linarith only [hBcomb3])
          (fun A' _ => ⟨(hCconv1Pos A').le, by rw [hCSWdef]; exact (le_max_left _ _).trans (le_max_right _ _)⟩)
          (by linarith only [hR'3]) hConv
      · have hDltK : D_s ≤ K_s := le_of_not_ge hKleD
        have hK16 : x ^ ((1 : ℝ) / 16) ≤ K_s := by rwa [max_eq_right hDltK] at hMaxGe
        have hK3 : 3 ≤ K_s := h3_16.trans hK16
        have hK20 : x ^ ((1 : ℝ) / 20) ≤ K_s := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hK16
        have hConv := hSWconv2 K_s D_s R' K₁ (min K₂ U) D₁ (min D₂ U)
          hK3 hD1 hR'3 hK20 hK2x hD2x hR'20 hR'2x
          (by dsimp [R']; rw [mul_comm K_s D_s]; exact le_mul_of_one_le_left (by positivity) h2iGe1)
          hK1' ((min_le_left _ _).trans hK2') (by have : 1 ≤ ⌊D_s⌋₊ := Nat.le_floor hD1; omega) ((min_le_left _ _).trans hD2')
        rw [← typeII_restrictedConv_comm I_D I_K f_μ f_Λ] at hConv
        exact typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 1 + 1 ≤ B_comb by linarith only [hBcomb3])
          (fun A' _ => ⟨(hCconv2Pos A').le, by rw [hCSWdef]; exact (le_max_right _ _).trans (le_max_right _ _)⟩)
          (by linarith only [hR'3]) hConv
    have hDivS : DivisorBounded B_comb f_S := fun n hn => by
      dsimp [f_S]; split_ifs
      · exact typeII_divisorBounded_mono hBcomb1 hDiv1 n hn
      · simp only [norm_zero]; positivity
    have hDivβ' : DivisorBounded B_comb β' := fun n hn => by
      dsimp [β']; split_ifs
      · exact typeII_divisorBounded_mono hB0leBcomb hDivβ n hn
      · simp only [norm_zero]; positivity
    have hRoughS : RoughSupported (z0Param x) f_S := fun ℓ hℓ => by
      dsimp [f_S] at hℓ; split_ifs at hℓ
      · exact hRough1 ℓ hℓ
      · exact (hℓ rfl).elim
    have hCall := hCombBox x Q₁ Q₂ (D_s * K_s) L_s M 2 1 f_DK f_S β'
      hx16 hReg hQlo (by omega) le_rfl le_rfl (by omega)
      (by nlinarith only [hD1, hK1]) hL1 hM1
      (by nlinarith only [hDKLlo, hNMlo, hM1, hc1, hxPos]) (by nlinarith only [hDKLhi, hNMhi, hM1, hc1, hc12, hxPos])
      hQRS hRShi hR4 hS4 (typeII_divisorBounded_mono hBcomb3 hDivDK) hDivS hDivβ'
      hRoughDK hRoughS hSW_R hSW_S
    exact (hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep3Le))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term2_pieceB_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep3 C_sm C_comb x_sep3 x Q₁ Q₂ N M : ℝ}
    {k₀ C_K3 L' U' U : ℕ}
    {C_rough C_conv1 C_conv2 C_SW_all : ℝ → ℝ}
    {f_μ f_Λ f_1 β : ℕ → ℂ}
    (hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep3Pos : 0 < C_sep3) (hCsmPos : 0 < C_sm) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_rough A') (max (C_conv1 A') (C_conv2 A')))
    (hCroughPos : ∀ A', 0 < C_rough A') (hCconv1Pos : ∀ A', 0 < C_conv1 A') (hCconv2Pos : ∀ A', 0 < C_conv2 A')
    (hxSep3 : x_sep3 ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (h128_320 : (128 : ℝ) ≤ x ^ ((3 : ℝ) / 20))
    (h256_8 : (256 : ℝ) ≤ x ^ ((1 : ℝ) / 8))
    (h3_16 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 16))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge12 : x ^ ((1 : ℝ) / 2) ≤ N) (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hUdef : U = ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊)
    (hKuLe : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hf1Def : f_1 = fun ℓ => if IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0)
    (hNormμ : ∀ d, ‖f_μ d‖ ≤ 1) (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1) (hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSWrough : ∀ L' : ℝ, 3 ≤ L' → x ^ ((1 : ℝ) / 20) ≤ L' → L' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_rough L' f_1)
    (hSWconv1 : ∀ (D' K' R' : ℝ) (D₁' D₂' K₁' K₂' : ℕ),
      3 ≤ D' → 1 ≤ K' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → K' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * K' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ K₁' → K₂' ≤ ⌊2 * K'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv1 R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc K₁' K₂') f_μ f_Λ))
    (hSWconv2 : ∀ (K' D' R' : ℝ) (K₁' K₂' D₁' D₂' : ℕ),
      3 ≤ K' → 1 ≤ D' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → D' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → K' * D' ≤ R' →
      ⌊K'⌋₊ < K₁' → K₂' ≤ ⌊2 * K'⌋₊ → 1 ≤ D₁' → D₂' ≤ ⌊2 * D'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv2 R' (restrictedConv (Finset.Icc K₁' K₂') (Finset.Icc D₁' D₂') f_Λ f_μ))
    (hSep3 : ∀ (x' Q₁' Q₂' D_s L_s K_s M' C_box : ℝ) (L'' U'' : ℕ) (g₁ g₂ g₃ β' : ℕ → ℂ),
      x_sep3 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ L_s → 1 ≤ K_s → 1 ≤ M' →
      D_s * L_s * K_s * M' ≤ (2 * c₂) * x' → 1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M',
        ‖g₁ d * g₂ ℓ * g₃ k * β' m‖ ≤ ((d * ℓ * k * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ L₁ L₂ K₁ K₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ →
        ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ → ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              g₁ d * g₂ ℓ * g₃ k * β' m * apWeightC a (q₁ * q₂) (d * ℓ * k * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 5) + (4 * C_K3 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M',
            if d * ℓ * k ∈ Finset.Icc L'' U'' then g₁ d * g₂ ℓ * g₃ k * β' m * apWeightC a (q₁ * q₂) (d * ℓ * k * m) else 0‖ ≤
        (C_sep3 + C_box) * x' / (Real.log x') ^ (A + 5))
    (hSm : ∀ (x' Q₁' Q₂' R_s L_s' M' : ℝ) (R₁ R₂ L₁' L₂' M₁' M₂' : ℕ) (f₁ β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      (1 : ℝ) / 2 ≤ R_s → 1 ≤ L_s' → 1 ≤ M' →
      (c₁ / 8) * x' ≤ R_s * L_s' * M' → R_s * L_s' * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ R_s * L_s' →
      R_s * L_s' ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      R_s ≤ 8 * (R_s * L_s') ^ ((1 : ℝ) / 4) →
      ⌊R_s⌋₊ < R₁ → R₂ ≤ ⌊2 * R_s⌋₊ → ⌊L_s'⌋₊ < L₁' → L₂' ≤ ⌊2 * L_s'⌋₊ →
      ⌊M'⌋₊ < M₁' → M₂' ≤ ⌊2 * M'⌋₊ →
      DivisorBounded B_comb f₁ → DivisorBounded B_comb β' →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ r ∈ Finset.Icc R₁ R₂, ∑ m ∈ Finset.Icc M₁' M₂',
            ∑ ℓ ∈ (Finset.Icc L₁' L₂').filter (IsRoughGt (z0Param x')),
              f₁ r * β' m * apWeightC a (q₁ * q₂) (r * m * ℓ)‖ ≤
        C_sm * x' / (Real.log x') ^ A_box)
    (hCombBox : ∀ (x' Q₁' Q₂' R_s S_s M' : ℝ) (k_R k_S : ℕ) (f_R f_S β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      1 ≤ k_R → k_R ≤ 2 → 1 ≤ k_S → k_S ≤ 2 →
      1 ≤ R_s → 1 ≤ S_s → 1 ≤ M' →
      (c₁ / 8) * x' ≤ R_s * S_s * M' → R_s * S_s * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ R_s * S_s →
      R_s * S_s ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ R_s →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ S_s →
      DivisorBounded B_comb f_R → DivisorBounded B_comb f_S → DivisorBounded B_comb β' →
      RoughSupported (z0Param x') f_R → RoughSupported (z0Param x') f_S →
      (∀ i ∈ Finset.range k_R, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i * R_s) f_R) →
      (∀ j ∈ Finset.range k_S, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j * S_s) f_S) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ r ∈ Finset.Ioc ⌊R_s⌋₊ ⌊(2 : ℝ) ^ k_R * R_s⌋₊,
            ∑ s ∈ Finset.Ioc ⌊S_s⌋₊ ⌊(2 : ℝ) ^ k_S * S_s⌋₊,
              ∑ m ∈ dyadicIoc M', f_R r * f_S s * β' m * apWeightC a (q₁ * q₂) (r * s * m)‖ ≤
        C_comb * x' / (Real.log x') ^ A_box) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
    64 * (C_sep3 + max (2 * C_sm) C_comb) * x / (Real.log x) ^ (A + 1) := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_u : ℕ := Nat.log 2 U + 1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  let C_box3 : ℝ := max (2 * C_sm) C_comb
  let g_D : ℕ → ℂ := fun d => if d ≤ U then f_μ d else 0
  let g_K : ℕ → ℂ := fun k => if k ≤ U then f_Λ k else 0
  let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
  have hDyadB : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_u, ∑ t ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if d * ℓ * k ∈ Finset.Icc L' U'
          then g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m) else 0 := by
    intro q
    have h1 : Finset.Ioc 1 U = Finset.Ioc ⌊(1 : ℝ)⌋₊ U := by simp
    have h2 : Finset.Ioc 1 U' = Finset.Ioc ⌊(1 : ℝ)⌋₊ U' := by simp
    rw [h1, sum_Ioc_eq_sum_dyadic_filter le_rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_one]
    have hInD : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i),
        (if d ≤ U then ∑ k ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_u, ∑ t ∈ Finset.range K_ℓ,
          ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
            if d * ℓ * k ∈ Finset.Icc L' U'
            then g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m) else 0 := by
      intro d _
      rw [sum_Ioc_eq_sum_dyadic_filter le_rfl]
      by_cases hdU : d ≤ U
      · simp only [hdU, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_one]
        have hInK : ∀ k ∈ dyadicIoc ((2 : ℝ) ^ j),
            (if k ≤ U then ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
            ∑ t ∈ Finset.range K_ℓ, ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
              if d * ℓ * k ∈ Finset.Icc L' U'
              then g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m) else 0 := by
          intro k _
          rw [h2, sum_Ioc_eq_sum_dyadic_filter le_rfl]
          by_cases hkU : k ≤ U
          · simp only [hkU, ↓reduceIte]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [mul_one]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hComm : d * k * ℓ = d * ℓ * k := by ring
            by_cases hℓU' : ℓ ≤ U'
            · simp only [hℓU', g_D, g_K, g_L, hdU, hkU, ↓reduceIte, hComm]
              split_ifs
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
              · simp
            · simp only [hℓU', g_L, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
          · simp only [hkU, g_K, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hInK, Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
      · simp only [hdU, g_D, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hInD, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hEachB : ∀ i ∈ Finset.range K_u, ∀ j ∈ Finset.range K_u, ∀ t ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
            if d * ℓ * k ∈ Finset.Icc L' U'
            then g_D d * g_L ℓ * g_K k * β m * apWeightC a (q₁ * q₂) (d * ℓ * k * m) else 0‖) ≤
      (C_sep3 + C_box3) * x / (Real.log x) ^ (A + 5) := by
    intro i _ j _ t _
    let D_s : ℝ := (2 : ℝ) ^ i
    let K_s : ℝ := (2 : ℝ) ^ j
    let L_s : ℝ := (2 : ℝ) ^ t
    have hD1 : 1 ≤ D_s := one_le_pow₀ (by norm_num)
    have hK1 : 1 ≤ K_s := one_le_pow₀ (by norm_num)
    have hL1 : 1 ≤ L_s := one_le_pow₀ (by norm_num)
    by_cases hAct : D_s ≤ (U : ℝ) ∧ K_s ≤ (U : ℝ) ∧ N / 8 ≤ D_s * K_s * L_s ∧ D_s * K_s * L_s ≤ 2 * N
    · obtain ⟨hDU, hKU, hDKLlo, hDKLhi⟩ := hAct
      have hUle : (U : ℝ) ≤ 4 * N ^ ((1 : ℝ) / 4) := by rw [hUdef]; exact Nat.floor_le (by positivity)
      have hDKle : D_s * K_s ≤ 16 * N ^ ((1 : ℝ) / 2) := by
        have h1 := mul_le_mul (hDU.trans hUle) (hKU.trans hUle) (by linarith only [hK1]) (by positivity)
        have hEq : (4 * N ^ ((1 : ℝ) / 4)) * (4 * N ^ ((1 : ℝ) / 4)) = 16 * N ^ ((1 : ℝ) / 2) := by
          have h2 : N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) = N ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
          linarith only [h2, show (4 * N ^ ((1 : ℝ) / 4)) * (4 * N ^ ((1 : ℝ) / 4)) =
            16 * (N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4)) by ring]
        linarith only [h1, hEq]
      have hLloN : N ^ ((1 : ℝ) / 2) / 128 ≤ L_s := by
        have hEq : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by rw [← Real.rpow_add (by linarith only [hNge1])]; norm_num
        have h1 : 8 * (D_s * K_s * L_s) ≤ (16 * N ^ ((1 : ℝ) / 2)) * (8 * L_s) := by nlinarith only [hDKle, hL1]
        nlinarith only [h1, hDKLlo, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 2) by positivity]
      have hLge10 : x ^ ((1 : ℝ) / 10) ≤ L_s := by
        have h1 : x ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hxPos.le] at this
          simpa only [show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] using this
        calc x ^ ((1 : ℝ) / 10) = x ^ ((1 : ℝ) / 4 - 3 / 20) := by norm_num
          _ = x ^ ((1 : ℝ) / 4) / x ^ ((3 : ℝ) / 20) := Real.rpow_sub hxPos _ _
          _ ≤ N ^ ((1 : ℝ) / 2) / 128 := div_le_div₀ (by positivity) h1 (by norm_num) h128_320
          _ ≤ L_s := hLloN
      have hBd : ∀ d ∈ dyadicIoc D_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M,
          ‖g_D d * g_L ℓ * g_K k * β m‖ ≤ ((d * ℓ * k * m).divisors.card : ℝ) ^ k₀ := by
        intro d hd ℓ hℓ k hk m hm
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖g_D d‖ ≤ 1 := by dsimp [g_D]; split_ifs; exact hNormμ d; simp
        have h2 : ‖g_L ℓ‖ ≤ 1 := by dsimp [g_L]; split_ifs; exact hNorm1 ℓ; simp
        have h3 : ‖g_K k‖ ≤ 1 := by dsimp [g_K]; split_ifs; exact hNormΛ k; simp
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ ((1 * 1) * 1) * ((d * ℓ * k * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num))
                (hβk0 m hm (d * ℓ * k * m) (dvd_mul_left m (d * ℓ * k))
                  (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hℓ1) hk1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep3 x Q₁ Q₂ D_s L_s K_s M C_box3 L' U' g_D g_L g_K β
        hxSep3 hQ1 hQ2 hQ34 hD1 hLge10 hK1 hM1
        (by nlinarith only [hDKLhi, hNMhi, hM1, show D_s * L_s * K_s * M = (D_s * K_s * L_s) * M by ring])
        hL'1 (by dsimp [C_box3]; positivity) hBd ?_
      intro D₁ D₂ L₁ L₂ K₁ K₂ M₁ M₂ hD1' hD2' hL1' hL2' hK1' hK2' hM1' hM2'
      exact vaughan_term2_pieceB_box_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
        hε hc1 hc12 hCsmPos hCcombPos hBcomb1 hBcomb3 hB0leBcomb hAsep3Le
        hCSWdef hCroughPos hCconv1Pos hCconv2Pos hx16 h8eps h256_8 h3_16 hReg hQlo
        hM1 hNMlo hNMhi hNlo hNhi hNge12 hNge1 h4Nle2x
        hD1 hK1 hL1 hDKLlo hDKLhi hLloN hLge10
        hD1' hD2' hL1' hL2' hK1' hK2' hM1' hM2' hf1Def
        hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1
        hSWrough hSWconv1 hSWconv2 hSm hCombBox
    · have hZero : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M,
            if d * ℓ * k ∈ Finset.Icc L' U'
            then g_D d * g_L ℓ * g_K k * β m * apWeightC a q (d * ℓ * k * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ =>
          Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hmem
        · by_cases hdu : d ≤ U ∧ k ≤ U
          · exfalso
            have hdGt : D_s < (d : ℝ) := by
              have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
              linarith [Nat.lt_floor_add_one D_s]
            have hdLe : (d : ℝ) ≤ 2 * D_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith only [hD1]))
            have hkGt : K_s < (k : ℝ) := by
              have : (⌊K_s⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
              linarith [Nat.lt_floor_add_one K_s]
            have hkLe : (k : ℝ) ≤ 2 * K_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith only [hK1]))
            have hℓGt : L_s < (ℓ : ℝ) := by
              have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ).1
              linarith [Nat.lt_floor_add_one L_s]
            have hℓLe : (ℓ : ℝ) ≤ 2 * L_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by linarith only [hL1]))
            have hpGt : N < (d : ℝ) * (k : ℝ) * (ℓ : ℝ) := by
              have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * ℓ * k : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
              push_cast at h1; linarith [Nat.lt_floor_add_one N]
            have hpLe : (d : ℝ) * (k : ℝ) * (ℓ : ℝ) ≤ 2 * N := by
              have h1 : ((d * ℓ * k : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
              push_cast at h1; linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith only [hNge1])]
            apply hAct
            refine ⟨hdGt.le.trans (by exact_mod_cast hdu.1), hkGt.le.trans (by exact_mod_cast hdu.2), ?_, ?_⟩
            · have h1 := mul_le_mul (mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1])) hℓLe (Nat.cast_nonneg _) (by positivity)
              linarith only [hpGt, h1]
            · have h1 := mul_lt_mul'' (mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1])) hℓGt (by positivity) (by linarith only [hL1])
              linarith only [h1, hpLe]
          · by_cases hd1' : d ≤ U
            · have hk1' : ¬ k ≤ U := fun h => hdu ⟨hd1', h⟩
              simp [g_K, hk1']
            · simp [g_D, hd1']
        · rfl
      dsimp only [D_s, K_s, L_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriB : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_u, ∑ t ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
          if d * ℓ * k ∈ Finset.Icc L' U'
          then g_D d * g_L ℓ * g_K k * β m * apWeightC a (q₁ * q₂) (d * ℓ * k * m) else 0‖ := fun q₁ q₂ => by
    rw [hDyadB]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSwapB := sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range K_u) (Finset.range K_u) (Finset.range K_ℓ)
    (fun q₁ q₂ i j t =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j), ∑ m ∈ dyadicIoc M,
        if d * ℓ * k ∈ Finset.Icc L' U'
        then g_D d * g_L ℓ * g_K k * β m * apWeightC a (q₁ * q₂) (d * ℓ * k * m) else 0‖)
  calc
    _ ≤ ∑ i ∈ Finset.range K_u, ∑ j ∈ Finset.range K_u, ∑ t ∈ Finset.range K_ℓ,
          ((C_sep3 + C_box3) * x / (Real.log x) ^ (A + 5)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriB q₁ q₂).trans_eq hSwapB).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEachB i hi j hj t ht)
    _ = (K_u : ℝ) * (K_u : ℝ) * (K_ℓ : ℝ) * ((C_sep3 + C_box3) * x / (Real.log x) ^ (A + 5)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * (4 * Real.log x) * ((C_sep3 + C_box3) * x / (Real.log x) ^ (A + 5)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hKuLe hKuLe (Nat.cast_nonneg _) (by positivity)) hKℓLe (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    _ = 64 * (C_sep3 + C_box3) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 5 = (A + 2) + 3 by ring, Real.rpow_add hlogPos (A + 2) 3, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 64 * (C_sep3 + C_box3) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by dsimp [C_box3]; positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma vaughan_term2_le

    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        X₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Finset.Icc L' U',
              (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
                (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                  (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                  (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
                (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) *
              (∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (n * m))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let k₀ : ℕ := ⌈B₀⌉₊
  let B_comb : ℝ := max B₀ 3
  have hBcomb1 : 1 ≤ B_comb := le_trans (by norm_num) (le_max_right B₀ 3)
  have hBcomb3 : 3 ≤ B_comb := le_max_right B₀ 3
  let A_sep2 : ℝ := A + 4
  let A_sep3 : ℝ := A + 5
  let C_K2 : ℕ := ⌈2 * A_sep2 + (2 : ℝ) ^ (4 * k₀ + 6) + 300⌉₊
  let C_K3 : ℕ := ⌈2 * A_sep3 + (2 : ℝ) ^ (4 * k₀ + 8) + 300⌉₊
  let A_box : ℝ := max (A_sep2 + (3 * C_K2 : ℝ)) (A_sep3 + (4 * C_K3 : ℝ))
  have hAboxPos : 0 < A_box := lt_of_lt_of_le (by dsimp [A_sep2]; positivity) (le_max_left _ _)

  obtain ⟨C_rough, hCroughPos, hSWrough⟩ := siegelWalfiszSubinterval_rough_gt (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_mu, hCmuPos, hSWmu⟩ := siegelWalfiszSubinterval_moebius_rough (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_lam, hClamPos, hSWlam⟩ := siegelWalfiszSubinterval_vonMangoldt_rough (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_conv1, hCconv1Pos, hSWconv1⟩ := siegelWalfiszSubinterval_convolve (ε := 1 / 20) (B₁ := 1) (B₂ := 1)
    (c₂ := 1) (C_SW₁ := C_mu) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hCmuPos A')
  obtain ⟨C_conv2, hCconv2Pos, hSWconv2⟩ := siegelWalfiszSubinterval_convolve (ε := 1 / 20) (B₁ := 1) (B₂ := 1)
    (c₂ := 1) (C_SW₁ := C_lam) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hClamPos A')
  let C_SW_all : ℝ → ℝ := fun A' => max (C_rough A') (max (C_conv1 A') (C_conv2 A'))
  obtain ⟨C_sep2, hCsep2Pos, x_sep2, hxSep2_16, hSep2⟩ :=
    vaughan_two_var_separated_le k₀ a A_sep2 (2 * c₂) (by dsimp [A_sep2]; positivity) (by linarith)
  obtain ⟨C_sep3, hCsep3Pos, x_sep3, hxSep3_16, hSep3⟩ :=
    vaughan_three_var_separated_le k₀ a A_sep3 (2 * c₂) (by dsimp [A_sep3]; positivity) (by linarith)
  obtain ⟨C_sm, hCsmPos, hSm⟩ := q1q2_smooth_box_le (B₀ := B_comb) ha hε hAboxPos (by linarith only [hBcomb1])
    (show 0 < c₁ / 8 by linarith) (show c₁ / 8 ≤ 4 * c₂ by linarith)
  obtain ⟨C_comb, hCcombPos, hCombBox⟩ := q1q2_combined_box_le (C_SW := C_SW_all) ha hε hAboxPos
    hBcomb1 (show 0 < c₁ / 8 by linarith) (show c₁ / 8 ≤ 4 * c₂ by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (256 : ℝ) ≤ x ^ ((1 : ℝ) / 8) ∧ (128 : ℝ) ≤ x ^ ((3 : ℝ) / 20) ∧
      (3 : ℝ) ≤ x ^ ((1 : ℝ) / 16) ∧ (4 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
    have h1 := (tendsto_rpow_atTop (show 0 < ε₁ / 2 by linarith)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop (256 : ℝ)
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    have hx1' : (1 : ℝ) ≤ x := by linarith
    exact ⟨hx1,
      hx2.trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num)),
      ((by norm_num : (128 : ℝ) ≤ 256).trans hx2).trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num)),
      (by norm_num : (3 : ℝ) ≤ 256).trans hx2,
      ((by norm_num : (4 : ℝ) ≤ 256).trans hx2).trans (Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num))⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max x_sep2 (max x_sep3 (max 16 x₁))
  let C_box3 : ℝ := max (2 * C_sm) C_comb
  let C_big : ℝ := 2 * (16 * (C_sep2 + C_sm) + 64 * (C_sep3 + C_box3))
  refine ⟨C_big, by dsimp [C_big, C_box3]; positivity, X₀, hxSep2_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hxBig hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ U
  have hxSep2 : x_sep2 ≤ x := (le_max_left _ _).trans hxBig
  have hxSep3 : x_sep3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
  have hx16 : 16 ≤ x := hxSep2_16.trans hxSep2
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2xPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  obtain ⟨h8eps, h256_8, h128_320, h3_16, h4_37⟩ :=
    hx₁ x ((le_max_right 16 x₁).trans ((le_max_right x_sep3 _).trans ((le_max_right x_sep2 _).trans hxBig)))
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge1 : 1 ≤ N := (Real.one_le_rpow (by linarith) (by norm_num)).trans hNge12
  have h4Nle2x : 4 * N ≤ 2 * x := by
    have hN47 : N ≤ x ^ ((4 : ℝ) / 7) := hNhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2le : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := (by norm_num : (2 : ℝ) ≤ 4).trans h4_37
    calc 4 * N = 2 * (2 * N) := by ring
      _ ≤ 2 * (x ^ ((3 : ℝ) / 7) * x ^ ((4 : ℝ) / 7)) := mul_le_mul_of_nonneg_left (mul_le_mul h2le hN47 (by linarith) (by positivity)) (by norm_num)
      _ = 2 * x := by rw [← Real.rpow_add hxPos]; norm_num
  have hL'1 : 1 ≤ L' := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hNge1; omega
  have hUge1 : 1 ≤ U := Nat.le_floor (by have : (1 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := Real.one_le_rpow hNge1 (by norm_num); linarith)
  have hUle2x : U ≤ ⌊2 * x⌋₊ := by
    dsimp [U]
    exact Nat.floor_mono (by
      have h1 : N ^ ((1 : ℝ) / 4) ≤ N := by
        simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hNge1 (show (1 : ℝ) / 4 ≤ 1 by norm_num))
      linarith only [h1, h4Nle2x])
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)

  let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  let f_Λ : ℕ → ℂ := fun k =>
    if k ≤ ⌊2 * x⌋₊ ∧ IsRoughGt (z0Param x) k
    then ((ArithmeticFunction.vonMangoldt k / Real.log (2 * x) : ℝ) : ℂ) else 0
  let f_1 : ℕ → ℂ := fun ℓ => if IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
  have hNormμ : ∀ d, ‖f_μ d‖ ≤ 1 := fun d => by
    dsimp [f_μ]; split_ifs
    · rw [Complex.norm_intCast]
      rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h0 | hne
      · simp [h0]
      · have hsq : Squarefree d := by by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    · simp
  have hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1 := fun k => by
    dsimp [f_Λ]; split_ifs with hk
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog2xPos.le),
        div_le_one hlog2xPos]
      by_cases hk0 : k = 0
      · subst hk0; simp [ArithmeticFunction.map_zero, hlog2xPos.le]
      · have hkLe : (k : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hk.1).trans (Nat.floor_le (by linarith))
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) hkLe)
    · simp
  have hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1 := fun ℓ => by dsimp [f_1]; split_ifs <;> simp
  have hDiv1_of : ∀ {f : ℕ → ℂ}, (∀ n, ‖f n‖ ≤ 1) → DivisorBounded 1 f := fun hf n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
    exact (hf n).trans (by simpa using hd1)
  have hDivμ : DivisorBounded 1 f_μ := hDiv1_of hNormμ
  have hDivΛ : DivisorBounded 1 f_Λ := hDiv1_of hNormΛ
  have hDiv1 : DivisorBounded 1 f_1 := hDiv1_of hNorm1
  have hRoughμ : RoughSupported (z0Param x) f_μ := fun d hd => by by_contra h; exact hd (by simp [f_μ, h])
  have hRoughΛ : RoughSupported (z0Param x) f_Λ := fun k hk => by by_contra h; exact hk (by simp [f_Λ, h])
  have hRough1 : RoughSupported (z0Param x) f_1 := fun ℓ hℓ => by by_contra h; exact hℓ (by simp [f_1, h])

  have hU2_lt_L' : U * U < L' := by
    have hUle : (U : ℝ) ≤ 4 * N ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hN14 : (16 : ℝ) < N ^ ((1 : ℝ) / 2) := by
      have h1 : x ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul hxPos.le] at this; simpa only [show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] using this
      have h2 : (16 : ℝ) < x ^ ((1 : ℝ) / 4) := by
        have := (by norm_num : (16 : ℝ) < 256).trans_le h256_8
        exact this.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact h2.trans_le h1
    have h16N : (U : ℝ) * (U : ℝ) < N := by
      have hSq : (4 * N ^ ((1 : ℝ) / 4)) * (4 * N ^ ((1 : ℝ) / 4)) = 16 * N ^ ((1 : ℝ) / 2) := by
        have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) = N ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (by linarith)]; norm_num
        linarith only [hEq, show (4 * N ^ ((1 : ℝ) / 4)) * (4 * N ^ ((1 : ℝ) / 4)) =
          16 * (N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4)) by ring]
      have hEq2 : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by rw [← Real.rpow_add (by linarith)]; norm_num
      have h1 := mul_le_mul hUle hUle (Nat.cast_nonneg _) (by positivity)
      nlinarith only [h1, hSq, hN14, hEq2, show (0 : ℝ) < N ^ ((1 : ℝ) / 2) by positivity]
    have hL'gt : N < (L' : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast hL'
      linarith [Nat.lt_floor_add_one N]
    exact_mod_cast (h16N.trans hL'gt)
  have hRewrite : ∀ q : ℕ,
      (∑ n ∈ Finset.Icc L' U',
        (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
            (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
          (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) *
        (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
      ((Real.log (2 * x) : ℝ) : ℂ) *
      ((∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if k * ℓ ∈ Finset.Icc L' U'
          then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (k * ℓ * m) else 0) +
       (∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0)) := by
    intro q
    have hScale :
        (∑ n ∈ Finset.Icc L' U',
          (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
            (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
        ((Real.log (2 * x) : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc L' U',
          (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U), f_μ d * f_Λ (r / d)) * f_1 (n / r)) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
      have hrdLe : r / d ≤ ⌊2 * x⌋₊ := (Finset.mem_filter.mp hd).2.2.trans hUle2x
      dsimp [f_μ, f_Λ]
      simp only [hrdLe, true_and]
      split_ifs
      · have hne : ((Real.log (2 * x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog2xPos.ne'
        push_cast; field_simp [hne]
      all_goals simp
    rw [hScale, sum_Icc_vaughan2_eq_sum_mul3 hL'1 f_μ f_Λ f_1 (fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))]
    congr 1
    have hSpD : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hDropKL : ∀ d ∈ Finset.Icc 1 U,
        (∑ k ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U' then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
        ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U' then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 := by
      intro d hd
      have hdU := (Finset.mem_Icc.mp hd).2
      rw [hSpD, Finset.sum_insert (by simp)]
      have hk1Zero : (∑ ℓ ∈ Finset.Icc 1 U', if d * 1 * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ 1 * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * 1 * ℓ * m) else 0) = 0 :=
        Finset.sum_eq_zero fun ℓ _ => by
          have hf0 : f_Λ 1 = 0 := by simp [f_Λ, ArithmeticFunction.vonMangoldt_apply_one]
          simp [hf0]
      rw [hk1Zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkU := (Finset.mem_Ioc.mp hk).2
      by_cases hU'1 : 1 ≤ U'
      · have hSpL : Finset.Icc 1 U' = insert 1 (Finset.Ioc 1 U') := by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hSpL, Finset.sum_insert (by simp)]
        have hNot : ¬ d * k * 1 ∈ Finset.Icc L' U' := by
          have hdk : d * k ≤ U * U := Nat.mul_le_mul hdU hkU
          simp only [mul_one, Finset.mem_Icc]; omega
        simp only [hNot, ↓reduceIte, zero_add]
      · rw [Finset.Icc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega)]
    rw [Finset.sum_congr rfl hDropKL, hSpD, Finset.sum_insert (by simp)]
    congr 1
    have hfμ1 : f_μ 1 = 1 := by
      have hR1 : IsRoughGt (z0Param x) 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      simp [f_μ, hR1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [hfμ1, one_mul]
  let K_u : ℕ := Nat.log 2 U + 1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  have hKuLe : (K_u : ℝ) ≤ 4 * Real.log x :=
    nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hUle2x).trans (Nat.floor_le (by linarith))).trans (by linarith))
  have hKℓLe : (K_ℓ : ℝ) ≤ 4 * Real.log x :=
    nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith))).trans (by linarith only [h4Nle2x, hxPos]))

  have hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀ := fun m hm r hmr hr1 => by
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hdivM : (m.divisors.card : ℝ) ≤ (r.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hmr))
    have hdm1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
    calc ‖β m‖ ≤ (m.divisors.card : ℝ) ^ B₀ := hDivβ m hm1
      _ ≤ (m.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hdm1 (Nat.le_ceil B₀)
      _ = (m.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
      _ ≤ (r.divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hdivM k₀

  have hPieceA :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
            if k * ℓ ∈ Finset.Icc L' U'
            then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0‖) ≤
      16 * (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 1) :=
    vaughan_term2_pieceA_le (B_comb := B_comb) (A_box := A_box) (C_K2 := C_K2)
      hε hc1 hc12 hCsep2Pos hCsmPos hBcomb1 (le_max_left B₀ 3) (le_max_left _ _) rfl
      hxSep2 hx16 h8eps h128_320 hReg hQlo hQ34 hM1 hNMlo hNMhi hNlo hNhi hNge12 hNge1
      hL' hU' hL'1 hKuLe hKℓLe rfl hNormΛ hNorm1 hDivΛ hDivβ hβk0 hSep2 hSm

  have hSW_fΛ_gen : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ := fun K' hK3 hK20 hK2x => by
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWlam x K' hx16 hK3 hK20 hK2x) 1 ⌊2 * x⌋₊
    have hEqf : (fun k => if k ∈ Finset.Icc 1 ⌊2 * x⌋₊ then
          (if IsRoughGt (z0Param x) k then ((ArithmeticFunction.vonMangoldt k / Real.log (2 * x) : ℝ) : ℂ) else 0) else 0) = f_Λ := by
      funext k; dsimp [f_Λ]
      by_cases hk0 : k = 0
      · subst hk0; simp [ArithmeticFunction.map_zero]
      · simp only [Finset.mem_Icc, show 1 ≤ k by omega, true_and]
        by_cases h1' : k ≤ ⌊2 * x⌋₊ <;> by_cases h2' : IsRoughGt (z0Param x) k <;> simp [h1', h2']
    rwa [hEqf] at h1
  have hPieceB :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
            if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
      64 * (C_sep3 + C_box3) * x / (Real.log x) ^ (A + 1) :=
    vaughan_term2_pieceB_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
      hε hc1 hc12 hCsep3Pos hCsmPos hCcombPos hBcomb1 hBcomb3 (le_max_left B₀ 3) (le_max_right _ _)
      rfl hCroughPos hCconv1Pos hCconv2Pos hxSep3 hx16 h8eps h128_320 h256_8 h3_16 hReg hQlo hQ34
      hM1 hNMlo hNMhi hNlo hNhi hNge12 hNge1 h4Nle2x hL' hU' hL'1 rfl hKuLe hKℓLe rfl
      hNormμ hNormΛ hNorm1 hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1 hβk0
      (fun L' h3 h20 h2x => hSWrough x L' hx16 h3 h20 h2x)
      (fun D' K' R' D₁' D₂' K₁' K₂' hD3 hK1' hR'3 hD20 hD2x hK2x hR'20 hR'2x hDKR hD1a hD2a hK1a hK2a =>
        hSWconv1 x D' K' R' D₁' D₂' K₁' K₂' f_μ f_Λ hx16 hD3 hK1' hR'3 hD20 hD2x hK2x hR'20 hR'2x
          (by simpa only [one_mul] using hDKR)
          hD1a hD2a hK1a hK2a hDivμ hDivΛ hRoughμ hRoughΛ (hSWmu x D' hx16 hD3 hD20 hD2x))
      (fun K' D' R' K₁' K₂' D₁' D₂' hK3 hD1' hR'3 hK20 hK2x hD2x hR'20 hR'2x hKDR hK1a hK2a hD1a hD2a =>
        hSWconv2 x K' D' R' K₁' K₂' D₁' D₂' f_Λ f_μ hx16 hK3 hD1' hR'3 hK20 hK2x hD2x hR'20 hR'2x
          (by simpa only [one_mul] using hKDR)
          hK1a hK2a hD1a hD2a hDivΛ hDivμ hRoughΛ hRoughμ (hSW_fΛ_gen K' hK3 hK20 hK2x))
      hSep3 hSm hCombBox

  simp_rw [hRewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2xPos.le, ← Finset.mul_sum]
  have hTriAB :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖(∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
              if k * ℓ ∈ Finset.Icc L' U'
              then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0) +
           (∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)‖) ≤
      (16 * (C_sep2 + C_sm) + 64 * (C_sep3 + C_box3)) * x / (Real.log x) ^ (A + 1) := by
    have h1 := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
        norm_add_le
          (∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
            if k * ℓ ∈ Finset.Icc L' U'
            then f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (k * ℓ * m) else 0)
          (∑ d ∈ Finset.Ioc 1 U, ∑ k ∈ Finset.Ioc 1 U, ∑ ℓ ∈ Finset.Ioc 1 U',
            if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)
    simp only [Finset.sum_add_distrib] at h1
    linarith only [h1, hPieceA, hPieceB, show
      16 * (C_sep2 + C_sm) * x / (Real.log x) ^ (A + 1) + 64 * (C_sep3 + C_box3) * x / (Real.log x) ^ (A + 1) =
      (16 * (C_sep2 + C_sm) + 64 * (C_sep3 + C_box3)) * x / (Real.log x) ^ (A + 1) by ring]
  calc
    _ ≤ (2 * Real.log x) * ((16 * (C_sep2 + C_sm) + 64 * (C_sep3 + C_box3)) * x / (Real.log x) ^ (A + 1)) :=
      mul_le_mul hLog2xLe hTriAB (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = C_big * x / (Real.log x) ^ A := by
      dsimp [C_big]
      rw [Real.rpow_add hlogPos A 1, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']

end
end MaynardReduction.TypeBox
