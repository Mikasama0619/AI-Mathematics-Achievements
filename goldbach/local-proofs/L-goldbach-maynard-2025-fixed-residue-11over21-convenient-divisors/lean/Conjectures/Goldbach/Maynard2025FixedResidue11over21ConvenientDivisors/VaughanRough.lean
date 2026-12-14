import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VaughanMiddle
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhysicalDispersion

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TypeIIPart3 and TypeIIPart4.lean, Apache-2.0. The upper Vaughan shell uses the private unconditional
paired convolution. Replace the nonprime remainder by two
divisor tickets on the shifted product, outside the fixed finite range.
-/
namespace MaynardReduction.TypeBox
open Finset Filter TripleDispersion TripleBDH TripleBoxes RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma vaughan_term3_pieceA_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep2 C_comb x_sep2 x Q₁ Q₂ N M : ℝ} {k₀ C_K2 L' U' U : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ} {f_μ f_Λ β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep2Pos : 0 < C_sep2) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep2Le : (A + 4) + (3 * C_K2 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hCmuPos : ∀ A', 0 < C_mu A') (hClamPos : ∀ A', 0 < C_lam A')
    (hxSep2 : x_sep2 ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ))
    (hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ))
    (hUge10 : x ^ ((1 : ℝ) / 10) ≤ (U : ℝ))
    (hUge3 : (3 : ℝ) ≤ (U : ℝ)) (hUge1 : (1 : ℝ) ≤ (U : ℝ))
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hNormμ : ∀ d, ‖f_μ d‖ ≤ 1) (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ)
    (hSWmu : ∀ D' : ℝ, 3 ≤ D' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_mu D' f_μ)
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSep2 : ∀ (x' Q₁' Q₂' D_s K_s M' C_box : ℝ) (L'' U'' : ℕ) (f₁ f₂ β' : ℕ → ℂ),
      x_sep2 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ K_s → 1 ≤ M' → D_s * K_s * M' ≤ (2 * c₂) * x' →
      1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M',
        ‖f₁ d * f₂ k * β' m‖ ≤ ((d * k * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ K₁ K₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ →
        ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              f₁ d * f₂ k * β' m * apWeightC a (q₁ * q₂) (d * k * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 4) + (3 * C_K2 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M',
            if d * k ∈ Finset.Icc L'' U'' then f₁ d * f₂ k * β' m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ ≤
        (C_sep2 + C_box) * x' / (Real.log x') ^ (A + 4))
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
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
          if d * k ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
    16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) := by
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
  let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
  let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
  have hDyadA : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
        if d * k ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0 := by
    intro q
    have hIoc : Finset.Ioc U U' = Finset.Ioc ⌊(U : ℝ)⌋₊ U' := by simp
    rw [hIoc, sum_Ioc_eq_sum_dyadic_filter hUge1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIn : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)),
        (if d ≤ U' then ∑ k ∈ Finset.Ioc ⌊(U : ℝ)⌋₊ U',
          if d * k ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0 := by
      intro d _
      rw [sum_Ioc_eq_sum_dyadic_filter hUge1]
      by_cases hdU' : d ≤ U'
      · simp only [hdU', ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hkU' : k ≤ U'
        · simp only [hkU', g_D, g_K, hdU', ↓reduceIte]; split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          · simp
        · simp only [hkU', g_K, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
      · simp only [hdU', g_D, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachA : ∀ i ∈ Finset.range K_ℓ, ∀ j ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
            if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
      (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4) := by
    intro i _ j _
    let D_s : ℝ := (2 : ℝ) ^ i * (U : ℝ)
    let K_s : ℝ := (2 : ℝ) ^ j * (U : ℝ)
    have hDgeU : (U : ℝ) ≤ D_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num); dsimp [D_s]; nlinarith only [this, hUge1]
    have hKgeU : (U : ℝ) ≤ K_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); dsimp [K_s]; nlinarith only [this, hUge1]
    have hD1 : 1 ≤ D_s := hUge1.trans hDgeU
    have hK1 : 1 ≤ K_s := hUge1.trans hKgeU
    by_cases hAct : N / 4 ≤ D_s * K_s ∧ D_s * K_s ≤ 2 * N
    · obtain ⟨hDKlo, hDKhi⟩ := hAct
      have hBd : ∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M,
          ‖g_D d * g_K k * β m‖ ≤ ((d * k * m).divisors.card : ℝ) ^ k₀ := by
        intro d hd k hk m hm
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖g_D d‖ ≤ 1 := by dsimp [g_D]; split_ifs; exact hNormμ d; simp
        have h2 : ‖g_K k‖ ≤ 1 := by dsimp [g_K]; split_ifs; exact hNormΛ k; simp
        rw [norm_mul, norm_mul]
        calc _ ≤ (1 * 1) * ((d * k * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                (hβk0 m hm (d * k * m) (dvd_mul_left m (d * k)) (Nat.mul_pos (Nat.mul_pos hd1 hk1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep2 x Q₁ Q₂ D_s K_s M C_comb L' U' g_D g_K β
        hxSep2 hQ1 hQ2 hQ34 hD1 (hUge10.trans hKgeU) hM1 (by nlinarith only [hDKhi, hNMhi, hM1]) hL'1 hCcombPos.le hBd ?_
      intro D₁ D₂ K₁ K₂ M₁ M₂ hD1' hD2' hK1' hK2' hM1' hM2'
      let I_D := Finset.Icc D₁ (min D₂ U')
      let I_K := Finset.Icc K₁ (min K₂ U')
      let I_M := Finset.Icc M₁ M₂
      let f_R : ℕ → ℂ := fun d => if d ∈ I_D then f_μ d else 0
      let f_S : ℕ → ℂ := fun k => if k ∈ I_K then f_Λ k else 0
      let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
      have hSubD : I_D ⊆ Finset.Ioc ⌊D_s⌋₊ ⌊(2 : ℝ) ^ 1 * D_s⌋₊ := fun d hd => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hD1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hD2')⟩
      have hSubK : I_K ⊆ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊ := fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hK2')⟩
      have hSubM : I_M ⊆ dyadicIoc M := fun m hm =>
        Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1' (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hM2'⟩
      have hEqC : ∀ q : ℕ,
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_K k * β m * apWeightC a q (d * k * m)) =
          ∑ d ∈ Finset.Ioc ⌊D_s⌋₊ ⌊(2 : ℝ) ^ 1 * D_s⌋₊,
            ∑ k ∈ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊,
              ∑ m ∈ dyadicIoc M, f_R d * f_S k * β' m * apWeightC a q (d * k * m) := fun q => by
        have hTrim :
            (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              g_D d * g_K k * β m * apWeightC a q (d * k * m)) =
            ∑ d ∈ I_D, ∑ k ∈ I_K, ∑ m ∈ I_M, f_μ d * f_Λ k * β m * apWeightC a q (d * k * m) := by
          symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left D₂ U'))]
          · refine Finset.sum_congr rfl fun d hd => ?_
            have hdU' : d ≤ U' := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U'))]
            · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m _ => ?_
              have hkU' : k ≤ U' := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
              simp only [g_D, g_K, hdU', hkU', ↓reduceIte]
            · intro k hk hNot
              have hgt : ¬ k ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
              exact Finset.sum_eq_zero fun m _ => by simp only [g_K, hgt, ↓reduceIte, mul_zero, zero_mul]
          · intro d hd hNot
            have hgt : ¬ d ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
            exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
        rw [hTrim]; symm; rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_subset hSubK]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [← Finset.sum_subset hSubM]
            · exact Finset.sum_congr rfl fun m hm => by simp only [f_R, f_S, β', hd, hk, hm, ↓reduceIte]
            · intro m _ hmNot; simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul]
          · intro k _ hkNot; exact Finset.sum_eq_zero fun m _ => by simp only [f_S, hkNot, ↓reduceIte, mul_zero, zero_mul]
        · intro d _ hdNot; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [f_R, hdNot, ↓reduceIte, zero_mul]
      simp_rw [hEqC]
      have h4DK : (4 * (D_s * K_s)) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
        have h1 : (4 * (D_s * K_s)) ^ ((1 : ℝ) / 4) ≤ (8 * N) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hDKhi]) (by norm_num)
        have h2 : (8 * N) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by linarith only [hNge1])
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by linarith only [hNge1]) _))
      have hQDK : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ D_s * K_s := by
        calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 4) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
              have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 4 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
              have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
              nlinarith only [h1, hnn]
          _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 4 := by
              rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
          _ ≤ N / 4 := div_le_div_of_nonneg_right hNlo (by norm_num)
          _ ≤ D_s * K_s := hDKlo
      have hDK47 : D_s * K_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
        calc D_s * K_s ≤ 2 * N := hDKhi
          _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
              mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
          _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      have hD2x : D_s ≤ 2 * x := by
        have : D_s ≤ D_s * K_s := by nlinarith only [hD1, hK1]
        linarith only [this, hDKhi, h4Nle2x, hNge1]
      have hK2x : K_s ≤ 2 * x := by
        have : K_s ≤ D_s * K_s := by nlinarith only [hD1, hK1]
        linarith only [this, hDKhi, h4Nle2x, hNge1]
      have hSW_R : ∀ i' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * D_s) f_R := fun i' hi' => by
        have hi0 : i' = 0 := by have := Finset.mem_range.mp hi'; omega
        subst hi0; simp only [pow_zero, one_mul]
        have h1 := siegelWalfiszSubinterval_restrict_Icc
          (hSWmu D_s (hUge3.trans hDgeU) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hDgeU)) hD2x) D₁ (min D₂ U')
        exact typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hCmuPos A').le, by rw [hCSWdef]; exact le_max_left _ _⟩) hD1 h1
      have hSW_S : ∀ j' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * K_s) f_S := fun j' hj' => by
        have hj0 : j' = 0 := by have := Finset.mem_range.mp hj'; omega
        subst hj0; simp only [pow_zero, one_mul]
        have h1 := siegelWalfiszSubinterval_restrict_Icc
          (hSW_fΛ K_s (hUge3.trans hKgeU) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hKgeU)) hK2x) K₁ (min K₂ U')
        exact typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hClamPos A').le, by rw [hCSWdef]; exact (le_max_left _ _).trans (le_max_right _ _)⟩) hK1 h1
      have hDivR : DivisorBounded B_comb f_R := fun n hn => by
        dsimp [f_R]; split_ifs
        · exact typeII_divisorBounded_mono hBcomb1 hDivμ n hn
        · simp only [norm_zero]; positivity
      have hDivS : DivisorBounded B_comb f_S := fun n hn => by
        dsimp [f_S]; split_ifs
        · exact typeII_divisorBounded_mono hBcomb1 hDivΛ n hn
        · simp only [norm_zero]; positivity
      have hDivβ' : DivisorBounded B_comb β' := fun n hn => by
        dsimp [β']; split_ifs
        · exact typeII_divisorBounded_mono hB0leBcomb hDivβ n hn
        · simp only [norm_zero]; positivity
      have hRoughR : RoughSupported (z0Param x) f_R := fun d hd => by
        dsimp [f_R] at hd; split_ifs at hd
        · exact hRoughμ d hd
        · exact (hd rfl).elim
      have hRoughS : RoughSupported (z0Param x) f_S := fun k hk => by
        dsimp [f_S] at hk; split_ifs at hk
        · exact hRoughΛ k hk
        · exact (hk rfl).elim
      have hCall := hCombBox x Q₁ Q₂ D_s K_s M 1 1 f_R f_S β'
        hx16 hReg hQlo le_rfl (by omega) le_rfl (by omega) hD1 hK1 hM1
        (by nlinarith only [hDKlo, hNMlo, hM1, hc1, hxPos]) (by nlinarith only [hDKhi, hNMhi, hM1, hc1, hc12, hxPos])
        hQDK hDK47 (h4DK.trans (hUge2N14.trans hDgeU)) (h4DK.trans (hUge2N14.trans hKgeU))
        hDivR hDivS hDivβ' hRoughR hRoughS hSW_R hSW_S
      exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep2Le))
    · have hZero : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M,
            if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hmem
        · exfalso
          have hdGt : D_s < (d : ℝ) := by
            have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
            linarith [Nat.lt_floor_add_one D_s]
          have hdLe : (d : ℝ) ≤ 2 * D_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith only [hD1]))
          have hkGt : K_s < (k : ℝ) := by
            have : (⌊K_s⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
            linarith [Nat.lt_floor_add_one K_s]
          have hkLe : (k : ℝ) ≤ 2 * K_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith only [hK1]))
          have hpGt : N < (d : ℝ) * (k : ℝ) := by
            have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
            push_cast at h1; linarith [Nat.lt_floor_add_one N]
          have hpLe : (d : ℝ) * (k : ℝ) ≤ 2 * N := by
            have h1 : ((d * k : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
            push_cast at h1; linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith only [hNge1])]
          apply hAct; refine ⟨?_, ?_⟩
          · have := mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1]); linarith only [hpGt, this]
          · have := mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1]); linarith only [this, hpLe]
        · rfl
      dsimp only [D_s, K_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriA : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
        if d * k ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ :=
    fun q₁ q₂ => by rw [hDyadA]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwapA :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
            ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
              if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
              if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ := by
    calc
      _ = ∑ q₁ ∈ _, ∑ i ∈ _, ∑ q₂ ∈ _, ∑ j ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ _, ∑ q₁ ∈ _, ∑ j ∈ _, ∑ q₂ ∈ _, _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriA q₁ q₂).trans_eq hSwapA).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hEachA i hi j hj)
    _ = (K_ℓ : ℝ) * (K_ℓ : ℝ) * ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hKℓLe hKℓLe (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 4 = (A + 2) + 2 by ring, Real.rpow_add hlogPos (A + 2) 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term3_pieceB_box_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_comb x Q₁ Q₂ N M D_s K_s L_s : ℝ}
    {C_K3 U U' D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ} {f_μ f_Λ f_1 β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hClamPos : ∀ A', 0 < C_lam A') (hCconvPos : ∀ A', 0 < C_conv A')
    (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ))
    (hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ))
    (hUge3 : (3 : ℝ) ≤ (U : ℝ))
    (hDgeU : (U : ℝ) ≤ D_s) (hKgeU : (U : ℝ) ≤ K_s)
    (hD1 : 1 ≤ D_s) (hK1 : 1 ≤ K_s) (hL1 : 1 ≤ L_s)
    (hDKLlo : N / 8 ≤ D_s * K_s * L_s) (hDKLhi : D_s * K_s * L_s ≤ 2 * N)
    (hD1' : ⌊D_s⌋₊ < D₁) (hD2' : D₂ ≤ ⌊2 * D_s⌋₊)
    (hK1' : ⌊K_s⌋₊ < K₁) (hK2' : K₂ ≤ ⌊2 * K_s⌋₊)
    (hL1' : ⌊L_s⌋₊ < L₁) (hL2' : L₂ ≤ ⌊2 * L_s⌋₊)
    (hM1' : ⌊M⌋₊ < M₁) (hM2' : M₂ ≤ ⌊2 * M⌋₊)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hSWconv : ∀ (D' L' R' : ℝ) (D₁' D₂' L₁' L₂' : ℕ),
      3 ≤ D' → 1 ≤ L' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → L' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * L' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ L₁' → L₂' ≤ ⌊2 * L'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc L₁' L₂') f_μ f_1))
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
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
    let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
    let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖) ≤
    C_comb * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by
  intro g_D g_K g_L
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
  let I_D := Finset.Icc D₁ (min D₂ U')
  let I_K := Finset.Icc K₁ (min K₂ U')
  let I_L := Finset.Icc L₁ (min L₂ U')
  let I_M := Finset.Icc M₁ M₂
  let f_DL : ℕ → ℂ := restrictedConv I_D I_L f_μ f_1
  let f_S : ℕ → ℂ := fun k => if k ∈ I_K then f_Λ k else 0
  let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
  have hI_D1 : ∀ d ∈ I_D, 1 ≤ d := fun d hd => by have : 1 ≤ ⌊D_s⌋₊ := Nat.le_floor hD1; have := (Finset.mem_Icc.mp hd).1; omega
  have hI_L1 : ∀ ℓ ∈ I_L, 1 ≤ ℓ := fun ℓ hℓ => by have : 1 ≤ ⌊L_s⌋₊ := Nat.le_floor hL1; have := (Finset.mem_Icc.mp hℓ).1; omega
  have hDivDL : DivisorBounded 3 f_DL := by
    simpa only [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using
      divisorBounded_restrictedConv (I₁ := I_D) (I₂ := I_L) zero_le_one zero_le_one hI_D1 hI_L1 hDivμ hDiv1
  have hRoughDL : RoughSupported (z0Param x) f_DL := roughSupported_restrictedConv hRoughμ hRough1
  have hDLmem : ∀ d ∈ I_D, ∀ ℓ ∈ I_L, d * ℓ ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊ := fun d hd ℓ hℓ => by
    have hdGt : D_s < (d : ℝ) := by
      have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD1' (Finset.mem_Icc.mp hd).1)
      linarith [Nat.lt_floor_add_one D_s]
    have hdLe : (d : ℝ) ≤ 2 * D_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans ((min_le_left _ _).trans hD2'))).trans (Nat.floor_le (by linarith only [hD1]))
    have hℓGt : L_s < (ℓ : ℝ) := by
      have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1' (Finset.mem_Icc.mp hℓ).1)
      linarith [Nat.lt_floor_add_one L_s]
    have hℓLe : (ℓ : ℝ) ≤ 2 * L_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hℓ).2.trans ((min_le_left _ _).trans hL2'))).trans (Nat.floor_le (by linarith only [hL1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · by_contra hle; push Not at hle
      have h1 : ((d * ℓ : ℕ) : ℝ) ≤ D_s * L_s := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      push_cast at h1; linarith only [h1, mul_lt_mul'' hdGt hℓGt (by linarith only [hD1]) (by linarith only [hL1])]
    · push_cast
      have h1 := mul_le_mul hdLe hℓLe (Nat.cast_nonneg _) (by linarith only [hD1])
      linarith only [h1, show (2 * D_s) * (2 * L_s) = (2 : ℝ) ^ 2 * (D_s * L_s) by ring]
  have hSubK : I_K ⊆ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊ := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hK2')⟩
  have hSubM : I_M ⊆ dyadicIoc M := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1' (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hM2'⟩
  have hEqComb : ∀ q : ℕ,
      (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
        g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
      ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊,
        ∑ k ∈ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊,
          ∑ m ∈ dyadicIoc M, f_DL r * f_S k * β' m * apWeightC a q (r * k * m) := by
    intro q
    have hTrim :
        (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
        ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ d ∈ I_D, ∑ ℓ ∈ I_L, f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m)) := by
      have hStep1 :
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
          ∑ d ∈ I_D, ∑ k ∈ I_K, ∑ ℓ ∈ I_L, ∑ m ∈ I_M,
            f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m)) := by
        symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left D₂ U'))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdU' : d ≤ U' := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U'))]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkU' : k ≤ U' := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left L₂ U'))]
            · refine Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun m _ => ?_
              have hℓU' : ℓ ≤ U' := (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)
              simp only [g_D, g_K, g_L, hdU', hkU', hℓU', ↓reduceIte]
              rw [show d * k * ℓ * m = d * ℓ * k * m by ring]; ring
            · intro ℓ hℓ hNot
              have hgt : ¬ ℓ ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 h⟩)
              exact Finset.sum_eq_zero fun m _ => by simp only [g_L, hgt, ↓reduceIte, mul_zero, zero_mul]
          · intro k hk hNot
            have hgt : ¬ k ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
            exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [g_K, hgt, ↓reduceIte, mul_zero, zero_mul]
        · intro d hd hNot
          have hgt : ¬ d ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
      rw [hStep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (∑ d ∈ I_D, ∑ ℓ ∈ I_L, ∑ m ∈ I_M, _) = ∑ d ∈ I_D, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hTrim]
    have hIn : ∀ k ∈ I_K, ∀ m ∈ I_M,
        (∑ d ∈ I_D, ∑ ℓ ∈ I_L, f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m))) =
        ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊, f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) :=
      fun k _ m _ => (sum_mul_eq_sum_restrictedConv hDLmem (w := fun r => f_Λ k * β m * apWeightC a q (r * k * m))).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    calc
      _ = ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊,
            f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) :=
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => hIn k hk m hm
      _ = ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊, ∑ k ∈ I_K, ∑ m ∈ I_M,
            f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) := by
        calc _ = ∑ k ∈ I_K, ∑ r ∈ _, ∑ m ∈ I_M, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        symm; rw [← Finset.sum_subset hSubK]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_subset hSubM]
          · exact Finset.sum_congr rfl fun m hm => by simp only [f_S, β', hk, hm, ↓reduceIte]
          · intro m _ hmNot; simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul]
        · intro k _ hkNot; exact Finset.sum_eq_zero fun m _ => by simp only [f_S, hkNot, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hEqComb]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hDK1 : 1 ≤ D_s * K_s := one_le_mul_of_one_le_of_one_le hD1 hK1
  have hKL1 : 1 ≤ K_s * L_s := one_le_mul_of_one_le_of_one_le hK1 hL1
  have hDL1 : 1 ≤ D_s * L_s := one_le_mul_of_one_le_of_one_le hD1 hL1
  have h4RS : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
    have h1 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ (8 * N) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hDKLhi, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]) (by norm_num)
    have h2 : (8 * N) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) (by linarith only [hNge1])
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by linarith only [hNge1]) _))
  have hR4 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ D_s * L_s :=
    h4RS.trans (hUge2N14.trans (hDgeU.trans (by nlinarith only [hD1, hL1])))
  have hS4 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ K_s :=
    h4RS.trans (hUge2N14.trans hKgeU)
  have hQRS : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (D_s * L_s) * K_s := by
    calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 8) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
          have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
          have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
          nlinarith only [h1, hnn]
      _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 8 := by
          rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
      _ ≤ N / 8 := div_le_div_of_nonneg_right hNlo (by norm_num)
      _ ≤ (D_s * L_s) * K_s := by linarith only [hDKLlo, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]
  have hRShi : (D_s * L_s) * K_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
    calc (D_s * L_s) * K_s ≤ 2 * N := by linarith only [hDKLhi, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]
      _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
          mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
      _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hD2x : D_s ≤ 2 * x := by
    have : D_s ≤ D_s * K_s * L_s := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hD1]) hKL1
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hK2x : K_s ≤ 2 * x := by
    have : K_s ≤ D_s * K_s * L_s := (le_mul_of_one_le_left (by linarith only [hK1]) hD1).trans (le_mul_of_one_le_right (by positivity) hL1)
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hL2x : L_s ≤ 2 * x := by
    have : L_s ≤ D_s * K_s * L_s := le_mul_of_one_le_left (by linarith only [hL1]) hDK1
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hD20 : x ^ ((1 : ℝ) / 20) ≤ D_s :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hDgeU)
  have hK20 : x ^ ((1 : ℝ) / 20) ≤ K_s :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hKgeU)
  have hSW_R : ∀ i' ∈ Finset.range 2, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * (D_s * L_s)) f_DL := fun i' hi' => by
    have hiLt : i' < 2 := Finset.mem_range.mp hi'
    let R' : ℝ := (2 : ℝ) ^ i' * (D_s * L_s)
    have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i' := one_le_pow₀ (by norm_num)
    have h2iLe2 : (2 : ℝ) ^ i' ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i' ≤ 1 by omega)).trans_eq (pow_one 2)
    have hR'geD : D_s ≤ R' := by
      dsimp [R']
      exact (le_mul_of_one_le_right (by linarith only [hD1]) hL1).trans (le_mul_of_one_le_left (by positivity) h2iGe1)
    have hR'2x : R' ≤ 2 * x := by
      have h1 : R' ≤ 2 * (D_s * K_s * L_s) := by
        dsimp [R']
        have h2 : D_s * L_s ≤ D_s * K_s * L_s := by
          rw [show D_s * K_s * L_s = (D_s * L_s) * K_s by ring]
          exact le_mul_of_one_le_right (by positivity) hK1
        exact (mul_le_mul_of_nonneg_right h2iLe2 (by positivity)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      linarith only [h1, hDKLhi, h4Nle2x, hNge1]
    have hConv := hSWconv D_s L_s R' D₁ (min D₂ U') L₁ (min L₂ U')
      (hUge3.trans hDgeU) hL1 ((hUge3.trans hDgeU).trans hR'geD)
      hD20 hD2x hL2x (hD20.trans hR'geD) hR'2x
      (by dsimp [R']; exact le_mul_of_one_le_left (by positivity) h2iGe1)
      hD1' ((min_le_left _ _).trans hD2') (by have : 1 ≤ ⌊L_s⌋₊ := Nat.le_floor hL1; omega) ((min_le_left _ _).trans hL2')
    exact typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 1 + 1 ≤ B_comb by linarith only [hBcomb3])
      (fun A' _ => ⟨(hCconvPos A').le, by rw [hCSWdef]; exact (le_max_right _ _).trans (le_max_right _ _)⟩)
      (hD1.trans hR'geD) hConv
  have hSW_S : ∀ j' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * K_s) f_S := fun j' hj' => by
    have hj0 : j' = 0 := by have := Finset.mem_range.mp hj'; omega
    subst hj0; simp only [pow_zero, one_mul]
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSW_fΛ K_s (hUge3.trans hKgeU) hK20 hK2x) K₁ (min K₂ U')
    exact typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hClamPos A').le, by rw [hCSWdef]; exact (le_max_left _ _).trans (le_max_right _ _)⟩) hK1 h1
  have hDivS : DivisorBounded B_comb f_S := fun n hn => by
    dsimp [f_S]; split_ifs
    · exact typeII_divisorBounded_mono hBcomb1 hDivΛ n hn
    · simp only [norm_zero]; positivity
  have hDivβ' : DivisorBounded B_comb β' := fun n hn => by
    dsimp [β']; split_ifs
    · exact typeII_divisorBounded_mono hB0leBcomb hDivβ n hn
    · simp only [norm_zero]; positivity
  have hRoughS : RoughSupported (z0Param x) f_S := fun k hk => by
    dsimp [f_S] at hk; split_ifs at hk
    · exact hRoughΛ k hk
    · exact (hk rfl).elim
  have hCall := hCombBox x Q₁ Q₂ (D_s * L_s) K_s M 2 1 f_DL f_S β'
    hx16 hReg hQlo (by omega) le_rfl le_rfl (by omega)
    (by nlinarith only [hD1, hL1]) hK1 hM1
    (by nlinarith only [hDKLlo, hNMlo, hM1, hc1, hxPos, show (D_s * L_s) * K_s * M = D_s * K_s * L_s * M by ring])
    (by nlinarith only [hDKLhi, hNMhi, hM1, hc1, hc12, hxPos, show (D_s * L_s) * K_s * M = D_s * K_s * L_s * M by ring])
    hQRS hRShi hR4 hS4 (typeII_divisorBounded_mono hBcomb3 hDivDL) hDivS hDivβ'
    hRoughDL hRoughS hSW_R hSW_S
  exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep3Le))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma vaughan_term3_pieceB_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep3 C_comb x_sep3 x Q₁ Q₂ N M : ℝ}
    {k₀ C_K3 L' U' U : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ}
    {f_μ f_Λ f_1 β : ℕ → ℂ}
    (hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep3Pos : 0 < C_sep3) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hClamPos : ∀ A', 0 < C_lam A') (hCconvPos : ∀ A', 0 < C_conv A')
    (hxSep3 : x_sep3 ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ))
    (hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ))
    (hUge10 : x ^ ((1 : ℝ) / 10) ≤ (U : ℝ))
    (hUge3 : (3 : ℝ) ≤ (U : ℝ))
    (hUge1 : (1 : ℝ) ≤ (U : ℝ))
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hNormμ : ∀ d, ‖f_μ d‖ ≤ 1) (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1) (hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSWconv : ∀ (D' L' R' : ℝ) (D₁' D₂' L₁' L₂' : ℕ),
      3 ≤ D' → 1 ≤ L' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → L' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * L' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ L₁' → L₂' ≤ ⌊2 * L'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc L₁' L₂') f_μ f_1))
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
    (hSep3 : ∀ (x' Q₁' Q₂' D_s K_s L_s M' C_box : ℝ) (L'' U'' : ℕ) (g₁ g₂ g₃ β' : ℕ → ℂ),
      x_sep3 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ K_s → 1 ≤ L_s → 1 ≤ M' →
      D_s * K_s * L_s * M' ≤ (2 * c₂) * x' → 1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M',
        ‖g₁ d * g₂ k * g₃ ℓ * β' m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ →
        ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ → ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
              g₁ d * g₂ k * g₃ ℓ * β' m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 5) + (4 * C_K3 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M',
            if d * k * ℓ ∈ Finset.Icc L'' U'' then g₁ d * g₂ k * g₃ ℓ * β' m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
        (C_sep3 + C_box) * x' / (Real.log x') ^ (A + 5))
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
        ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
    64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
  let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
  let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
  have hDyadB : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
          ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
    intro q
    have hIocU : Finset.Ioc U U' = Finset.Ioc ⌊(U : ℝ)⌋₊ U' := by simp
    have hIoc1 : Finset.Ioc 1 U' = Finset.Ioc ⌊(1 : ℝ)⌋₊ U' := by simp
    rw [hIocU, sum_Ioc_eq_sum_dyadic_filter hUge1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hInD : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)),
        (if d ≤ U' then ∑ k ∈ Finset.Ioc ⌊(U : ℝ)⌋₊ U', ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
          ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
      intro d _
      rw [sum_Ioc_eq_sum_dyadic_filter hUge1]
      by_cases hdU' : d ≤ U'
      · simp only [hdU', ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hInK : ∀ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
            (if k ≤ U' then ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
            ∑ t ∈ Finset.range K_ℓ, ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
              if d * k * ℓ ∈ Finset.Icc L' U'
              then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
          intro k _
          rw [hIoc1, sum_Ioc_eq_sum_dyadic_filter le_rfl]
          by_cases hkU' : k ≤ U'
          · simp only [hkU', ↓reduceIte]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [mul_one]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            by_cases hℓU' : ℓ ≤ U'
            · simp only [hℓU', g_D, g_K, g_L, hdU', hkU', ↓reduceIte]; split_ifs
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
              · simp
            · simp only [hℓU', g_L, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
          · simp only [hkU', g_K, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hInK, Finset.sum_comm]
      · simp only [hdU', g_D, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hInD, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hEachB : ∀ i ∈ Finset.range K_ℓ, ∀ j ∈ Finset.range K_ℓ, ∀ t ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
            ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
              if d * k * ℓ ∈ Finset.Icc L' U'
              then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
      (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5) := by
    intro i _ j _ t _
    let D_s : ℝ := (2 : ℝ) ^ i * (U : ℝ)
    let K_s : ℝ := (2 : ℝ) ^ j * (U : ℝ)
    let L_s : ℝ := (2 : ℝ) ^ t
    have hDgeU : (U : ℝ) ≤ D_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num); dsimp [D_s]; nlinarith only [this, hUge1]
    have hKgeU : (U : ℝ) ≤ K_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); dsimp [K_s]; nlinarith only [this, hUge1]
    have hD1 : 1 ≤ D_s := hUge1.trans hDgeU
    have hK1 : 1 ≤ K_s := hUge1.trans hKgeU
    have hL1 : 1 ≤ L_s := one_le_pow₀ (by norm_num)
    by_cases hAct : N / 8 ≤ D_s * K_s * L_s ∧ D_s * K_s * L_s ≤ 2 * N
    · obtain ⟨hDKLlo, hDKLhi⟩ := hAct
      have hBd : ∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M,
          ‖g_D d * g_K k * g_L ℓ * β m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀ := by
        intro d hd k hk ℓ hℓ m hm
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖g_D d‖ ≤ 1 := by dsimp [g_D]; split_ifs; exact hNormμ d; simp
        have h2 : ‖g_K k‖ ≤ 1 := by dsimp [g_K]; split_ifs; exact hNormΛ k; simp
        have h3 : ‖g_L ℓ‖ ≤ 1 := by dsimp [g_L]; split_ifs; exact hNorm1 ℓ; simp
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ ((1 * 1) * 1) * ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num))
                (hβk0 m hm (d * k * ℓ * m) (dvd_mul_left m (d * k * ℓ))
                  (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hk1) hℓ1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep3 x Q₁ Q₂ D_s K_s L_s M C_comb L' U' g_D g_K g_L β
        hxSep3 hQ1 hQ2 hQ34 hD1 (hUge10.trans hKgeU) hL1 hM1
        (by nlinarith only [hDKLhi, hNMhi, hM1]) hL'1 hCcombPos.le hBd ?_
      intro D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ hD1' hD2' hK1' hK2' hL1' hL2' hM1' hM2'
      exact vaughan_term3_pieceB_box_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
        hε hc1 hc12 hCcombPos hBcomb1 hBcomb3 hB0leBcomb hAsep3Le
        hCSWdef hClamPos hCconvPos hx16 h8eps hReg hQlo hM1 hNMlo hNMhi hNlo hNhi
        hNge1 h4Nle2x hUge2N14 hUge18 hUge3 hDgeU hKgeU hD1 hK1 hL1 hDKLlo hDKLhi
        hD1' hD2' hK1' hK2' hL1' hL2' hM1' hM2'
        hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1 hSWconv hSW_fΛ hCombBox
    · have hZero : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U' then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk =>
          Finset.sum_eq_zero fun ℓ hℓ => Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hmem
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
            have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * k * ℓ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
            push_cast at h1; linarith [Nat.lt_floor_add_one N]
          have hpLe : (d : ℝ) * (k : ℝ) * (ℓ : ℝ) ≤ 2 * N := by
            have h1 : ((d * k * ℓ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
            push_cast at h1; linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith only [hNge1])]
          apply hAct; refine ⟨?_, ?_⟩
          · have := mul_le_mul (mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1])) hℓLe (Nat.cast_nonneg _) (by positivity)
            linarith only [hpGt, this]
          · have := mul_lt_mul'' (mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1])) hℓGt (by positivity) (by linarith only [hL1])
            linarith only [this, hpLe]
        · rfl
      dsimp only [D_s, K_s, L_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriB : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
          ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ := fun q₁ q₂ => by
    rw [hDyadB]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSwapB := sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range K_ℓ) (Finset.range K_ℓ) (Finset.range K_ℓ)
    (fun q₁ q₂ i j t =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
        ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
          if d * k * ℓ ∈ Finset.Icc L' U'
          then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖)
  calc
    _ ≤ ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
          ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriB q₁ q₂).trans_eq hSwapB).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEachB i hi j hj t ht)
    _ = (K_ℓ : ℝ) * (K_ℓ : ℝ) * (K_ℓ : ℝ) * ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * (4 * Real.log x) * ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hKℓLe hKℓLe (Nat.cast_nonneg _) (by positivity)) hKℓLe (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    _ = 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 5 = (A + 2) + 3 by ring, Real.rpow_add hlogPos (A + 2) 3, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma vaughan_term3_le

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
              (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
                ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                  (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                  (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                  (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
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
  obtain ⟨C_mu, hCmuPos, hSWmu⟩ := siegelWalfiszSubinterval_moebius_rough (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_lam, hClamPos, hSWlam⟩ := siegelWalfiszSubinterval_vonMangoldt_rough (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_conv, hCconvPos, hSWconv⟩ := siegelWalfiszSubinterval_convolve (ε := 1 / 20) (B₁ := 1) (B₂ := 1)
    (c₂ := 1) (C_SW₁ := C_mu) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hCmuPos A')
  let C_SW_all : ℝ → ℝ := fun A' => max (C_mu A') (max (C_lam A') (C_conv A'))
  obtain ⟨C_sep2, hCsep2Pos, x_sep2, hxSep2_16, hSep2⟩ :=
    vaughan_two_var_separated_le k₀ a A_sep2 (2 * c₂) (by dsimp [A_sep2]; positivity) (by linarith)
  obtain ⟨C_sep3, hCsep3Pos, x_sep3, hxSep3_16, hSep3⟩ :=
    vaughan_three_var_separated_le k₀ a A_sep3 (2 * c₂) (by dsimp [A_sep3]; positivity) (by linarith)
  obtain ⟨C_comb, hCcombPos, hCombBox⟩ := q1q2_combined_box_le (C_SW := C_SW_all) ha hε hAboxPos
    hBcomb1 (show 0 < c₁ / 8 by linarith) (show c₁ / 8 ≤ 4 * c₂ by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 8) ∧ (4 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
    have h1 := (tendsto_rpow_atTop (show 0 < ε₁ / 2 by linarith)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (4 : ℝ)
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    exact ⟨hx1, (by norm_num : (3 : ℝ) ≤ 4).trans hx2,
      hx2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max x_sep2 (max x_sep3 (max 16 x₁))
  let C_big : ℝ := 2 * (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb))
  refine ⟨C_big, by dsimp [C_big]; positivity, X₀, hxSep2_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hxBig hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ U
  have hxSep2 : x_sep2 ≤ x := (le_max_left _ _).trans hxBig
  have hxSep3 : x_sep3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
  have hx16 : 16 ≤ x := hxSep2_16.trans hxSep2
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2xPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  obtain ⟨h8eps, h3_8, h4_37⟩ :=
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
  have hU'le2x : U' ≤ ⌊2 * x⌋₊ := hU'.trans (Nat.floor_mono (by linarith only [h4Nle2x, hNge1]))
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  have hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ) := by
    have h1 : (1 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := Real.one_le_rpow hNge1 (by norm_num)
    have h2 := Nat.lt_floor_add_one (4 * N ^ ((1 : ℝ) / 4))
    dsimp [U]; linarith only [h1, h2]
  have hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ) := by
    have h1 : x ^ ((1 : ℝ) / 8) ≤ N ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul hxPos.le] at this
      simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
    linarith only [h1, hUge2N14, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
  have hUge10 : x ^ ((1 : ℝ) / 10) ≤ (U : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hUge18
  have hUge3 : (3 : ℝ) ≤ (U : ℝ) := h3_8.trans hUge18
  have hUge1 : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hUge3]

  by_cases hU'1 : 1 ≤ U'
  · let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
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
    have hSW_fΛ : ∀ K_s : ℝ, 3 ≤ K_s → x ^ ((1 : ℝ) / 20) ≤ K_s → K_s ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_lam K_s f_Λ := fun K_s hK3 hK20 hK2x => by
      have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWlam x K_s hx16 hK3 hK20 hK2x) 1 ⌊2 * x⌋₊
      have hEqf : (fun k => if k ∈ Finset.Icc 1 ⌊2 * x⌋₊ then
            (if IsRoughGt (z0Param x) k then ((ArithmeticFunction.vonMangoldt k / Real.log (2 * x) : ℝ) : ℂ) else 0) else 0) = f_Λ := by
        funext k; dsimp [f_Λ]
        by_cases hk0 : k = 0
        · subst hk0; simp [ArithmeticFunction.map_zero]
        · simp only [Finset.mem_Icc, show 1 ≤ k by omega, true_and]
          by_cases h1' : k ≤ ⌊2 * x⌋₊ <;> by_cases h2' : IsRoughGt (z0Param x) k <;> simp [h1', h2']
      rwa [hEqf] at h1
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
    have hRewrite : ∀ q : ℕ,
        (∑ n ∈ Finset.Icc L' U',
          (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
            ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
              (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
        ((Real.log (2 * x) : ℝ) : ℂ) *
        ((∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
            if d * k ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) +
         (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
            if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0)) := by
      intro q
      have hScale :
          (∑ n ∈ Finset.Icc L' U',
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
            (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
          ((Real.log (2 * x) : ℝ) : ℂ) *
          (∑ n ∈ Finset.Icc L' U',
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                f_μ d * f_Λ k * f_1 ((n / d) / k)) *
            (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
        have hnU' : n ≤ U' := (Finset.mem_Icc.mp hn).2
        rw [← mul_assoc]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        have hkLe : k ≤ ⌊2 * x⌋₊ :=
          ((Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans ((Nat.div_le_self n d).trans hnU')).trans hU'le2x
        dsimp [f_μ, f_Λ, f_1]; simp only [hkLe, true_and]
        split_ifs
        · have hne : ((Real.log (2 * x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog2xPos.ne'
          push_cast; field_simp [hne]
        all_goals simp
      rw [hScale, sum_Icc_vaughan3_eq_sum_mul3 hL'1 f_μ f_Λ f_1 (fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))]
      congr 1
      have hIocU : Finset.Icc (U + 1) U' = Finset.Ioc U U' := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hSpL : Finset.Icc 1 U' = insert 1 (Finset.Ioc 1 U') := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIocU]
      have hSplit : ∀ d ∈ Finset.Ioc U U', ∀ k ∈ Finset.Ioc U U',
          (∑ ℓ ∈ Finset.Icc 1 U', if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
          (if d * k ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) +
          (∑ ℓ ∈ Finset.Ioc 1 U', if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) := fun d _ k _ => by
        rw [hSpL, Finset.sum_insert (by simp)]
        have hf1 : f_1 1 = 1 := by
          have hR1 : IsRoughGt (z0Param x) 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
          simp [f_1, hR1]
        simp only [mul_one, hf1]
      simp_rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun k hk => hSplit d hd k hk, Finset.sum_add_distrib]
    let K_ℓ : ℕ := Nat.log 2 U' + 1
    have hKℓLe : (K_ℓ : ℝ) ≤ 4 * Real.log x :=
      nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith))).trans (by linarith only [h4Nle2x, hxPos]))
    let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
    let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0

    have hPieceA :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
              if d * k ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
        16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      vaughan_term3_pieceA_le (B_comb := B_comb) (A_box := A_box) (C_K2 := C_K2)
        hε hc1 hc12 hCsep2Pos hCcombPos hBcomb1 (le_max_left B₀ 3) (le_max_left _ _)
        rfl hCmuPos hClamPos hxSep2 hx16 h8eps hReg hQlo hQ34
        hM1 hNMlo hNMhi hNlo hNhi hNge1 h4Nle2x hL' hU' hL'1
        hUge2N14 hUge18 hUge10 hUge3 hUge1 hKℓLe
        hNormμ hNormΛ hDivμ hDivΛ hDivβ hRoughμ hRoughΛ
        (fun D' h3 h20 h2x => hSWmu x D' hx16 h3 h20 h2x) hSW_fΛ hβk0 hSep2 hCombBox

    have hPieceB :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
        64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      vaughan_term3_pieceB_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
        hε hc1 hc12 hCsep3Pos hCcombPos hBcomb1 hBcomb3 (le_max_left B₀ 3) (le_max_right _ _)
        rfl hClamPos hCconvPos hxSep3 hx16 h8eps hReg hQlo hQ34
        hM1 hNMlo hNMhi hNlo hNhi hNge1 h4Nle2x hL' hU' hL'1
        hUge2N14 hUge18 hUge10 hUge3 hUge1 hKℓLe
        hNormμ hNormΛ hNorm1 hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1 hβk0
        (fun D' L' R' D₁' D₂' L₁' L₂' hD3 hL1' hR'3 hD20 hD2x hL2x hR'20 hR'2x hDLR hD1a hD2a hL1a hL2a =>
          hSWconv x D' L' R' D₁' D₂' L₁' L₂' f_μ f_1 hx16 hD3 hL1' hR'3 hD20 hD2x hL2x hR'20 hR'2x
            (by simpa only [one_mul] using hDLR)
            hD1a hD2a hL1a hL2a hDivμ hDiv1 hRoughμ hRough1 (hSWmu x D' hx16 hD3 hD20 hD2x))
        hSW_fΛ hSep3 hCombBox
    simp_rw [hRewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2xPos.le, ← Finset.mul_sum]
    have hTriAB :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖(∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
                if d * k ∈ Finset.Icc L' U'
                then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0) +
             (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
                if d * k * ℓ ∈ Finset.Icc L' U'
                then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)‖) ≤
        (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1) := by
      have h1 := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
          norm_add_le
            (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
              if d * k ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0)
            (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)
      simp only [Finset.sum_add_distrib] at h1
      linarith only [h1, hPieceA, hPieceB, show
        16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) + 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) =
        (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1) by ring]
    calc
      _ ≤ (2 * Real.log x) * ((16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1)) :=
        mul_le_mul hLog2xLe hTriAB (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C_big * x / (Real.log x) ^ A := by
        dsimp [C_big]
        rw [Real.rpow_add hlogPos A 1, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']
  · have hEmp : Finset.Icc L' U' = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
    dsimp [C_big]; positivity

-- On the nonprime support the shift is nonzero in every sufficiently
-- large box. Two divisor tickets, one for each modulus, are enough.
private theorem short_count {X : ℝ} (hX : 0 ≤ X) :
    ((dyadicIoc X).card:ℝ) ≤ 2*X := by
  apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ 2*X))
  rw [Nat.cast_le,dyadicIoc,Nat.card_Ioc]
  exact Nat.sub_le _ _

set_option maxHeartbeats 1300000 in
private theorem shifted_pair {Q R x T : ℝ} {a : ℤ} {n : ℕ} (hq : 1 ≤ Q) (hr : 1 ≤ R)
    (hx : 16 ≤ x) (hu : Q*R ≤ x) (ht : 1 ≤ T) (hn : (n:ℤ) ≠ a)
    (hd : (((n:ℤ)-a).natAbs:ℝ) ≤ x^8)
    (hs : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ x^8 → (d.divisors.card:ℝ) ≤ T) :
    ∑ p ∈ good a Q ×ˢ good a R, ‖apWeightC a (p.1*p.2) n‖ ≤ 5*T^2 := by
  let P := good a Q ×ˢ good a R
  let m := ((n:ℤ)-a).natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hn)
  have h₀ : P.filter (fun p => ((p.1*p.2:ℕ):ℤ) ∣ (n:ℤ)-a) ⊆ m.divisors ×ˢ m.divisors := by
    intro p hp
    have h : p.1*p.2 ∣ m := Int.natCast_dvd.mp (mem_filter.mp hp).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans h,hm⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans h,hm⟩⟩
  have ha : (∑ p ∈ P, if ((p.1*p.2:ℕ):ℤ) ∣ (n:ℤ)-a then (1:ℝ) else 0) ≤ T^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply (Nat.cast_le.mpr (card_le_card h₀)).trans
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) (hs m (Nat.pos_of_ne_zero hm) hd) _
  have hb (p : ℕ × ℕ) (hp : p ∈ P) :
      1/((p.1*p.2).totient:ℝ) ≤ T/(Q*R) := by
    obtain ⟨hq',hr'⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := (mem_dyad (zero_le_one.trans hq)).mp (mem_filter.mp hq').1
    obtain ⟨h₃,h₄⟩ := (mem_dyad (zero_le_one.trans hr)).mp (mem_filter.mp hr').1
    have hlo : Q*R ≤ ((p.1*p.2:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul h₁.le h₃.le (by positivity) (by positivity)
    have hp' : 0 < p.1*p.2 := Nat.cast_pos.mp ((show 0 < Q*R by positivity).trans_le hlo)
    have hp₁ : ((p.1*p.2:ℕ):ℝ) ≤ x^8 := by
      rw [Nat.cast_mul]
      apply (mul_le_mul h₂ h₄ (by positivity) (by positivity)).trans
      apply le_trans (b := x^2)
      · nlinarith only [hu,hx]
      exact pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 8)
    have hφ : (0:ℝ) < (p.1*p.2).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp')
    rw [div_le_div_iff₀ hφ (by positivity),one_mul]
    exact hlo.trans ((FactorRow.SmallRow.totient_lower hp').trans
      (mul_le_mul_of_nonneg_right (hs _ hp' hp₁) hφ.le))
  have hp : (P.card:ℝ) ≤ (2*Q)*(2*R) := by
    rw [show P = good a Q ×ˢ good a R from rfl,card_product,Nat.cast_mul]
    have hq' := (Nat.cast_le (α := ℝ)).mpr
      (card_le_card (show good a Q ⊆ dyadicIoc Q from filter_subset _ _))
    have hr' := (Nat.cast_le (α := ℝ)).mpr
      (card_le_card (show good a R ⊆ dyadicIoc R from filter_subset _ _))
    exact mul_le_mul (hq'.trans (short_count (by positivity))) (hr'.trans (short_count (by positivity)))
      (by positivity) (by positivity)
  apply (sum_le_sum fun p _ => norm_apWeightC_le a (p.1*p.2) n).trans
  rw [sum_add_distrib]
  apply (add_le_add ha (sum_le_sum hb)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ T/(Q*R)))).trans
  rw [show 2*Q*(2*R)*(T/(Q*R)) = 4*T by field_simp <;> ring]
  nlinarith

set_option maxHeartbeats 400000 in
private theorem prime_scarce {x N : ℝ} {L U : ℕ} (hx : 16 ≤ x)
    (hn : 1 ≤ N) (hn' : N ≤ x) (hL : ⌊N⌋₊ < L) (hU : U ≤ ⌊2*N⌋₊) :
    (((Icc L U).filter fun n => ¬n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0).card:ℝ)
      ≤ 8*Real.sqrt N*Real.log x := by
  have h₀ : ((Icc L U).filter fun n => ¬n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      ((Icc 1 U).filter fun n => ¬n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) :=
    filter_subset_filter _ (Icc_subset_Icc (by omega) le_rfl)
  have hu : (U:ℝ) ≤ 2*N := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by positivity))
  have hs : (U.sqrt:ℝ) ≤ 2*Real.sqrt N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh : (U.sqrt:ℝ)^2 ≤ U := by rw [sq]; exact_mod_cast Nat.sqrt_le U
    linarith
  apply (Nat.cast_le.mpr ((card_le_card h₀).trans (card_nonprime_prime_powers_Icc_le U))).trans
  rw [Nat.cast_mul]
  exact (mul_le_mul hs (nat_log2_add_one_le_three_log hx (by linarith : (U:ℝ) ≤ 4*x))
    (by positivity) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 2100000 in
private theorem sparse_shift_total {x Q R N M T : ℝ} {a : ℤ} {L U : ℕ} {β : ℕ → ℂ}
    (hx : 16 ≤ x) (hq : 1 ≤ Q) (hr : 1 ≤ R) (hu : Q*R ≤ x)
    (hn : 1 ≤ N) (hn' : N ≤ x) (hm : 1 ≤ M) (hm' : 2*M ≤ x^8)
    (hlow : (a.natAbs:ℝ) < N*M) (hhigh : 4*N*M+(a.natAbs:ℝ) ≤ x^8)
    (hL : ⌊N⌋₊ < L) (hU : U ≤ ⌊2*N⌋₊)
    (ht : 1 ≤ T) (hs : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ x^8 → (d.divisors.card:ℝ) ≤ T)
    (hβ : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ x^8 → ‖β d‖ ≤ T) :
    ∑ q ∈ good a Q, ∑ r ∈ good a R,
      ‖∑ n ∈ (Icc L U).filter (fun n => ¬n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n:ℂ) else 0) *
          (∑ m ∈ dyadicIoc M, β m*apWeightC a (q*r) (n*m))‖ ≤
      160*M*Real.sqrt N*T^3*(Real.log x)^2 := by
  let I := (Icc L U).filter (fun n => ¬n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  let P := good a Q ×ˢ good a R
  let w := fun n => if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n:ℂ) else 0
  have hp : 0 < Real.log x := Real.log_pos (by linarith)
  have he (n : ℕ) (h : n ∈ I) (m : ℕ) (h' : m ∈ dyadicIoc M) :
      ∑ p ∈ P, ‖w n*(β m*apWeightC a (p.1*p.2) (n*m))‖ ≤
        2*Real.log x*T*(5*T^2) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp h).1
    have h₃ : N < (n:ℝ) := (Nat.floor_lt (by positivity)).mp (hL.trans_le h₁)
    have h₄ := (Nat.cast_le (α := ℝ)).mpr (h₂.trans hU) |>.trans (Nat.floor_le (by positivity))
    obtain ⟨h₅,h₆⟩ := (mem_dyad (zero_le_one.trans hm)).mp h'
    have h₇ : (a.natAbs:ℝ) < ((n*m:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      exact hlow.trans_le (mul_le_mul h₃.le h₅.le (by positivity) (by positivity))
    have hne : ((n*m:ℕ):ℤ) ≠ a := by
      intro h
      have := congrArg Int.natAbs h
      rw [Int.natAbs_natCast] at this
      exact h₇.ne (congrArg Nat.cast this.symm)
    have hd : ((((n*m:ℕ):ℤ)-a).natAbs:ℝ) ≤ x^8 := by
      apply (Nat.cast_le.mpr (Int.natAbs_sub_le _ _)).trans
      rw [Int.natAbs_natCast,Nat.cast_add,Nat.cast_mul]
      exact (add_le_add (mul_le_mul h₄ h₆ (by positivity) (by positivity)) le_rfl).trans
        (by linarith only [hhigh])
    have hw : ‖w n‖ ≤ 2*Real.log x := by
      unfold w
      split
      · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        apply ArithmeticFunction.vonMangoldt_le_log.trans
        have h := Real.log_le_log (by linarith : (0:ℝ) < n) (by nlinarith : (n:ℝ) ≤ x^2)
        rw [Real.log_pow] at h
        simpa using h
      rw [norm_zero]
      positivity
    have hb := hβ m (Nat.cast_pos.mp ((by positivity : 0 < M).trans h₅)) (h₆.trans hm')
    simp only [norm_mul,← mul_sum]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hw hb (norm_nonneg _) (by positivity))
      (shifted_pair hq hr hx hu ht hne hd hs) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  rw [← sum_product']
  simp only [mul_sum]
  apply (sum_le_sum fun p _ => (norm_sum_le _ _).trans
    (sum_le_sum fun n _ => norm_sum_le _ _)).trans
  rw [sum_comm (s := P) (t := I)]
  apply le_trans (b := ∑ _n ∈ I, ∑ _m ∈ dyadicIoc M, 2*Real.log x*T*(5*T^2))
  · apply sum_le_sum
    intro n h
    rw [sum_comm]
    exact sum_le_sum (he n h)
  simp only [sum_const,nsmul_eq_mul]
  apply le_trans _ (le_of_eq (show 8*Real.sqrt N*Real.log x*
      (2*M*(2*Real.log x*T*(5*T^2))) = 160*M*Real.sqrt N*T^3*(Real.log x)^2 by ring))
  exact mul_le_mul (prime_scarce hx hn hn' hL hU)
    (mul_le_mul_of_nonneg_right (short_count (by positivity)) (by positivity))
    (by positivity) (by positivity)

set_option maxHeartbeats 2100000 in
lemma basicTypeII_prime_power_err_le
    {a : ℤ} {ε A B₀ c₁ c₂ : ℝ} (hε : 0 < ε) (_hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' v : ℕ) (β : ℕ → ℂ),
        X₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → v ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
              (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
                (∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (n * m))‖ ≤
          C * x / (Real.log x) ^ A := by

  have hc2 := hc1.trans_le hc12
  let δ := (1:ℝ)/64/(B₀+1)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ*(B₀+1) = 1/64 := by unfold δ; field_simp
  have hd₁ : δ ≤ 1/64 := by nlinarith only [heq,mul_nonneg hd.le hB0]
  have hd₂ : δ*B₀ ≤ 1/64 := by linarith
  have hτ := FactorRow.SmallRow.mixed_divisors (t := 32*δ) (by positivity)
  have hlog := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((hτ.and hlog).and ((eventually_ge_atTop (16:ℝ)).and
      ((eventually_gt_atTop ((a.natAbs:ℝ)/c₁)).and (eventually_ge_atTop (4*c₂+(a.natAbs:ℝ)+1)))))
  refine ⟨160*c₂, by positivity, X, (hX X le_rfl).2.1, ?_⟩
  intro x Q R N M L U β hx hreg hq hm h₁ h₂ hn hn' hL hU hb
  obtain ⟨⟨hτ',hlog'⟩,hx₀,hl,hu⟩ := hX x hx
  have hx' : 1 < x := by linarith
  have hx₁ : 0 < x := by linarith
  have hp := (internalEps_props hε).1
  have hn₁ : x^((1:ℝ)/2) ≤ N := by
    apply le_trans _ hn
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity :
      0 ≤ x^((5:ℝ)/2*internalEps ε)))
    rw [← Real.rpow_add hx₁]
    exact Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith)
  have hn₂ : 1 ≤ N := (Real.one_le_rpow hx'.le (by norm_num : (0:ℝ) ≤ 1/2)).trans hn₁
  have hn₃ : N ≤ x := hn'.trans ((Real.rpow_le_rpow_of_exponent_le hx'.le
    (by linarith : (4:ℝ)/7-5/2*internalEps ε ≤ 1)).trans_eq (Real.rpow_one _))
  have hl' : (a.natAbs:ℝ) < N*M := by
    rw [div_lt_iff₀ hc1,mul_comm x] at hl
    exact hl.trans_le h₁
  have hu' : 4*N*M+(a.natAbs:ℝ) ≤ x^8 := by
    apply le_trans _ (pow_le_pow_right₀ hx'.le (by decide : 2 ≤ 8))
    nlinarith only [mul_le_mul_of_nonneg_right hu hx₁.le,
      mul_le_mul_of_nonneg_left hx'.le (Nat.cast_nonneg (α := ℝ) a.natAbs),h₂,hx₀]
  have hm' : 2*M ≤ x^8 := by
    nlinarith only [hu',mul_le_mul_of_nonneg_right hn₂ (show 0 ≤ M by linarith),
      hm,Nat.cast_nonneg (α := ℝ) a.natAbs]
  let T := x^((1:ℝ)/64)
  have ht : 1 ≤ T := Real.one_le_rpow hx'.le (by norm_num)
  rw [show 32*δ/32 = δ by ring] at hτ'
  have hs : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ x^8 → (d.divisors.card:ℝ) ≤ T :=
    fun d h h' => (hτ' d h h').trans (Real.rpow_le_rpow_of_exponent_le hx'.le hd₁)
  have hβ : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ x^8 → ‖β d‖ ≤ T := by
    intro d h h'
    apply (hb d h).trans
    apply (Real.rpow_le_rpow (by positivity) (hτ' d h h') hB0).trans
    rw [← Real.rpow_mul hx₁.le]
    exact Real.rpow_le_rpow_of_exponent_le hx'.le hd₂
  apply (sparse_shift_total hx₀ hreg.1 hreg.2.1 (level_limit hε hx₀ hreg).2
    hn₂ hn₃ hm hm' hl' hu' hL hU ht hs hβ).trans
  have hpos := Real.log_pos hx'
  have hsmall : Real.log x ^ (A+2) ≤ x^((1:ℝ)/8) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hpos _),
      abs_of_pos (Real.rpow_pos_of_pos hx₁ _),one_mul] using hlog'
  have hpay : T^3 * Real.log x ^ (A+2) ≤ Real.sqrt N := by
    apply (mul_le_mul_of_nonneg_left hsmall (pow_nonneg (zero_le_one.trans ht) 3)).trans
    rw [Real.sqrt_eq_rpow]
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hn₁ (by norm_num : (0:ℝ) ≤ 1/2))
    unfold T
    rw [← Real.rpow_mul_natCast hx₁.le,← Real.rpow_add hx₁,← Real.rpow_mul hx₁.le]
    exact Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hpos A)]
  calc
    _ = 160*M*Real.sqrt N*(T^3*Real.log x ^ (A+2)) := by
      rw [Real.rpow_add hpos A 2,Real.rpow_two]; ring
    _ ≤ 160*M*Real.sqrt N*Real.sqrt N := mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = 160*(N*M) := by
      rw [mul_assoc (160*M),Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ 160*c₂*x := by linarith only [h₂]

end
end MaynardReduction.TypeBox
