import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeIteration

/- The first two sieve variables in the three-prime rough box.
Finite decompositions adapted from ThreePrimes of Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
Here the prime and Buchstab leaves use unconditional interval estimates. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
private lemma threePrimes_step2_v2_le
    {a : ℤ} {ε A c₁ c₂ C_v x Q₁ Q₂ P₁ P₂ P₃ E₁ : ℝ} {C_SW : ℝ → ℝ}
    {L₂ U₂ A₁ B₁ J₁ : ℕ}
    {S₁' S₃ : Finset ℕ} {γ_m : ℕ → ℂ}
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hy3nn : 0 ≤ y3Param x ε Q₁ Q₂)
    (hP1_1 : 1 ≤ P₁) (hP2_1 : 1 ≤ P₂) (hP3_1 : 1 ≤ P₃)
    (hP2lo : z1Param x ε ≤ P₂) (hP2hi : P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε))
    (hProdLo : c₁ * x ≤ P₁ * P₂ * P₃) (hProdHi : P₁ * P₂ * P₃ ≤ c₂ * x)
    (hL2 : ⌊P₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * P₂⌋₊)
    (hA1_1 : 1 ≤ A₁)
    (hSP1 : h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁)
    (hy2_ge1 : 1 ≤ y3Param x ε Q₁ Q₂ / (A₁ : ℝ))
    (hy2_le : y3Param x ε Q₁ Q₂ / (A₁ : ℝ) ≤ y3Param x ε Q₁ Q₂)
    (hN1P3_13 : x ^ ((1 : ℝ) / 3) ≤ (P₁ / (A₁ : ℝ)) * P₃)
    (hSubS1 : S₁' ⊆ dyadicIoc (P₁ / (A₁ : ℝ))) (hSubS3 : S₃ ⊆ dyadicIoc P₃)
    (hGammaDef : γ_m = restrictedConv S₁' S₃ (fun _ => 1) (fun _ => 1))
    (hDivγ : DivisorBounded 1 γ_m)
    (hSWα_pkg : ∀ z₁ : ℝ,
      DivisorBounded 3 (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0))
    (hSWp_pkg : ∀ L_p U_p : ℕ,
      DivisorBounded 3 (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      RoughSupported (z0Param x) (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      ∀ (P : ℝ), x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0))
    (hSWone_pkg :
      DivisorBounded 3 (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      (∀ D : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if d = 1 then (1 : ℂ) else 0)) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0))
    (hVterm : ∀ (E_sc M_sc P_k y_k : ℝ) (L_E U_E L_M U_M L_k U_k : ℕ) (β γ : ℕ → ℂ),
      MaynardModuliRegion x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 3) ≤ M_sc →
      z1Param x ε ≤ P_k → P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
      1 ≤ y_k → y_k ≤ y3Param x ε Q₁ Q₂ → y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k →
      (c₁ / 2) * x ≤ E_sc * M_sc * P_k → E_sc * M_sc * P_k ≤ (2 * c₂) * x →
      ⌊E_sc⌋₊ < L_E → U_E ≤ ⌊2 * E_sc⌋₊ →
      ⌊M_sc⌋₊ < L_M → U_M ≤ ⌊2 * M_sc⌋₊ →
      ⌊P_k⌋₊ < L_k → U_k ≤ ⌊2 * P_k⌋₊ →
      DivisorBounded 3 β → DivisorBounded 1 γ → RoughSupported (z0Param x) β →
      (x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β) →
      (∀ z₁ : ℝ, ∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0)) →
      (∀ L_p U_p : ℕ, ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)) →
      (∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0)) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Icc 1 U_k,
                if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
                then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_v * x / (Real.log x) ^ A) :
    let y₂ : ℝ := y3Param x ε Q₁ Q₂ / (A₁ : ℝ)
    let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
              if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
              then α_b d₁ * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * (n₁ * m₃) * n) else 0‖ ≤
      2 * C_v * x / (Real.log x) ^ A := by
  intro y₂ α_b
  have hA1pos : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast hA1_1
  let N₁ : ℝ := P₁ / (A₁ : ℝ)
  let α_r : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then α_b d else 0
  have hAlphaEq : ∀ d : ℕ, α_b d = α_r d := fun d => by
    dsimp [α_r, α_b]; by_cases hR : IsRoughGt (z0Param x) d
    · simp [hR]
    · simp only [hR, ↓reduceIte]
      have h0 : buchstabAlpha (z0Param x) (z1Param x ε) d = 0 := by
        dsimp [buchstabAlpha]; split_ifs with hc
        · exfalso; apply hR; intro p hp hpd; exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
        · rfl
      rw [h0]; simp
  have hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E₁ * y₂ := by
    dsimp [y₂]; rw [mul_div_assoc']
    have h1 : (A₁ : ℝ) / 2 ≤ E₁ := hSP1.2.2.2.2.2.1
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hy3nn) hA1pos.le
    have hEq : (A₁ : ℝ) / 2 * y3Param x ε Q₁ Q₂ / (A₁ : ℝ) = y3Param x ε Q₁ Q₂ / 2 := by field_simp [hA1pos.ne']
    linarith only [h2, hEq, hy3nn]
  have hEq2M : ∀ q : ℕ,
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
            if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
            then α_b d₁ * α_b d * apWeightC a q (d * d₁ * p * (n₁ * m₃) * n) else 0) =
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ m ∈ Finset.Icc (⌊N₁ * P₃⌋₊ + 1) ⌊2 * (N₁ * P₃)⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
            if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
            then α_r d₁ * γ_m m * α_b d * apWeightC a q (d * d₁ * p * m * n) else 0) +
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ m ∈ Finset.Icc (⌊2 * (N₁ * P₃)⌋₊ + 1) ⌊2 * (2 * (N₁ * P₃))⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
            if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
            then α_r d₁ * γ_m m * α_b d * apWeightC a q (d * d₁ * p * m * n) else 0) := fun q => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    have h1 := sum_bilinear_eq_two_dyadic (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ))
      (w := fun m => ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
          if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
          then α_b d₁ * α_b d * apWeightC a q (d * d₁ * p * m * n) else 0)
      (by positivity) (by linarith only [hP3_1]) hSubS1 hSubS3
    simp only [one_mul, ← hGammaDef] at h1
    rw [h1]; congr 1 <;>
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [hAlphaEq d₁]; split_ifs <;> ring
  have hCallM : ∀ M_sc : ℝ, N₁ * P₃ ≤ M_sc → M_sc ≤ 2 * (N₁ * P₃) →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
                if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
                then α_r d₁ * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * m * n) else 0‖) ≤
      C_v * x / (Real.log x) ^ A := fun M_sc hMlo hMhi => by
    have hEMlo : (c₁ / 2) * x ≤ E₁ * M_sc * P₂ := by
      have h1 : ((A₁ : ℝ) / 2) * (N₁ * P₃) * P₂ ≤ E₁ * M_sc * P₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSP1.2.2.2.2.2.1 hMlo (by positivity) (by rcases hSP1.2.2.2.2.1 with h | h <;> linarith)) (by linarith only [hP2_1])
      have hEq : ((A₁ : ℝ) / 2) * (N₁ * P₃) * P₂ = (P₁ * P₂ * P₃) / 2 := by
        dsimp [N₁]; field_simp [hA1pos.ne']
      linarith only [h1, hEq, hProdLo]
    have hEMhi : E₁ * M_sc * P₂ ≤ 2 * c₂ * x := by
      have hN1P3nn : 0 ≤ N₁ * P₃ := mul_nonneg (div_nonneg (by linarith only [hP1_1]) hA1pos.le) (by linarith only [hP3_1])
      have h1 : E₁ * M_sc * P₂ ≤ (A₁ : ℝ) * (2 * (N₁ * P₃)) * P₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSP1.2.2.2.2.2.2.1 hMhi (hN1P3nn.trans hMlo) (Nat.cast_nonneg (α := ℝ) A₁)) (by linarith only [hP2_1])
      have hEq : (A₁ : ℝ) * (2 * (N₁ * P₃)) * P₂ = 2 * (P₁ * P₂ * P₃) := by
        dsimp [N₁]; field_simp [hA1pos.ne']
      linarith only [h1, hEq, hProdHi]
    exact hVterm E₁ M_sc P₂ y₂ A₁ B₁ (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L₂ U₂ α_r γ_m
      hReg hQlo hSP1.2.2.2.2.1 (hSP1.2.2.2.2.2.2.1.trans ((Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1 |>.trans (by linarith only [hy3nn])))
      (hN1P3_13.trans hMlo) hP2lo hP2hi hy2_ge1 hy2_le hEykLo hEMlo hEMhi
      hSP1.2.2.2.2.2.2.2.1 hSP1.2.2.2.2.2.2.2.2 (Nat.lt_succ_self _) le_rfl hL2 hU2
      (hSWα_pkg (z1Param x ε)).1 hDivγ (hSWα_pkg (z1Param x ε)).2.1
      (fun h1 h2 h3 => by
        have hEq : α_r = fun d => if RoughWindows.IsRoughGe (0 : ℝ) d then α_r d else 0 := by
          funext d; have h0 : RoughWindows.IsRoughGe (0 : ℝ) d := fun p _ _ => Nat.cast_nonneg p; simp [h0]
        rw [hEq]; exact (hSWα_pkg (z1Param x ε)).2.2 E₁ 0 h1 h2 h3)
      (fun z₁ D P' h1 h2 h3 => (hSWα_pkg z₁).2.2 D P' h1 h2 h3)
      (fun L_p U_p P h1 h2 h3 => (hSWp_pkg L_p U_p).2.2 P h1 h2 h3)
      (fun D P' h1 h2 h3 => hSWone_pkg.2.2.2 D P' h1 h2 h3)
  simp_rw [hEq2M]
  have hTri := sum_q1q2_norm_add_le (a := a) (Q₁ := Q₁) (Q₂ := Q₂)
    (fun q₁ q₂ => ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ m ∈ Finset.Icc (⌊N₁ * P₃⌋₊ + 1) ⌊2 * (N₁ * P₃)⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
          if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
          then α_r d₁ * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * m * n) else 0)
    (fun q₁ q₂ => ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ m ∈ Finset.Icc (⌊2 * (N₁ * P₃)⌋₊ + 1) ⌊2 * (2 * (N₁ * P₃))⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
          if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
          then α_r d₁ * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * m * n) else 0)
  have h1 := hCallM (N₁ * P₃) le_rfl (by linarith only [show (0 : ℝ) ≤ N₁ * P₃ by positivity])
  have h2 := hCallM (2 * (N₁ * P₃)) (by linarith only [show (0 : ℝ) ≤ N₁ * P₃ by positivity]) le_rfl
  linarith only [hTri, h1, h2, show C_v * x / (Real.log x) ^ A + C_v * x / (Real.log x) ^ A = 2 * C_v * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_step2_le (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp) (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ J₁ : ℕ) (E₁ : ℝ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₂ → P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₃ → P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        4 ≤ J₁ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d₁ ∈ Finset.Icc A₁ B₁,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)),
                  ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)),
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
                    apWeightC a (q₁ * q₂) (d₁ * n₁ * m₂ * m₃)‖ ≤
          C_2 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW, hCSWpos, x_sw, hxSW16, hSWpkg⟩ := h5ThreePrimes_threePrimes_sw_package
  let E_dec2 : ℕ := h5ThreePrimes_smallSetsExp 2 3 A + 2
  let A_3 : ℝ := A + (E_dec2 : ℝ) + 1
  have hA3pos : 0 < A_3 := by dsimp [A_3]; positivity
  obtain ⟨C_v, hCvPos, x_v, hxV16, hVterm⟩ :=
    h5ThreePrimes_threePrimes_vterm_le hFouvry hSmallDiv ha hε hA (by positivity : 0 < c₁ / 2) (by linarith only [hc1, hc12] : c₁ / 2 ≤ 2 * c₂) hCSWpos
  obtain ⟨C_dec, hCdecPos, x_dec, hxDec16, hDec⟩ := h5ThreePrimes_threePrimes_decouple_d_le (a := a) (A := A) (c₂ := c₂) hA (by linarith only [hc1, hc12])
  obtain ⟨C_3, hC3Pos, x_3, hx3_16, hStep3⟩ := threePrimes_step3_le hFouvry hSmallDiv hTD ha hε hA3pos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x ≤ z1Param x ε ∧
      (1 / c₁) ≤ x ^ ((57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3) := by
    have hExpPos : 0 < (57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3 := by linarith only [hε1Le]
    have h1 := (tendsto_rpow_atTop hExpPos).eventually_ge_atTop (1 / c₁)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    refine ⟨?_, hx1⟩
    dsimp [z0Param, z1Param]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) ?_
    have h8 : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by nlinarith only [hx2, sq_nonneg (Real.log (Real.log x))]
    have h18 : 1 / (Real.log (Real.log x)) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith only [h18, hε1Pos]
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_sw x_v) (max (max x_dec x_3) x_ev)
  let C_2 : ℝ := 2 * C_v + C_dec + 5 * C_3
  refine ⟨C_2, by positivity, x₀, ((hxSW16.trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ J₁ E₁
    hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hSP1
  have hxSW : x_sw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx0
  have hxV : x_v ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx0
  have hxDec : x_dec ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx3 : x_3 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx16 : 16 ≤ x := hxSW16.trans hxSW
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨hz0z1, hc1Exp⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  obtain ⟨hSWα_pkg, hSWp_pkg, hSWone_pkg, _⟩ := hSWpkg x hxSW
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hy3_100, hy3_16, _, _⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  have hy3nn : 0 ≤ y3Param x ε Q₁ Q₂ := (Real.rpow_nonneg hxPos.le _).trans hy3_100
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1_1 : 1 ≤ P₁ := hZ1ge1.trans hP1lo
  have hP2_1 : 1 ≤ P₂ := hZ1ge1.trans hP2lo
  have hP3_1 : 1 ≤ P₃ := hZ1ge1.trans hP3lo
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2_1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3_1; omega
  have hA1_1 : 1 ≤ A₁ := hSP1.1
  have hA1pos : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast hA1_1
  let y₂ : ℝ := y3Param x ε Q₁ Q₂ / (A₁ : ℝ)
  have hy2_ge1 : 1 ≤ y₂ := by
    dsimp [y₂]; rw [one_le_div hA1pos]; exact (Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1
  have hy2_le : y₂ ≤ y3Param x ε Q₁ Q₂ := div_le_self hy3nn (by exact_mod_cast hA1_1)
  let I₁' := Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)
  let N₁ : ℝ := P₁ / (A₁ : ℝ)
  have hSc1 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP1_1]) hA1_1 hL1 hU1
  have hN1P3_13 : x ^ ((1 : ℝ) / 3) ≤ N₁ * P₃ := by
    have hA1le : (A₁ : ℝ) ≤ x ^ ((1 : ℝ) / 16) :=
      ((Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1).trans
        (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    have hP13 : c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) ≤ P₁ * P₃ := by
      rw [div_le_iff₀ (by positivity)]
      exact hProdLo.trans (by
        have := mul_le_mul_of_nonneg_left hP2hi (mul_nonneg (by linarith only [hP1_1]) (by linarith only [hP3_1]))
        linarith only [this, show P₁ * P₂ * P₃ = P₁ * P₃ * P₂ by ring])
    dsimp [N₁]; rw [div_mul_eq_mul_div]
    calc x ^ ((1 : ℝ) / 3) ≤ c₁ * x ^ ((57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁) := by
            have h1 := mul_le_mul_of_nonneg_left hc1Exp hc1.le
            rw [mul_one_div_cancel hc1.ne'] at h1
            calc x ^ ((1 : ℝ) / 3) = 1 * x ^ ((1 : ℝ) / 3) := (one_mul _).symm
              _ ≤ (c₁ * x ^ ((57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3)) * x ^ ((1 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = c₁ * x ^ ((57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
      _ = (c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁)) / x ^ ((1 : ℝ) / 16) := by
            rw [div_div, ← Real.rpow_add hxPos, mul_div_assoc]; congr 1
            rw [eq_div_iff (Real.rpow_pos_of_pos hxPos _).ne', ← Real.rpow_add hxPos,
              show (57 : ℝ) / 112 - (4 : ℝ) / 5 * ε₁ + ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁ + (1 : ℝ) / 16) = 1 by ring, Real.rpow_one]
      _ ≤ (P₁ * P₃) / (A₁ : ℝ) := div_le_div₀ (by positivity) hP13 hA1pos hA1le
  let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
  let α_r : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then α_b d else 0
  have hAlphaEq : ∀ d : ℕ, α_b d = α_r d := fun d => by
    dsimp [α_r, α_b]; by_cases hR : IsRoughGt (z0Param x) d
    · simp [hR]
    · simp only [hR, ↓reduceIte]
      have h0 : buchstabAlpha (z0Param x) (z1Param x ε) d = 0 := by
        dsimp [buchstabAlpha]; split_ifs with hc
        · exfalso; apply hR; intro p hp hpd; exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
        · rfl
      rw [h0]; simp
  let S₁' := I₁'.filter (IsRoughGt (z0Param x))
  let S₃ := (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε))
  have hSubS1 : S₁' ⊆ dyadicIoc N₁ := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hSc1.1 h1, h2.trans hSc1.2⟩
  have hSubS3 : S₃ ⊆ dyadicIoc P₃ := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL3 h1, h2.trans hU3⟩
  let γ_m : ℕ → ℂ := restrictedConv S₁' S₃ (fun _ => 1) (fun _ => 1)
  have hDivγ : DivisorBounded 1 γ_m := by
    have h0 : DivisorBounded 0 (fun _ => (1 : ℂ)) := fun _ _ => by rw [norm_one, Real.rpow_zero]
    have h := divisorBounded_restrictedConv (I₁ := S₁') (I₂ := S₃) le_rfl le_rfl
      (fun n hn => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
      (fun m hm => hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) h0 h0
    simpa only [show (0 : ℝ) + 0 + 1 = 1 by norm_num] using h

  have hV2bound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
                if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
                then α_b d₁ * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * (n₁ * m₃) * n) else 0‖) ≤
      2 * C_v * x / (Real.log x) ^ A :=
    threePrimes_step2_v2_le hReg hQlo hy3nn
      hP1_1 hP2_1 hP3_1 hP2lo hP2hi hProdLo hProdHi hL2 hU2 hA1_1 hSP1 hy2_ge1 hy2_le hN1P3_13
      hSubS1 hSubS3 rfl hDivγ hSWα_pkg hSWp_pkg hSWone_pkg
      (fun E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ =>
        hVterm x Q₁ Q₂ E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ hxV)

  let J₂ : ℕ := ⌊(Real.log x) ^ E_dec2⌋₊
  let kY₂ : ℕ := Nat.log 2 ⌊y₂⌋₊ + 1
  have hJ2ge4 : 4 ≤ J₂ := Nat.le_floor (by
    have h2 : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
    have hE2 : 2 ≤ E_dec2 := by have := h5ThreePrimes_smallSetsExp_ge_two 2 3 A; dsimp [E_dec2]; omega
    exact h2.trans (pow_le_pow_right₀ (by linarith only [hlogGe2]) hE2))
  have hJ2lePow : (J₂ : ℝ) ≤ (Real.log x) ^ E_dec2 := Nat.floor_le (pow_nonneg hlogPos.le E_dec2)
  let w₁ : ℕ → ℂ := restrictedConv (Finset.Icc A₁ B₁) S₁' α_b (fun _ => 1)
  let w₃ : ℕ → ℂ := fun _ => (1 : ℂ)
  have hMemW1 : ∀ d₁ ∈ Finset.Icc A₁ B₁, ∀ n₁ ∈ S₁', d₁ * n₁ ∈ Finset.Icc 1 ⌊4 * P₁⌋₊ := fun d₁ hd1 n₁ hn1 => by
    have hd1_1 : 1 ≤ d₁ := hA1_1.trans (Finset.mem_Icc.mp hd1).1
    have hn1_1 : 1 ≤ n₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1; omega
    have hd1Le : (d₁ : ℝ) ≤ 2 * (A₁ : ℝ) := by
      have h1J : (1 : ℝ) / (J₁ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ J₁ by omega)) (by positivity)
      have hB := hSP1.2.2.2.1; have h1 : (d₁ : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd1).2
      nlinarith only [h1, hB, h1J, Nat.cast_nonneg (α := ℝ) A₁]
    have hn1Le : (n₁ : ℝ) ≤ 2 * N₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2.trans hSc1.2)).trans (Nat.floor_le (by positivity))
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1_1 hn1_1, Nat.le_floor ?_⟩
    push_cast
    calc (d₁ : ℝ) * (n₁ : ℝ) ≤ (2 * (A₁ : ℝ)) * (2 * N₁) := mul_le_mul hd1Le hn1Le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * P₁ := by dsimp [N₁]; field_simp [hA1pos.ne']; ring
  have hCollapse1 : ∀ (F : ℕ → ℕ → ℂ),
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃, α_b d₁ * F (d₁ * n₁) m₃) =
      ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, w₁ u * w₃ v * F u v := fun F => by
    have h := sum_mul_eq_sum_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := S₁') (J := Finset.Icc 1 ⌊4 * P₁⌋₊)
      (f₁ := α_b) (f₂ := fun _ => (1 : ℂ)) (w := fun u => ∑ v ∈ S₃, F u v) hMemW1
    calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', α_b d₁ * (1 : ℂ) * ∑ v ∈ S₃, F (d₁ * n₁) v := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_one, Finset.mul_sum]
      _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, w₁ u * ∑ v ∈ S₃, F u v := h
      _ = _ := Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [w₃]
  have hDivW3 : DivisorBounded 1 w₃ := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [w₃]; rw [norm_one, Real.rpow_one]; exact hd1
  have hS3bd : ∀ v ∈ S₃, 1 ≤ v ∧ v ≤ ⌊4 * P₃⌋₊ := fun v hv =>
    ⟨hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2.trans (hU3.trans (Nat.floor_mono (by linarith only [hP3_1])))⟩
  have hDecBound := hDec x Q₁ Q₂ y₂ P₁ P₃ P₂ L₂ U₂ (Finset.Icc 1 ⌊4 * P₁⌋₊) S₃ w₁ w₃ α_b
    hxDec hQ1 hQ2 hQ34 hy2_ge1 (hy2_le.trans (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))))
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hP2lo)
    hP1_1 hP3_1 (by linarith only [hProdHi, show P₁ * P₃ * P₂ = P₁ * P₂ * P₃ by ring])
    hL2_1 hU2 (fun _ hu => Finset.mem_Icc.mp hu) hS3bd
    (divisorBounded_decoupled_factor hA1_1 (by omega)) hDivW3
    (fun d => by dsimp [α_b]; rw [Complex.norm_real]; exact abs_buchstabAlpha_le_one _ _ d)
  have hPiece3 : ∀ (A₂ B₂ : ℕ) (E₂ : ℝ), h5ThreePrimes_IsShortPiece y₂ J₂ A₂ B₂ E₂ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc A₂ B₂,
            ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
              w₁ u * w₃ v * α_b d₂ * apWeightC a (q₁ * q₂) (u * v * d₂ * n₂)‖) ≤
      C_3 * x / (Real.log x) ^ A_3 := fun A₂ B₂ E₂ hSP2 => by
    have hEqP : ∀ q : ℕ,
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc A₂ B₂,
          ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
            w₁ u * w₃ v * α_b d₂ * apWeightC a q (u * v * d₂ * n₂)) =
        ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁',
          ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)), ∑ m₃ ∈ S₃,
            α_b d₁ * α_b d₂ * apWeightC a q (d₁ * d₂ * n₁ * n₂ * m₃) := fun q => by
      have h1 := (hCollapse1 (fun u v => ∑ d₂ ∈ Finset.Icc A₂ B₂,
        ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
          α_b d₂ * apWeightC a q (u * v * d₂ * n₂))).symm
      calc _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, w₁ u * w₃ v *
                ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                  α_b d₂ * apWeightC a q (u * v * d₂ * n₂) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃, α_b d₁ *
              ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                α_b d₂ * apWeightC a q ((d₁ * n₁) * m₃ * d₂ * n₂) := h1
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃, ∑ d₂ ∈ Finset.Icc A₂ B₂,
              ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                α_b d₁ * α_b d₂ * apWeightC a q (d₁ * d₂ * n₁ * n₂ * m₃) := by
              refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun m₃ _ => ?_
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun n₂ _ => ?_
              rw [show (d₁ * n₁) * m₃ * d₂ * n₂ = d₁ * d₂ * n₁ * n₂ * m₃ by ring]; ring
        _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              calc _ = ∑ n₁ ∈ _, ∑ d₂ ∈ _, ∑ m₃ ∈ _, ∑ n₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ d₂ ∈ _, ∑ n₁ ∈ _, ∑ m₃ ∈ _, ∑ n₂ ∈ _, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [hEqP]
    exact hStep3 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ J₁ J₂ E₁ E₂
      hx3 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hJ2ge4 hSP1 hSP2
  have hOnePiece : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃,
            ∑ n₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z0Param x)),
              w₁ u * w₃ v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n₂)‖) ≤ C_3 * x / (Real.log x) ^ A := by
    have hEq1 : ∀ q : ℕ,
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ n₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z0Param x)),
          w₁ u * w₃ v * α_b 1 * apWeightC a q (u * v * 1 * n₂)) =
        ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc 1 1,
          ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / 1 + 1) (U₂ / 1)).filter (IsRoughGt (z0Param x)), w₁ u * w₃ v * α_b d₂ * apWeightC a q (u * v * d₂ * n₂) := fun q => by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.div_one, Nat.div_one, show L₂ - 1 + 1 = L₂ by omega]
    simp_rw [hEq1]
    exact (hPiece3 1 1 ((1 : ℝ) / 2) (h5ThreePrimes_isShortPiece_one hy2_ge1 (by omega))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC3Pos.le hxPos.le) (Real.rpow_pos_of_pos hlogPos A)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by dsimp [A_3]; linarith [Nat.cast_nonneg (α := ℝ) E_dec2])))
  have hShortPieces : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range kY₂, ∑ t ∈ Finset.range J₂,
            ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₂ t) (h5ThreePrimes_shortHi y₂ j J₂ t),
              ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / h5ThreePrimes_shortLo j J₂ t + 1) (U₂ / h5ThreePrimes_shortLo j J₂ t)).filter (IsRoughGt (z0Param x)),
                w₁ u * w₃ v * α_b d₂ * apWeightC a (q₁ * q₂) (u * v * d₂ * n₂)‖) ≤
      4 * C_3 * x / (Real.log x) ^ A := by
    have hEach : ∀ j ∈ Finset.range kY₂, ∀ t ∈ Finset.range J₂,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₂ t) (h5ThreePrimes_shortHi y₂ j J₂ t),
              ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / h5ThreePrimes_shortLo j J₂ t + 1) (U₂ / h5ThreePrimes_shortLo j J₂ t)).filter (IsRoughGt (z0Param x)),
                w₁ u * w₃ v * α_b d₂ * apWeightC a (q₁ * q₂) (u * v * d₂ * n₂)‖) ≤
        C_3 * x / (Real.log x) ^ A_3 := fun j _ t ht => by
      by_cases hNon : h5ThreePrimes_shortLo j J₂ t ≤ h5ThreePrimes_shortHi y₂ j J₂ t
      · exact hPiece3 (h5ThreePrimes_shortLo j J₂ t) (h5ThreePrimes_shortHi y₂ j J₂ t) ((2 ^ j : ℕ) : ℝ)
          (h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hy2_ge1]) (by omega) (Finset.mem_range.mp ht) hNon)
      · simp only [Finset.Icc_eq_empty hNon, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
        exact div_nonneg (mul_nonneg hC3Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _)
    have hkY2le : (kY₂ : ℝ) ≤ 4 * Real.log x :=
      three_rough_log hx16 (((Nat.floor_le (by linarith only [hy2_ge1])).trans
        ((hy2_le.trans hy3_16).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))).trans (by linarith only [hx16]))
    calc _ ≤ ∑ j ∈ Finset.range kY₂, ∑ t ∈ Finset.range J₂, (C_3 * x / (Real.log x) ^ A_3) :=
          ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans_eq
            (h5ThreePrimes_sum_comm_2_2 _ _ _ _ _)).trans
            (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEach j hj t ht)
      _ = (kY₂ : ℝ) * (J₂ : ℝ) * (C_3 * x / (Real.log x) ^ A_3) := by simp [mul_assoc]
      _ ≤ (4 * Real.log x * (Real.log x) ^ E_dec2) * (C_3 * x / (Real.log x) ^ A_3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkY2le hJ2lePow (Nat.cast_nonneg J₂) (by positivity)) (by positivity)
      _ = 4 * C_3 * x / (Real.log x) ^ A := by
          dsimp [A_3]; rw [Real.rpow_add hlogPos, Real.rpow_add hlogPos, Real.rpow_natCast, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_dec2).ne', hlogPos.ne']
  have hMainSplit : ∀ q : ℕ,
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)), ∑ m₃ ∈ S₃,
        α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃)) =
      (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
        if d * n ∈ Finset.Icc L₂ U₂ then w₁ u * w₃ v * α_b d * apWeightC a q (u * v * d * n) else 0) -
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
            if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
            then α_b d₁ * α_b d * apWeightC a q (d * d₁ * p * (n₁ * m₃) * n) else 0) := fun q => by
    have hSw23 : (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)), ∑ m₃ ∈ S₃,
          α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃)) =
        ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃, ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)),
          α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hSw23]
    have hIn : ∀ d₁ n₁ m₃ : ℕ,
        (∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)), α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃)) =
        (∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₂ U₂ then α_b d₁ * α_b d * apWeightC a q ((d₁ * n₁) * m₃ * d * n) else 0) -
        (∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
            if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
            then α_b d₁ * α_b d * apWeightC a q (d * d₁ * p * (n₁ * m₃) * n) else 0) := fun d₁ n₁ m₃ => by
      refine (h5ThreePrimes_buchstab_Icc_expand hz0z1 hy2_ge1 hL2_1 (fun m₂ => α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃))).trans
        (congrArg₂ Sub.sub ?_ ?_)
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · rw [show d₁ * n₁ * (d * n) * m₃ = (d₁ * n₁) * m₃ * d * n by ring]; dsimp [α_b]; ring
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · rw [show d₁ * n₁ * (d * p * n) * m₃ = d * d₁ * p * (n₁ * m₃) * n by ring]; dsimp [α_b]; ring
        · rfl
    simp_rw [hIn, Finset.sum_sub_distrib]
    refine congrArg₂ Sub.sub ?_ rfl
    have hC := hCollapse1 (fun u v => ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
      if d * n ∈ Finset.Icc L₂ U₂ then α_b d * apWeightC a q (u * v * d * n) else 0)
    calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃, α_b d₁ *
              ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
                if d * n ∈ Finset.Icc L₂ U₂ then α_b d * apWeightC a q ((d₁ * n₁) * m₃ * d * n) else 0 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, w₁ u * w₃ v *
            ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
              if d * n ∈ Finset.Icc L₂ U₂ then α_b d * apWeightC a q (u * v * d * n) else 0 := hC
      _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hMainSplit (q₁ * q₂))).trans_le ?_
  have hTot := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      h5ThreePrimes_norm_sub_le_decouple_four
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊,
          ∑ n ∈ (Finset.Icc 1 U₂).filter (IsRoughGt (z0Param x)),
            if d * n ∈ Finset.Icc L₂ U₂ then w₁ u * w₃ v * α_b d * apWeightC a (q₁ * q₂) (u * v * d * n) else 0)
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ n ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z0Param x)),
            w₁ u * w₃ v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n))
        (∑ j ∈ Finset.range kY₂, ∑ t ∈ Finset.range J₂,
          ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ S₃, ∑ d₂ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₂ t) (h5ThreePrimes_shortHi y₂ j J₂ t),
            ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / h5ThreePrimes_shortLo j J₂ t + 1) (U₂ / h5ThreePrimes_shortLo j J₂ t)).filter (IsRoughGt (z0Param x)),
              w₁ u * w₃ v * α_b d₂ * apWeightC a (q₁ * q₂) (u * v * d₂ * n₂))
        (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₂⌋₊, ∑ n ∈ Finset.Icc 1 U₂,
              if y₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₂ U₂
              then α_b d₁ * α_b d * apWeightC a (q₁ * q₂) (d * d₁ * p * (n₁ * m₃) * n) else 0)
  simp only [Finset.sum_add_distrib] at hTot
  linarith only [hTot, hDecBound, hOnePiece, hShortPieces, hV2bound,
    show C_dec * x / (Real.log x) ^ A + C_3 * x / (Real.log x) ^ A + 4 * C_3 * x / (Real.log x) ^ A + 2 * C_v * x / (Real.log x) ^ A =
      C_2 * x / (Real.log x) ^ A by dsimp [C_2]; ring]

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_rough_v1_le
    {a : ℤ} {ε A c₁ c₂ C_v x Q₁ Q₂ P₁ P₂ P₃ : ℝ} {C_SW : ℝ → ℝ}
    {L₁ U₁ : ℕ} {S₂ S₃ : Finset ℕ} {γ_m : ℕ → ℂ}
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hy1_ge1 : 1 ≤ y3Param x ε Q₁ Q₂)
    (hP1_1 : 1 ≤ P₁) (hP2_1 : 1 ≤ P₂) (hP3_1 : 1 ≤ P₃)
    (hP1lo : z1Param x ε ≤ P₁) (hP1hi : P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε))
    (hProdLo : c₁ * x ≤ P₁ * P₂ * P₃) (hProdHi : P₁ * P₂ * P₃ ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hP23_13 : x ^ ((1 : ℝ) / 3) ≤ P₂ * P₃)
    (hSubS2 : S₂ ⊆ dyadicIoc P₂) (hSubS3 : S₃ ⊆ dyadicIoc P₃)
    (hGammaDef : γ_m = restrictedConv S₂ S₃ (fun _ => 1) (fun _ => 1))
    (hDivγ : DivisorBounded 1 γ_m)
    (hSWα_pkg : ∀ z₁ : ℝ,
      DivisorBounded 3 (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0))
    (hSWp_pkg : ∀ L_p U_p : ℕ,
      DivisorBounded 3 (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      RoughSupported (z0Param x) (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      ∀ (P : ℝ), x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0))
    (hSWone_pkg :
      DivisorBounded 3 (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      (∀ D : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if d = 1 then (1 : ℂ) else 0)) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0))
    (hVterm : ∀ (E_sc M_sc P_k y_k : ℝ) (L_E U_E L_M U_M L_k U_k : ℕ) (β γ : ℕ → ℂ),
      MaynardModuliRegion x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 3) ≤ M_sc →
      z1Param x ε ≤ P_k → P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
      1 ≤ y_k → y_k ≤ y3Param x ε Q₁ Q₂ → y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k →
      (c₁ / 2) * x ≤ E_sc * M_sc * P_k → E_sc * M_sc * P_k ≤ c₂ * x →
      ⌊E_sc⌋₊ < L_E → U_E ≤ ⌊2 * E_sc⌋₊ →
      ⌊M_sc⌋₊ < L_M → U_M ≤ ⌊2 * M_sc⌋₊ →
      ⌊P_k⌋₊ < L_k → U_k ≤ ⌊2 * P_k⌋₊ →
      DivisorBounded 3 β → DivisorBounded 1 γ → RoughSupported (z0Param x) β →
      (x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β) →
      (∀ z₁ : ℝ, ∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0)) →
      (∀ L_p U_p : ℕ, ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)) →
      (∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0)) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Icc 1 U_k,
                if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
                then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_v * x / (Real.log x) ^ A) :
    let y₁ : ℝ := y3Param x ε Q₁ Q₂
    let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
              then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0‖ ≤
      2 * C_v * x / (Real.log x) ^ A := by
  intro y₁ α_b
  let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
  have hEq2M : ∀ q : ℕ,
      (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) =
      (∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊P₂ * P₃⌋₊ + 1) ⌊2 * (P₂ * P₃)⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then one1 e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) +
      (∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊2 * (P₂ * P₃)⌋₊ + 1) ⌊2 * (2 * (P₂ * P₃))⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then one1 e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) := fun q => by
    simp_rw [Finset.Icc_self, Finset.sum_singleton]
    have h1 := sum_bilinear_eq_two_dyadic (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ))
      (w := fun m => ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then α_b d * apWeightC a q (d * 1 * p * m * n) else 0)
      (by linarith only [hP2_1]) (by linarith only [hP3_1]) hSubS2 hSubS3
    simp only [one_mul, ← hGammaDef] at h1
    rw [h1]; congr 1 <;>
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      simp only [one1, ↓reduceIte, one_mul]; split_ifs <;> ring
  have hCallM : ∀ M_sc : ℝ, P₂ * P₃ ≤ M_sc → M_sc ≤ 2 * (P₂ * P₃) →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
                then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖) ≤
      C_v * x / (Real.log x) ^ A := fun M_sc hMlo hMhi => by
    exact hVterm ((1 : ℝ) / 2) M_sc P₁ y₁ 1 1 (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L₁ U₁ one1 γ_m
      hReg hQlo (Or.inl rfl) (by linarith only [hy1_ge1]) (hP23_13.trans hMlo) hP1lo hP1hi hy1_ge1 le_rfl
      (by dsimp [y₁]; linarith only [hy1_ge1])
      (by nlinarith only [hMlo, hP1_1, hProdLo]) (by nlinarith only [hMhi, hP1_1, hProdHi])
      (by rw [Nat.floor_eq_zero.mpr (by norm_num)]; omega) (by rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
      (Nat.lt_succ_self _) le_rfl hL1 hU1
      hSWone_pkg.1 hDivγ hSWone_pkg.2.1 (hSWone_pkg.2.2.1 ((1 : ℝ) / 2))
      (fun z₁ D P' h1 h2 h3 => (hSWα_pkg z₁).2.2 D P' h1 h2 h3)
      (fun L_p U_p P h1 h2 h3 => (hSWp_pkg L_p U_p).2.2 P h1 h2 h3)
      (fun D P' h1 h2 h3 => hSWone_pkg.2.2.2 D P' h1 h2 h3)
  simp_rw [hEq2M]
  have hTri := sum_q1q2_norm_add_le (a := a) (Q₁ := Q₁) (Q₂ := Q₂)
    (fun q₁ q₂ => ∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊P₂ * P₃⌋₊ + 1) ⌊2 * (P₂ * P₃)⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
    (fun q₁ q₂ => ∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊2 * (P₂ * P₃)⌋₊ + 1) ⌊2 * (2 * (P₂ * P₃))⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
  have h1 := hCallM (P₂ * P₃) le_rfl (by nlinarith only [hP2_1, hP3_1])
  have h2 := hCallM (2 * (P₂ * P₃)) (by nlinarith only [hP2_1, hP3_1]) le_rfl
  linarith only [hTri, h1, h2, show C_v * x / (Real.log x) ^ A + C_v * x / (Real.log x) ^ A = 2 * C_v * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 3000000 in
lemma threePrimes_rough_box_le (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp) (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₂ → P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₃ → P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)),
              ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)),
                ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)),
                  apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃)‖ ≤
          C_1 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW, hCSWpos, x_sw, hxSW16, hSWpkg⟩ := h5ThreePrimes_threePrimes_sw_package
  let E_dec1 : ℕ := h5ThreePrimes_smallSetsExp 2 3 A + 2
  let A_2 : ℝ := A + (E_dec1 : ℝ) + 1
  have hA2pos : 0 < A_2 := by dsimp [A_2]; positivity
  obtain ⟨C_v, hCvPos, x_v, hxV16, hVterm⟩ :=
    h5ThreePrimes_threePrimes_vterm_le hFouvry hSmallDiv ha hε hA (by positivity : 0 < c₁ / 2) (by linarith only [hc1, hc12] : c₁ / 2 ≤ c₂) hCSWpos
  obtain ⟨C_dec, hCdecPos, x_dec, hxDec16, hDec⟩ := h5ThreePrimes_threePrimes_decouple_d_le (a := a) (A := A) (c₂ := c₂) hA (by linarith only [hc1, hc12])
  obtain ⟨C_2, hC2Pos, x_2, hx2_16, hStep2⟩ := h5ThreePrimes_threePrimes_step2_le hFouvry hSmallDiv hTD ha hε hA2pos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x ≤ z1Param x ε ∧
      (1 / c₁) ≤ x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3) := by
    have hExpPos : 0 < (4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3 := by linarith only [hε1Le]
    have h1 := (tendsto_rpow_atTop hExpPos).eventually_ge_atTop (1 / c₁)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    refine ⟨?_, hx1⟩
    dsimp [z0Param, z1Param]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) ?_
    have h8 : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by nlinarith only [hx2, sq_nonneg (Real.log (Real.log x))]
    have h18 : 1 / (Real.log (Real.log x)) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith only [h18, hε1Pos]
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_sw x_v) (max (max x_dec x_2) x_ev)
  let C_1 : ℝ := 2 * C_v + C_dec + 5 * C_2
  refine ⟨C_1, by positivity, x₀, ((hxSW16.trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃
    hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3
  have hxSW : x_sw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx0
  have hxV : x_v ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx0
  have hxDec : x_dec ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx2 : x_2 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx16 : 16 ≤ x := hxSW16.trans hxSW
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨hz0z1, hc1Exp⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  obtain ⟨hSWα_pkg, hSWp_pkg, hSWone_pkg, _⟩ := hSWpkg x hxSW
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hy3_100, hy3_16, _, _⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  let y₁ : ℝ := y3Param x ε Q₁ Q₂
  have hy1_ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hy3_100
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1_1 : 1 ≤ P₁ := hZ1ge1.trans hP1lo
  have hP2_1 : 1 ≤ P₂ := hZ1ge1.trans hP2lo
  have hP3_1 : 1 ≤ P₃ := hZ1ge1.trans hP3lo
  have hL1_1 : 1 ≤ L₁ := by have : 1 ≤ ⌊P₁⌋₊ := Nat.le_floor hP1_1; omega
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2_1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3_1; omega
  have hP23_13 : x ^ ((1 : ℝ) / 3) ≤ P₂ * P₃ := by
    have hP23 : c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) ≤ P₂ * P₃ := by
      rw [div_le_iff₀ (by positivity)]
      exact hProdLo.trans (by
        have := mul_le_mul_of_nonneg_right hP1hi (mul_nonneg (by linarith only [hP2_1]) (by linarith only [hP3_1]))
        linarith only [this, show P₂ * P₃ * x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) = x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) * (P₂ * P₃) by ring,
          show P₁ * P₂ * P₃ = P₁ * (P₂ * P₃) by ring])
    calc x ^ ((1 : ℝ) / 3) ≤ c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) := by
            have h1 := mul_le_mul_of_nonneg_left hc1Exp hc1.le
            rw [mul_one_div_cancel hc1.ne'] at h1
            calc x ^ ((1 : ℝ) / 3) = 1 * x ^ ((1 : ℝ) / 3) := (one_mul _).symm
              _ ≤ (c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3)) * x ^ ((1 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
      _ = c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) := by
            rw [mul_div_assoc]; congr 1
            rw [eq_div_iff (Real.rpow_pos_of_pos hxPos _).ne', ← Real.rpow_add hxPos,
              show (4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ + ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) = 1 by ring, Real.rpow_one]
      _ ≤ P₂ * P₃ := hP23
  let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
  let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
  let S₂ := (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε))
  let S₃ := (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε))
  have hSubS2 : S₂ ⊆ dyadicIoc P₂ := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hU2⟩
  have hSubS3 : S₃ ⊆ dyadicIoc P₃ := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL3 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hU3⟩
  let γ_m : ℕ → ℂ := restrictedConv S₂ S₃ (fun _ => 1) (fun _ => 1)
  have hDivγ : DivisorBounded 1 γ_m := by
    have h0 : DivisorBounded 0 (fun _ => (1 : ℂ)) := fun _ _ => by rw [norm_one, Real.rpow_zero]
    have h := divisorBounded_restrictedConv (I₁ := S₂) (I₂ := S₃) le_rfl le_rfl
      (fun m hm => hL2_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) h0 h0
    simpa only [show (0 : ℝ) + 0 + 1 = 1 by norm_num] using h

  have hV1bound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
                then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0‖) ≤
      2 * C_v * x / (Real.log x) ^ A :=
    h5ThreePrimes_threePrimes_rough_v1_le hReg hQlo hy1_ge1 hP1_1 hP2_1 hP3_1 hP1lo hP1hi hProdLo hProdHi hL1 hU1
      hP23_13 hSubS2 hSubS3 rfl hDivγ hSWα_pkg hSWp_pkg hSWone_pkg
      (fun E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ =>
        hVterm x Q₁ Q₂ E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ hxV)

  let J₁ : ℕ := ⌊(Real.log x) ^ E_dec1⌋₊
  let kY₁ : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  have hJ1ge4 : 4 ≤ J₁ := Nat.le_floor (by
    have h2 : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
    have hE2 : 2 ≤ E_dec1 := by have := h5ThreePrimes_smallSetsExp_ge_two 2 3 A; dsimp [E_dec1]; omega
    exact h2.trans (pow_le_pow_right₀ (by linarith only [hlogGe2]) hE2))
  have hJ1lePow : (J₁ : ℝ) ≤ (Real.log x) ^ E_dec1 := Nat.floor_le (pow_nonneg hlogPos.le E_dec1)
  let w_const : ℕ → ℂ := fun _ => (1 : ℂ)
  have hDivConst : DivisorBounded 1 w_const := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [w_const]; rw [norm_one, Real.rpow_one]; exact hd1
  have hS2bd : ∀ u ∈ S₂, 1 ≤ u ∧ u ≤ ⌊4 * P₂⌋₊ := fun u hu =>
    ⟨hL2_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2.trans (hU2.trans (Nat.floor_mono (by linarith only [hP2_1])))⟩
  have hS3bd : ∀ v ∈ S₃, 1 ≤ v ∧ v ≤ ⌊4 * P₃⌋₊ := fun v hv =>
    ⟨hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2.trans (hU3.trans (Nat.floor_mono (by linarith only [hP3_1])))⟩
  have hDecBound := hDec x Q₁ Q₂ y₁ P₂ P₃ P₁ L₁ U₁ S₂ S₃ w_const w_const α_b
    hxDec hQ1 hQ2 hQ34 hy1_ge1 (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hP1lo)
    hP2_1 hP3_1 (by linarith only [hProdHi, show P₂ * P₃ * P₁ = P₁ * P₂ * P₃ by ring])
    hL1_1 hU1 hS2bd hS3bd hDivConst hDivConst
    (fun d => by dsimp [α_b]; rw [Complex.norm_real]; exact abs_buchstabAlpha_le_one _ _ d)
  have hPiece2 : ∀ (A₁ B₁ : ℕ) (E₁ : ℝ), h5ThreePrimes_IsShortPiece y₁ J₁ A₁ B₁ E₁ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc A₁ B₁,
            ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
              w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
      C_2 * x / (Real.log x) ^ A_2 := fun A₁ B₁ E₁ hSP1 => by
    have hEqP : ∀ q : ℕ,
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc A₁ B₁,
          ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b d₁ * apWeightC a q (u * v * d₁ * n₁)) =
        ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
          ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃) := fun q => by
      calc _ = ∑ u ∈ S₂, ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ v ∈ S₃,
                ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                  α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) := by
              refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n₁ _ => by
                simp only [w_const, one_mul, show u * v * d₁ * n₁ = d₁ * n₁ * u * v by ring]
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ u ∈ S₂, ∑ v ∈ S₃,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) := Finset.sum_comm
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ u ∈ S₂,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)), ∑ v ∈ S₃,
                α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [hEqP]
    exact hStep2 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ J₁ E₁
      hx2 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1ge4 hSP1
  have hOnePiece : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n₁)‖) ≤ C_2 * x / (Real.log x) ^ A := by
    have hEq1 : ∀ q : ℕ,
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
          w_const u * w_const v * α_b 1 * apWeightC a q (u * v * 1 * n₁)) =
        ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc 1 1,
          ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / 1 + 1) (U₁ / 1)).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b d₁ * apWeightC a q (u * v * d₁ * n₁) := fun q => by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.div_one, Nat.div_one, show L₁ - 1 + 1 = L₁ by omega]
    simp_rw [hEq1]
    exact (hPiece2 1 1 ((1 : ℝ) / 2) (h5ThreePrimes_isShortPiece_one hy1_ge1 (by omega))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC2Pos.le hxPos.le) (Real.rpow_pos_of_pos hlogPos A)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by dsimp [A_2]; linarith [Nat.cast_nonneg (α := ℝ) E_dec1])))
  have hShortPieces : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁,
            ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
                w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
      4 * C_2 * x / (Real.log x) ^ A := by
    have hEach : ∀ j ∈ Finset.range kY₁, ∀ t ∈ Finset.range J₁,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
                w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
        C_2 * x / (Real.log x) ^ A_2 := fun j _ t ht => by
      by_cases hNon : h5ThreePrimes_shortLo j J₁ t ≤ h5ThreePrimes_shortHi y₁ j J₁ t
      · exact hPiece2 (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t) ((2 ^ j : ℕ) : ℝ)
          (h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hy1_ge1]) (by omega) (Finset.mem_range.mp ht) hNon)
      · simp only [Finset.Icc_eq_empty hNon, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
        exact div_nonneg (mul_nonneg hC2Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _)
    have hkY1le : (kY₁ : ℝ) ≤ 4 * Real.log x :=
      three_rough_log hx16 (((Nat.floor_le (by linarith only [hy1_ge1])).trans
        (hy3_16.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))).trans (by linarith only [hx16]))
    calc _ ≤ ∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁, (C_2 * x / (Real.log x) ^ A_2) :=
          ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans_eq
            (h5ThreePrimes_sum_comm_2_2 _ _ _ _ _)).trans
            (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEach j hj t ht)
      _ = (kY₁ : ℝ) * (J₁ : ℝ) * (C_2 * x / (Real.log x) ^ A_2) := by simp [mul_assoc]
      _ ≤ (4 * Real.log x * (Real.log x) ^ E_dec1) * (C_2 * x / (Real.log x) ^ A_2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkY1le hJ1lePow (Nat.cast_nonneg J₁) (by positivity)) (by positivity)
      _ = 4 * C_2 * x / (Real.log x) ^ A := by
          dsimp [A_2]; rw [Real.rpow_add hlogPos, Real.rpow_add hlogPos, Real.rpow_natCast, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_dec1).ne', hlogPos.ne']
  have hMainSplit : ∀ q : ℕ,
      (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, apWeightC a q (m₁ * m₂ * m₃)) =
      (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
        if d * n ∈ Finset.Icc L₁ U₁ then w_const u * w_const v * α_b d * apWeightC a q (u * v * d * n) else 0) -
      (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) := fun q => by
    have hSw : (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, apWeightC a q (m₁ * m₂ * m₃)) =
        ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, ∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), apWeightC a q (m₁ * m₂ * m₃) := by
      calc _ = ∑ m₂ ∈ S₂, ∑ m₁ ∈ _, ∑ m₃ ∈ S₃, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hSw]
    have hIn : ∀ m₂ m₃ : ℕ,
        (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), apWeightC a q (m₁ * m₂ * m₃)) =
        (∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₁ U₁ then w_const m₂ * w_const m₃ * α_b d * apWeightC a q (m₂ * m₃ * d * n) else 0) -
        (∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) := fun m₂ m₃ => by
      refine (h5ThreePrimes_buchstab_Icc_expand hz0z1 hy1_ge1 hL1_1 (fun m₁ => apWeightC a q (m₁ * m₂ * m₃))).trans
        (congrArg₂ Sub.sub ?_ ?_)
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · simp only [w_const, one_mul, α_b, show d * n * m₂ * m₃ = m₂ * m₃ * d * n by ring]
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · simp only [α_b, show d * p * n * m₂ * m₃ = d * 1 * p * (m₂ * m₃) * n by ring]
        · rfl
    simp_rw [hIn, Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hMainSplit (q₁ * q₂))).trans_le ?_
  have hTot := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      h5ThreePrimes_norm_sub_le_decouple_four
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₁ U₁ then w_const u * w_const v * α_b d * apWeightC a (q₁ * q₂) (u * v * d * n) else 0)
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n))
        (∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁,
          ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
            ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
              w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁))
        (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
              then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0)
  simp only [Finset.sum_add_distrib] at hTot
  linarith only [hTot, hDecBound, hOnePiece, hShortPieces, hV1bound,
    show C_dec * x / (Real.log x) ^ A + C_2 * x / (Real.log x) ^ A + 4 * C_2 * x / (Real.log x) ^ A + 2 * C_v * x / (Real.log x) ^ A =
      C_1 * x / (Real.log x) ^ A by dsimp [C_1]; ring]

end
end MaynardReduction.ThreePrimes
