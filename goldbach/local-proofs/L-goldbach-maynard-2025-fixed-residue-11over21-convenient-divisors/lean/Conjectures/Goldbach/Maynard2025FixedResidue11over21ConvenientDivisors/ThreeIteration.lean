import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeVterm
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicSift

/- A single compressed strict sieve bucket and the innermost iteration.
Finite decompositions adapted from ThreePrimes of Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
Here the prime and Buchstab leaves use unconditional interval estimates. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
private lemma tripleDivisor_unordered_le
    {a : ℤ} {ε A c₁ c₂ C_td x Q R N₁ N₂ N₃ M : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ} {α : ℕ → ℂ}
    (hN1lo : x ^ ε ≤ N₁) (hN1hi : N₁ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hN2lo : x ^ ε ≤ N₂) (hN2hi : N₂ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hN3lo : x ^ ε ≤ N₃) (hN3hi : N₃ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hProdLo : c₁ * x ≤ N₁ * N₂ * N₃ * M) (hProdHi : N₁ * N₂ * N₃ * M ≤ c₂ * x)
    (hL1 : ⌊N₁⌋₊ ≤ L₁) (hU1 : U₁ ≤ ⌊2 * N₁⌋₊)
    (hL2 : ⌊N₂⌋₊ ≤ L₂) (hU2 : U₂ ≤ ⌊2 * N₂⌋₊)
    (hL3 : ⌊N₃⌋₊ ≤ L₃) (hU3 : U₃ ≤ ⌊2 * N₃⌋₊)
    (hTD : ∀ (N₁' N₂' N₃' : ℝ) (L₁' U₁' L₂' U₂' L₃' U₃' : ℕ),
      x ^ ε ≤ N₃' → N₃' ≤ N₂' → N₂' ≤ N₁' → N₁' ≤ x ^ ((3 : ℝ) / 7 + ε) →
      c₁ * x ≤ N₁' * N₂' * N₃' * M → N₁' * N₂' * N₃' * M ≤ c₂ * x →
      ⌊N₁'⌋₊ ≤ L₁' → U₁' ≤ ⌊2 * N₁'⌋₊ → ⌊N₂'⌋₊ ≤ L₂' → U₂' ≤ ⌊2 * N₂'⌋₊ → ⌊N₃'⌋₊ ≤ L₃' → U₃' ≤ ⌊2 * N₃'⌋₊ →
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ‖tripleOpenDisc true a (q * r) x M (Finset.Icc L₁' U₁') (Finset.Icc L₂' U₂') (Finset.Icc L₃' U₃') α‖ ≤
        C_td * x / (Real.log x) ^ A) :
    ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
        ‖tripleOpenDisc true a (q * r) x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
      C_td * x / (Real.log x) ^ A := by
  have hSwap12 : ∀ (I₁ I₂ I₃ : Finset ℕ) (q : ℕ),
      tripleOpenDisc true a q x M I₁ I₂ I₃ α = tripleOpenDisc true a q x M I₂ I₁ I₃ α := fun I₁ I₂ I₃ q => by
    dsimp [tripleOpenDisc]; refine Finset.sum_congr rfl fun m _ => congrArg (α m * ·) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₃ _ => ?_
    rw [show m * n₁ * n₂ * n₃ = m * n₂ * n₁ * n₃ by ring]
  have hSwap23 : ∀ (I₁ I₂ I₃ : Finset ℕ) (q : ℕ),
      tripleOpenDisc true a q x M I₁ I₂ I₃ α = tripleOpenDisc true a q x M I₁ I₃ I₂ α := fun I₁ I₂ I₃ q => by
    dsimp [tripleOpenDisc]; refine Finset.sum_congr rfl fun m _ => congrArg (α m * ·) ?_
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [show m * n₁ * n₂ * n₃ = m * n₁ * n₃ * n₂ by ring]
  by_cases h12 : N₂ ≤ N₁
  · by_cases h23 : N₃ ≤ N₂
    · exact hTD N₁ N₂ N₃ L₁ U₁ L₂ U₂ L₃ U₃ hN3lo h23 h12 hN1hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3
    · have h32 : N₂ ≤ N₃ := le_of_not_ge h23
      by_cases h13 : N₃ ≤ N₁
      · simp_rw [hSwap23 (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃)]
        exact hTD N₁ N₃ N₂ L₁ U₁ L₃ U₃ L₂ U₂ hN2lo h32 h13 hN1hi
          (by linarith only [hProdLo, show N₁ * N₃ * N₂ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₁ * N₃ * N₂ * M = N₁ * N₂ * N₃ * M by ring]) hL1 hU1 hL3 hU3 hL2 hU2
      · have h31 : N₁ ≤ N₃ := le_of_not_ge h13
        have hSw : ∀ q, tripleOpenDisc true a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleOpenDisc true a q x M (Finset.Icc L₃ U₃) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α := fun q => by
          rw [hSwap23, hSwap12]
        simp_rw [hSw]
        exact hTD N₃ N₁ N₂ L₃ U₃ L₁ U₁ L₂ U₂ hN2lo h12 h31 hN3hi
          (by linarith only [hProdLo, show N₃ * N₁ * N₂ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₃ * N₁ * N₂ * M = N₁ * N₂ * N₃ * M by ring]) hL3 hU3 hL1 hU1 hL2 hU2
  · have h21 : N₁ ≤ N₂ := le_of_not_ge h12
    by_cases h13 : N₃ ≤ N₁
    · simp_rw [hSwap12 (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃)]
      exact hTD N₂ N₁ N₃ L₂ U₂ L₁ U₁ L₃ U₃ hN3lo h13 h21 hN2hi
        (by linarith only [hProdLo, show N₂ * N₁ * N₃ * M = N₁ * N₂ * N₃ * M by ring])
        (by linarith only [hProdHi, show N₂ * N₁ * N₃ * M = N₁ * N₂ * N₃ * M by ring]) hL2 hU2 hL1 hU1 hL3 hU3
    · have h31 : N₁ ≤ N₃ := le_of_not_ge h13
      by_cases h23 : N₃ ≤ N₂
      · have hSw : ∀ q, tripleOpenDisc true a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleOpenDisc true a q x M (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) (Finset.Icc L₁ U₁) α := fun q => by
          rw [hSwap12, hSwap23]
        simp_rw [hSw]
        exact hTD N₂ N₃ N₁ L₂ U₂ L₃ U₃ L₁ U₁ hN1lo h31 h23 hN2hi
          (by linarith only [hProdLo, show N₂ * N₃ * N₁ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₂ * N₃ * N₁ * M = N₁ * N₂ * N₃ * M by ring]) hL2 hU2 hL3 hU3 hL1 hU1
      · have h32 : N₂ ≤ N₃ := le_of_not_ge h23
        have hSw : ∀ q, tripleOpenDisc true a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α =
            tripleOpenDisc true a q x M (Finset.Icc L₃ U₃) (Finset.Icc L₂ U₂) (Finset.Icc L₁ U₁) α := fun q => by
          rw [hSwap12, hSwap23, hSwap12]
        simp_rw [hSw]
        exact hTD N₃ N₂ N₁ L₃ U₃ L₂ U₂ L₁ U₁ hN1lo h21 h32 hN3hi
          (by linarith only [hProdLo, show N₃ * N₂ * N₁ * M = N₁ * N₂ * N₃ * M by ring])
          (by linarith only [hProdHi, show N₃ * N₂ * N₁ * M = N₁ * N₂ * N₃ * M by ring]) hL3 hU3 hL2 hU2 hL1 hU1

/- With the strict edge from the outset we need neither a special
small-set debit at z0 nor a second dyadic bucket.  The three short
pieces have width ratio at most 125/64, strictly below two.
Compress the first two with a tight lower edge before the last
restricted convolution so that every product remains in our bucket. -/
set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_step4_le
    (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_4 : ℝ, 0 < C_4 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ A₃ B₃ J₁ J₂ J₃ : ℕ) (E₁ E₂ E₃ : ℝ),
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
        4 ≤ J₁ → 4 ≤ J₂ → 4 ≤ J₃ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / (A₁ : ℝ)) J₂ A₂ B₂ E₂ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ))) J₃ A₃ B₃ E₃ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                  ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₂ : ℂ) *
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₃ : ℂ) *
                    apWeightC a (q₁ * q₂) (d₁ * d₂ * d₃ * n₁ * n₂ * n₃)‖ ≤
          C_4 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_td, hCtdPos, hTD_app⟩ := hTD a ha ε₁ A 2 (c₁ / 2) c₂ hε1Pos (by linarith only [hε1Le]) hA (by norm_num) (by positivity) (by linarith only [hc1, hc12])
  refine ⟨C_td,hCtdPos,16,le_rfl,?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ A₃ B₃ J₁ J₂ J₃ E₁ E₂ E₃
    hx16 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hJ2 hJ3 hSP1 hSP2 hSP3
  have hxPos : 0 < x := by linarith only [hx16]
  have hx1 : 1 < x := by linarith only [hx16]
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  obtain ⟨hy3_100, hy3_16, _, _⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  have hy3nn : 0 ≤ y3Param x ε Q₁ Q₂ := (Real.rpow_nonneg hxPos.le _).trans hy3_100
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1_1 : 1 ≤ P₁ := hZ1ge1.trans hP1lo
  have hP2_1 : 1 ≤ P₂ := hZ1ge1.trans hP2lo
  have hP3_1 : 1 ≤ P₃ := hZ1ge1.trans hP3lo
  have hA1_1 : 1 ≤ A₁ := hSP1.1; have hA2_1 : 1 ≤ A₂ := hSP2.1; have hA3_1 : 1 ≤ A₃ := hSP3.1
  have hA123_1 : 1 ≤ A₁ * A₂ * A₃ := Nat.mul_pos (Nat.mul_pos hA1_1 hA2_1) hA3_1
  have hA123LeY3 : ((A₁ * A₂ * A₃ : ℕ) : ℝ) ≤ y3Param x ε Q₁ Q₂ := by
    have h1 : (A₃ : ℝ) ≤ y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)) := (Nat.cast_le.mpr hSP3.2.1).trans hSP3.2.2.1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (A₁ : ℝ) * (A₂ : ℝ))).mp h1
    push_cast; linarith only [h2]
  let M : ℝ := ((B₁ * B₂ * B₃ : ℕ) : ℝ) / 2
  let D : ℝ := ((A₁ * A₂ * A₃ : ℕ) : ℝ)
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast hA123_1
  have hMlo : D / 2 ≤ M := by
    have h : A₁ * A₂ * A₃ ≤ B₁ * B₂ * B₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul hSP1.2.1 hSP2.2.1) hSP3.2.1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le_two
  have hMhalf : 1 / 2 ≤ M := (div_le_div_of_nonneg_right hD zero_le_two).trans hMlo
  have hMhi : M < D := by
    have h1 : ∀ {Y' : ℝ} {J A B : ℕ} {E : ℝ}, 4 ≤ J → h5ThreePrimes_IsShortPiece Y' J A B E → (B : ℝ) ≤ (5 / 4 : ℝ) * (A : ℝ) := fun {Y' J A B E} hJ hSP => by
      have hJ4 : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      have h1J : (1 : ℝ) / (J : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hJ4
      nlinarith only [hSP.2.2.2.1, h1J, Nat.cast_nonneg (α := ℝ) A]
    have hR : ((B₁ * B₂ * B₃ : ℕ) : ℝ) ≤ (125 / 64 : ℝ) * ((A₁ * A₂ * A₃ : ℕ) : ℝ) := by
      push_cast
      calc (B₁ : ℝ) * (B₂ : ℝ) * (B₃ : ℝ)
          ≤ ((5 / 4 : ℝ) * (A₁ : ℝ) * ((5 / 4 : ℝ) * (A₂ : ℝ))) * ((5 / 4 : ℝ) * (A₃ : ℝ)) :=
            mul_le_mul (mul_le_mul (h1 hJ1 hSP1) (h1 hJ2 hSP2) (Nat.cast_nonneg B₂) (by positivity))
              (h1 hJ3 hSP3) (Nat.cast_nonneg B₃) (by positivity)
        _ = (125 / 64 : ℝ) * ((A₁ : ℝ) * (A₂ : ℝ) * (A₃ : ℝ)) := by ring
    dsimp [M,D]
    dsimp [D] at hD
    linarith only [hD,hR]
  let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
  let α_m : ℕ → ℂ := restrictedConv (Finset.Icc (A₁ * A₂) (B₁ * B₂)) (Finset.Icc A₃ B₃)
    (restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b) α_b
  let I₁' := Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)
  let I₂' := Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)
  let I₃' := Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)
  let N₁ : ℝ := P₁ / (A₁ : ℝ); let N₂ : ℝ := P₂ / (A₂ : ℝ); let N₃ : ℝ := P₃ / (A₃ : ℝ)
  have hSc1 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP1_1]) hA1_1 hL1 hU1
  have hSc2 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP2_1]) hA2_1 hL2 hU2
  have hSc3 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP3_1]) hA3_1 hL3 hU3
  have hDivαb : DivisorBounded 0 α_b := fun d _ => by
    dsimp [α_b]; rw [Complex.norm_real, Real.rpow_zero]; exact abs_buchstabAlpha_le_one _ _ d
  have hDivαm : DivisorBounded 2 α_m := by
    have h12 := divisorBounded_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := Finset.Icc A₂ B₂) le_rfl le_rfl
      (fun d hd => hA1_1.trans (Finset.mem_Icc.mp hd).1) (fun d hd => hA2_1.trans (Finset.mem_Icc.mp hd).1) hDivαb hDivαb
    rw [show (0 : ℝ) + 0 + 1 = 1 by norm_num] at h12
    have h123 := divisorBounded_restrictedConv (I₁ := Finset.Icc (A₁ * A₂) (B₁ * B₂)) (I₂ := Finset.Icc A₃ B₃) zero_le_one le_rfl
      (fun u hu => (show 1 ≤ A₁ * A₂ from Nat.mul_pos hA1_1 hA2_1).trans (Finset.mem_Icc.mp hu).1) (fun d hd => hA3_1.trans (Finset.mem_Icc.mp hd).1) h12 hDivαb
    simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using h123

  have hCollapseM : ∀ (f : ℕ → ℂ),
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
        α_b d₁ * α_b d₂ * α_b d₃ * f (d₁ * d₂ * d₃)) =
      ∑ m ∈ dyadicIoc M, α_m m * f m := fun f => by
    have hMem12 : ∀ d₁ ∈ Finset.Icc A₁ B₁, ∀ d₂ ∈ Finset.Icc A₂ B₂, d₁ * d₂ ∈ Finset.Icc (A₁ * A₂) (B₁ * B₂) := fun d₁ h1 d₂ h2 =>
      Finset.mem_Icc.mpr ⟨Nat.mul_le_mul (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1,
        Nat.mul_le_mul (Finset.mem_Icc.mp h1).2 (Finset.mem_Icc.mp h2).2⟩
    have hMem123 : ∀ u ∈ Finset.Icc (A₁ * A₂) (B₁ * B₂), ∀ d₃ ∈ Finset.Icc A₃ B₃,
        u * d₃ ∈ dyadicIoc M := fun u hu d₃ h3 => by
      have hlo : A₁ * A₂ * A₃ ≤ u * d₃ :=
        Nat.mul_le_mul (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp h3).1
      have hhi : u * d₃ ≤ B₁ * B₂ * B₃ :=
        Nat.mul_le_mul (Finset.mem_Icc.mp hu).2 (Finset.mem_Icc.mp h3).2
      apply Finset.mem_Ioc.mpr
      constructor
      · apply (Nat.floor_lt (by linarith only [hMhalf] : 0 ≤ M)).mpr
        exact hMhi.trans_le (Nat.cast_le.mpr hlo)
      · apply Nat.le_floor
        have hU : 2 * M = ((B₁ * B₂ * B₃ : ℕ) : ℝ) := by dsimp [M]; ring
        rw [hU]
        exact Nat.cast_le.mpr hhi
    have h12eq : (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
          α_b d₁ * α_b d₂ * α_b d₃ * f (d₁ * d₂ * d₃)) =
        ∑ u ∈ Finset.Icc (A₁ * A₂) (B₁ * B₂), ∑ d₃ ∈ Finset.Icc A₃ B₃,
          restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u * α_b d₃ * f (u * d₃) := by
      have h := sum_mul_eq_sum_restrictedConv (I₁ := Finset.Icc A₁ B₁) (I₂ := Finset.Icc A₂ B₂)
        (J := Finset.Icc (A₁ * A₂) (B₁ * B₂)) (f₁ := α_b) (f₂ := α_b)
        (w := fun u => ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f (u * d₃)) hMem12
      calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, α_b d₁ * α_b d₂ *
                ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f ((d₁ * d₂) * d₃) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ Finset.Icc (A₁ * A₂) (B₁ * B₂), restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b u *
              ∑ d₃ ∈ Finset.Icc A₃ B₃, α_b d₃ * f (u * d₃) := h
        _ = _ := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h12eq]
    exact sum_mul_eq_sum_restrictedConv (I₁ := Finset.Icc (A₁ * A₂) (B₁ * B₂))
      (I₂ := Finset.Icc A₃ B₃) (J := dyadicIoc M)
      (f₁ := restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_b α_b)
      (f₂ := α_b) (w := f) hMem123
  have hColQ : ∀ q : ℕ,
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
        ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
          ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)),
            (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
            (buchstabAlpha (z0Param x) (z1Param x ε) d₂ : ℂ) *
            (buchstabAlpha (z0Param x) (z1Param x ε) d₃ : ℂ) *
            apWeightC a q (d₁ * d₂ * d₃ * n₁ * n₂ * n₃)) =
      ∑ m ∈ dyadicIoc M, α_m m *
        ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
          ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃) := fun q => by
    have h1 := hCollapseM (fun m => ∑ n₁ ∈ I₁'.filter (IsRoughGt (z0Param x)), ∑ n₂ ∈ I₂'.filter (IsRoughGt (z0Param x)),
      ∑ n₃ ∈ I₃'.filter (IsRoughGt (z0Param x)), apWeightC a q (m * n₁ * n₂ * n₃))
    rw [← h1]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₃ _ => ?_
    simp_rw [Finset.mul_sum]; rfl
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hColQ (q₁ * q₂))).trans_le ?_
  change (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖tripleOpenDisc true a (q₁ * q₂) x M I₁' I₂' I₃' α_m‖) ≤ C_td * x / (Real.log x) ^ A
  obtain ⟨hC1, hC2, hC3⟩ := maynardModuliRegion_tripleDivisor_bounds hx16 hε hReg
  have hNiBounds : ∀ {P : ℝ} {A' : ℕ}, z1Param x ε ≤ P → P ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) →
      1 ≤ A' → (A' : ℝ) ≤ y3Param x ε Q₁ Q₂ →
      x ^ ε₁ ≤ P / (A' : ℝ) ∧ P / (A' : ℝ) ≤ x ^ ((3 : ℝ) / 7 + ε₁) := fun {P A'} hPlo hPhi hA1 hAle => by
    have hApos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA1
    have hAge1 : (1 : ℝ) ≤ (A' : ℝ) := by exact_mod_cast hA1
    constructor
    · calc x ^ ε₁ ≤ x ^ ((1 : ℝ) / 7 + 5 * ε₁ - ((1 : ℝ) / 16 - (337 : ℝ) / 16 * ε₁)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos, hε1Le])
        _ = x ^ ((1 : ℝ) / 7 + 5 * ε₁) / x ^ ((1 : ℝ) / 16 - (337 : ℝ) / 16 * ε₁) := Real.rpow_sub hxPos _ _
        _ ≤ P / (A' : ℝ) := div_le_div₀ (by linarith only [hZ1ge1, hPlo]) hPlo hApos (hAle.trans hy3_16)
    · exact (div_le_self (by linarith only [hZ1ge1, hPlo]) hAge1).trans
        (hPhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
  have hN1b := hNiBounds hP1lo hP1hi hA1_1 ((Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1)
  have hN2b := hNiBounds hP2lo hP2hi hA2_1 (by
    have : (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ / (A₁ : ℝ) := (Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1
    exact this.trans (div_le_self hy3nn (by exact_mod_cast hA1_1)))
  have hN3b := hNiBounds hP3lo hP3hi hA3_1 (by
    have : (A₃ : ℝ) ≤ y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)) := (Nat.cast_le.mpr hSP3.2.1).trans hSP3.2.2.1
    have h12 : (1 : ℝ) ≤ (A₁ : ℝ) * (A₂ : ℝ) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA1_1) (by exact_mod_cast hA2_1)
    exact this.trans (div_le_self hy3nn h12))
  have hSw : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖tripleOpenDisc true a (q₁ * q₂) x M I₁' I₂' I₃' α_m‖) =
      ∑ q ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc Q₁).filter (fun r => Nat.Coprime r a.natAbs),
          ‖tripleOpenDisc true a (q * r) x M I₁' I₂' I₃' α_m‖ := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
  rw [hSw]
  have hProdM : N₁ * N₂ * N₃ * D = P₁ * P₂ * P₃ := by
    dsimp [D, N₁, N₂, N₃]; push_cast
    have hA1ne : (A₁ : ℝ) ≠ 0 := by positivity
    have hA2ne : (A₂ : ℝ) ≠ 0 := by positivity
    have hA3ne : (A₃ : ℝ) ≠ 0 := by positivity
    field_simp [hA1ne, hA2ne, hA3ne]
  have hProdLoM : (c₁ / 2) * x ≤ N₁ * N₂ * N₃ * M := by
    have h1 : N₁ * N₂ * N₃ * (D / 2) ≤ N₁ * N₂ * N₃ * M := mul_le_mul_of_nonneg_left hMlo (by positivity)
    rw [← mul_div_assoc,hProdM] at h1
    linarith only [h1,hProdLo]
  have hProdHiM : N₁ * N₂ * N₃ * M ≤ c₂ * x := by
    apply (mul_le_mul_of_nonneg_left hMhi.le (by positivity : 0 ≤ N₁ * N₂ * N₃)).trans
    rw [hProdM]
    exact hProdHi
  have hMlt : M < x ^ (1 - 20 * ε₁) / (Q₂ * Q₁) ^ ((15 : ℝ) / 8) := by
    rw [mul_comm Q₂ Q₁]
    exact hMhi.trans_le (hA123LeY3.trans (y3Param_bounds_of_region hε hx16 hReg hQlo).2.2.1)
  exact tripleDivisor_unordered_le (c₁ := c₁ / 2) (c₂ := c₂)
    hN1b.1 hN1b.2 hN2b.1 hN2b.2 hN3b.1 hN3b.2
    hProdLoM hProdHiM hSc1.1.le hSc1.2 hSc2.1.le hSc2.2 hSc3.1.le hSc3.2
    (fun N₁' N₂' N₃' L₁' U₁' L₂' U₂' L₃' U₃' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      hTD_app x Q₂ Q₁ N₁' N₂' N₃' M hx16 (by linarith only [hQ2]) (by linarith only [hQ1])
        (by rw [mul_comm]; exact hQlo) hC1 hC2 hC3 h1 h2 h3 h4 hMhalf h5 h6 hMlt
        α_m hDivαm L₁' U₁' L₂' U₂' L₃' U₃' h7 h8 h9 h10 h11 h12)

set_option maxHeartbeats 3000000 in
lemma sum_bilinear_eq_two_dyadic {M₁ M₂ : ℝ} {S₁ S₂ : Finset ℕ} {f₁ f₂ w : ℕ → ℂ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hS1 : S₁ ⊆ dyadicIoc M₁) (hS2 : S₂ ⊆ dyadicIoc M₂) :
    (∑ u ∈ S₁, ∑ v ∈ S₂, f₁ u * f₂ v * w (u * v)) =
      (∑ m ∈ Finset.Icc (⌊M₁ * M₂⌋₊ + 1) ⌊2 * (M₁ * M₂)⌋₊, restrictedConv S₁ S₂ f₁ f₂ m * w m) +
      (∑ m ∈ Finset.Icc (⌊2 * (M₁ * M₂)⌋₊ + 1) ⌊2 * (2 * (M₁ * M₂))⌋₊, restrictedConv S₁ S₂ f₁ f₂ m * w m) := by
  have hMem : ∀ u ∈ S₁, ∀ v ∈ S₂, u * v ∈ Finset.Ioc ⌊M₁ * M₂⌋₊ ⌊(2 : ℝ) ^ (2 : ℕ) * (M₁ * M₂)⌋₊ := fun u hu v hv => by
    have := restrictedConv_mem_Ioc hM1 hM2 hS1 hS2 hu hv
    simpa only [show (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num] using this
  rw [sum_mul_eq_sum_restrictedConv hMem,
    Ioc_pow2_eq_biUnion_dyadicIoc (mul_nonneg hM1 hM2) 2,
    Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (mul_nonneg hM1 hM2) 2)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
  have hIoc : ∀ S : ℝ, dyadicIoc S = Finset.Icc (⌊S⌋₊ + 1) ⌊2 * S⌋₊ := fun S => by
    ext m; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc (M₁ * M₂), hIoc (2 * (M₁ * M₂))]

set_option maxHeartbeats 3000000 in
lemma divisorBounded_decoupled_factor {z₂ z₁ : ℝ} {A B L' U' : ℕ} (hA1 : 1 ≤ A) (hL'1 : 1 ≤ L') :
    DivisorBounded 1 (restrictedConv (Finset.Icc A B) ((Finset.Icc L' U').filter (IsRoughGt z₂))
      (fun d => (buchstabAlpha z₂ z₁ d : ℂ)) (fun _ => 1)) := by
  have h0a : DivisorBounded 0 (fun d => (buchstabAlpha z₂ z₁ d : ℂ)) := fun d _ => by
    rw [Complex.norm_real, Real.rpow_zero]; exact abs_buchstabAlpha_le_one z₂ z₁ d
  have h0b : DivisorBounded 0 (fun _ => (1 : ℂ)) := fun _ _ => by rw [norm_one, Real.rpow_zero]
  have h := divisorBounded_restrictedConv (I₁ := Finset.Icc A B) (I₂ := (Finset.Icc L' U').filter (IsRoughGt z₂)) le_rfl le_rfl
    (fun d hd => hA1.trans (Finset.mem_Icc.mp hd).1)
    (fun n hn => hL'1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1) h0a h0b
  simpa only [show (0 : ℝ) + 0 + 1 = 1 by norm_num] using h

set_option maxHeartbeats 3000000 in
lemma sum_q1q2_norm_add_le {a : ℤ} {Q₁ Q₂ : ℝ} (f g : ℕ → ℕ → ℂ) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), ‖f q₁ q₂ + g q₁ q₂‖) ≤
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), ‖f q₁ q₂‖) +
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), ‖g q₁ q₂‖) := by
  calc _ ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (‖f q₁ q₂‖ + ‖g q₁ q₂‖) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_norm_sub_le_decouple_four (x y₁ y₂ v : ℂ) :
    ‖x - v‖ ≤ ‖x - (y₁ + y₂)‖ + ‖y₁‖ + ‖y₂‖ + ‖v‖ := by
  have h1 := norm_sub_le x v
  have h2 := norm_le_norm_sub_add x (y₁ + y₂)
  have h3 := norm_add_le y₁ y₂
  linarith only [h1, h2, h3]

set_option maxHeartbeats 3000000 in
private lemma threePrimes_step3_v3_le
    {a : ℤ} {ε A c₁ c₂ C_v x Q₁ Q₂ P₁ P₂ P₃ E₁ E₂ : ℝ} {C_SW : ℝ → ℝ}
    {L₃ U₃ A₁ B₁ A₂ B₂ J₁ J₂ : ℕ}
    {S₁' S₂' : Finset ℕ} {γ_m : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hε1Pos : 0 < internalEps ε) (hCvPos : 0 < C_v)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hy3_16 : y3Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (337 : ℝ) / 16 * internalEps ε))
    (hy3nn : 0 ≤ y3Param x ε Q₁ Q₂)
    (hP1_1 : 1 ≤ P₁) (hP2_1 : 1 ≤ P₂) (hP3_1 : 1 ≤ P₃)
    (hP3lo : z1Param x ε ≤ P₃) (hP3hi : P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε))
    (hProdLo : c₁ * x ≤ P₁ * P₂ * P₃) (hProdHi : P₁ * P₂ * P₃ ≤ c₂ * x)
    (hL3 : ⌊P₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * P₃⌋₊)
    (hA1_1 : 1 ≤ A₁) (hA2_1 : 1 ≤ A₂)
    (hSP1 : h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁)
    (hSP2 : h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / (A₁ : ℝ)) J₂ A₂ B₂ E₂)
    (hy3_ge1 : 1 ≤ y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)))
    (hy3_le : y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ)) ≤ y3Param x ε Q₁ Q₂)
    (hN12_13 : x ^ ((1 : ℝ) / 3) ≤ (P₁ / (A₁ : ℝ)) * (P₂ / (A₂ : ℝ)))
    (hSubS1 : S₁' ⊆ dyadicIoc (P₁ / (A₁ : ℝ))) (hSubS2 : S₂' ⊆ dyadicIoc (P₂ / (A₂ : ℝ)))
    (hGammaDef : γ_m = restrictedConv S₁' S₂' (fun _ => 1) (fun _ => 1))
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
    (hSWconv_pkg : ∀ (z₁ E₁' E₂' E_sc : ℝ) (A₁' B₁' A₂' B₂' : ℕ),
      1 ≤ E₁' → 1 ≤ E₂' → E₁' ≤ 2 * x → E₂' ≤ 2 * x →
      E₁' * E₂' ≤ E_sc → E_sc ≤ 2 * (E₁' * E₂') →
      ⌊E₁'⌋₊ < A₁' → B₁' ≤ ⌊2 * E₁'⌋₊ → ⌊E₂'⌋₊ < A₂' → B₂' ≤ ⌊2 * E₂'⌋₊ →
      let α_r : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
      DivisorBounded 3 (restrictedConv (Finset.Icc A₁' B₁') (Finset.Icc A₂' B₂') α_r α_r) ∧
      RoughSupported (z0Param x) (restrictedConv (Finset.Icc A₁' B₁') (Finset.Icc A₂' B₂') α_r α_r) ∧
      (x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW E_sc (restrictedConv (Finset.Icc A₁' B₁') (Finset.Icc A₂' B₂') α_r α_r)))
    (hVterm : ∀ (E_sc M_sc P_k y_k : ℝ) (L_E U_E L_M U_M L_k U_k : ℕ) (β γ : ℕ → ℂ),
      MaynardModuliRegion x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 3) ≤ M_sc →
      z1Param x ε ≤ P_k → P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
      1 ≤ y_k → y_k ≤ y3Param x ε Q₁ Q₂ → y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k →
      (c₁ / 4) * x ≤ E_sc * M_sc * P_k → E_sc * M_sc * P_k ≤ (4 * c₂) * x →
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
    let y₃ : ℝ := y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ))
    let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then α_b d₁ * α_b d₂ * α_b d * apWeightC a (q₁ * q₂) (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0‖ ≤
      4 * C_v * x / (Real.log x) ^ A := by
  intro y₃ α_b
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hA1pos : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast hA1_1
  have hA2pos : (0 : ℝ) < (A₂ : ℝ) := by exact_mod_cast hA2_1
  let N₁ : ℝ := P₁ / (A₁ : ℝ); let N₂ : ℝ := P₂ / (A₂ : ℝ)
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
  have hCall2M : ∀ (E_sc : ℝ) (L_E U_E : ℕ) (β : ℕ → ℂ),
      (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
      ((A₁ : ℝ) * (A₂ : ℝ)) / 4 ≤ E_sc → E_sc ≤ 2 * ((A₁ : ℝ) * (A₂ : ℝ)) →
      ⌊E_sc⌋₊ < L_E → U_E ≤ ⌊2 * E_sc⌋₊ →
      DivisorBounded 3 β → RoughSupported (z0Param x) β →
      (x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β) →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc L_E U_E, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then β e * α_b d * apWeightC a (q₁ * q₂) (d * e * p * (n₁ * n₂) * n) else 0‖) ≤
      2 * C_v * x / (Real.log x) ^ A := by
    intro E_sc L_E U_E β hEsc hEle2y3 hEloA hEhiA hLE hUE hDivβ hRoughβ hSWβ
    have hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y₃ := by
      dsimp [y₃]; rw [mul_div_assoc']
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEloA hy3nn) (mul_pos hA1pos hA2pos).le).trans_eq'
        (by field_simp [hA1pos.ne', hA2pos.ne'])
    have hEq2M : ∀ q : ℕ,
        (∑ e ∈ Finset.Icc L_E U_E, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then β e * α_b d * apWeightC a q (d * e * p * (n₁ * n₂) * n) else 0) =
        (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc (⌊N₁ * N₂⌋₊ + 1) ⌊2 * (N₁ * N₂)⌋₊,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then β e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) +
        (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc (⌊2 * (N₁ * N₂)⌋₊ + 1) ⌊2 * (2 * (N₁ * N₂))⌋₊,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then β e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) := fun q => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 := sum_bilinear_eq_two_dyadic (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ))
        (w := fun m => ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
            if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
            then β e * α_b d * apWeightC a q (d * e * p * m * n) else 0)
        (by positivity) (by positivity) hSubS1 hSubS2
      simp only [one_mul, ← hGammaDef] at h1
      rw [h1]; congr 1 <;>
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
    have hCallM : ∀ M_sc : ℝ, N₁ * N₂ ≤ M_sc → M_sc ≤ 2 * (N₁ * N₂) →
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                  if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                  then β e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖) ≤
        C_v * x / (Real.log x) ^ A := fun M_sc hMlo hMhi => by
      have hEMlo : (c₁ / 4) * x ≤ E_sc * M_sc * P₃ := by
        have h1 : (((A₁ : ℝ) * (A₂ : ℝ)) / 4) * (N₁ * N₂) * P₃ ≤ E_sc * M_sc * P₃ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hEloA hMlo (by positivity) (by rcases hEsc with rfl | h <;> linarith)) (by linarith only [hP3_1])
        have hEq : (((A₁ : ℝ) * (A₂ : ℝ)) / 4) * (N₁ * N₂) * P₃ = (P₁ * P₂ * P₃) / 4 := by
          dsimp [N₁, N₂]; field_simp [hA1pos.ne', hA2pos.ne']
        linarith only [h1, hEq, hProdLo]
      have hEMhi : E_sc * M_sc * P₃ ≤ 4 * c₂ * x := by
        have hN12nn : 0 ≤ N₁ * N₂ := mul_nonneg (div_nonneg (by linarith only [hP1_1]) hA1pos.le) (div_nonneg (by linarith only [hP2_1]) hA2pos.le)
        have h1 : E_sc * M_sc * P₃ ≤ (2 * ((A₁ : ℝ) * (A₂ : ℝ))) * (2 * (N₁ * N₂)) * P₃ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hEhiA hMhi (hN12nn.trans hMlo) (by positivity)) (by linarith only [hP3_1])
        have hEq : (2 * ((A₁ : ℝ) * (A₂ : ℝ))) * (2 * (N₁ * N₂)) * P₃ = 4 * (P₁ * P₂ * P₃) := by
          dsimp [N₁, N₂]; field_simp [hA1pos.ne', hA2pos.ne']; ring
        linarith only [h1, hEq, hProdHi]
      exact hVterm E_sc M_sc P₃ y₃ L_E U_E (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L₃ U₃ β γ_m
        hReg hQlo hEsc hEle2y3 (hN12_13.trans hMlo) hP3lo hP3hi hy3_ge1 hy3_le hEykLo hEMlo hEMhi
        hLE hUE (Nat.lt_succ_self _) le_rfl hL3 hU3 hDivβ hDivγ hRoughβ hSWβ
        (fun z₁ D P' h1 h2 h3 => (hSWα_pkg z₁).2.2 D P' h1 h2 h3)
        (fun L_p U_p P h1 h2 h3 => (hSWp_pkg L_p U_p).2.2 P h1 h2 h3)
        (fun D P' h1 h2 h3 => hSWone_pkg.2.2.2 D P' h1 h2 h3)
    simp_rw [hEq2M]
    have hTri := sum_q1q2_norm_add_le (a := a) (Q₁ := Q₁) (Q₂ := Q₂)
      (fun q₁ q₂ => ∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc (⌊N₁ * N₂⌋₊ + 1) ⌊2 * (N₁ * N₂)⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
            if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
            then β e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
      (fun q₁ q₂ => ∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc (⌊2 * (N₁ * N₂)⌋₊ + 1) ⌊2 * (2 * (N₁ * N₂))⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
            if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
            then β e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
    have h1 := hCallM (N₁ * N₂) le_rfl (by linarith only [show (0 : ℝ) ≤ N₁ * N₂ by positivity])
    have h2 := hCallM (2 * (N₁ * N₂)) (by linarith only [show (0 : ℝ) ≤ N₁ * N₂ by positivity]) le_rfl
    linarith only [hTri, h1, h2, show C_v * x / (Real.log x) ^ A + C_v * x / (Real.log x) ^ A = 2 * C_v * x / (Real.log x) ^ A by ring]
  have hA12leY3 : (A₁ : ℝ) * (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ := by
    have := (le_div_iff₀ hA1pos).mp ((Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1); linarith only [this]
  rcases hSP1.2.2.2.2.1 with hE1half | hE1_1
  · have hA1eq : A₁ = 1 := by
      have h1 := hSP1.2.2.2.2.2.2.2.1; have h2 := hSP1.2.2.2.2.2.2.2.2; have h3 := hSP1.2.1
      rw [hE1half, Nat.floor_eq_zero.mpr (by norm_num)] at h1
      rw [hE1half, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one] at h2; omega
    have hB1eq : B₁ = 1 := by
      have h2 := hSP1.2.2.2.2.2.2.2.2; have h3 := hSP1.2.1
      rw [hE1half, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one] at h2; omega
    have hDrop1 : ∀ q : ℕ,
        (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) =
        ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then α_r d₂ * α_b d * apWeightC a q (d * d₂ * p * (n₁ * n₂) * n) else 0 := fun q => by
      rw [hA1eq, hB1eq, Finset.Icc_self, Finset.sum_singleton]
      have hα1 : α_b 1 = 1 := by dsimp [α_b, buchstabAlpha]; simp
      refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          simp only [hα1, one_mul, hAlphaEq d₂]
    simp_rw [hDrop1]
    have hCall := hCall2M E₂ A₂ B₂ α_r hSP2.2.2.2.2.1
      (hSP2.2.2.2.2.2.2.1.trans (by rw [hA1eq] at hA12leY3; push_cast at hA12leY3; linarith only [hA12leY3, hy3nn]))
      (by rw [hA1eq]; push_cast; linarith only [hSP2.2.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) A₂])
      (by rw [hA1eq]; push_cast; linarith only [hSP2.2.2.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) A₂])
      hSP2.2.2.2.2.2.2.2.1 hSP2.2.2.2.2.2.2.2.2
      (hSWα_pkg (z1Param x ε)).1 (hSWα_pkg (z1Param x ε)).2.1
      (fun h1 h2 h3 => by
        have hEq : α_r = fun d => if RoughWindows.IsRoughGe (0 : ℝ) d then α_r d else 0 := by
          funext d; have h0 : RoughWindows.IsRoughGe (0 : ℝ) d := fun p _ _ => Nat.cast_nonneg p; simp [h0]
        rw [hEq]; exact (hSWα_pkg (z1Param x ε)).2.2 E₂ 0 h1 h2 h3)
    exact hCall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCvPos]) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
  · rcases hSP2.2.2.2.2.1 with hE2half | hE2_1
    · have hA2eq : A₂ = 1 := by
        have h1 := hSP2.2.2.2.2.2.2.2.1; have h2 := hSP2.2.2.2.2.2.2.2.2; have h3 := hSP2.2.1
        rw [hE2half, Nat.floor_eq_zero.mpr (by norm_num)] at h1
        rw [hE2half, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one] at h2; omega
      have hB2eq : B₂ = 1 := by
        have h2 := hSP2.2.2.2.2.2.2.2.2; have h3 := hSP2.2.1
        rw [hE2half, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one] at h2; omega
      have hDrop2 : ∀ q : ℕ,
          (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) =
          ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then α_r d₁ * α_b d * apWeightC a q (d * d₁ * p * (n₁ * n₂) * n) else 0 := fun q => by
        have hα1 : α_b 1 = 1 := by dsimp [α_b, buchstabAlpha]; simp
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [hA2eq, hB2eq, Finset.Icc_self, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp only [hα1, mul_one, hAlphaEq d₁]
      simp_rw [hDrop2]
      have hCall := hCall2M E₁ A₁ B₁ α_r (Or.inr hE1_1)
        (hSP1.2.2.2.2.2.2.1.trans (by rw [hA2eq] at hA12leY3; push_cast at hA12leY3; linarith only [hA12leY3, hy3nn]))
        (by rw [hA2eq]; push_cast; linarith only [hSP1.2.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) A₁])
        (by rw [hA2eq]; push_cast; linarith only [hSP1.2.2.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) A₁])
        hSP1.2.2.2.2.2.2.2.1 hSP1.2.2.2.2.2.2.2.2
        (hSWα_pkg (z1Param x ε)).1 (hSWα_pkg (z1Param x ε)).2.1
        (fun h1 h2 h3 => by
          have hEq : α_r = fun d => if RoughWindows.IsRoughGe (0 : ℝ) d then α_r d else 0 := by
            funext d; have h0 : RoughWindows.IsRoughGe (0 : ℝ) d := fun p _ _ => Nat.cast_nonneg p; simp [h0]
          rw [hEq]; exact (hSWα_pkg (z1Param x ε)).2.2 E₁ 0 h1 h2 h3)
      exact hCall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCvPos]) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
    · let β_12 : ℕ → ℂ := restrictedConv (Finset.Icc A₁ B₁) (Finset.Icc A₂ B₂) α_r α_r
      have hSubE1 : Finset.Icc A₁ B₁ ⊆ dyadicIoc E₁ := fun d hd =>
        Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hSP1.2.2.2.2.2.2.2.1 (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans hSP1.2.2.2.2.2.2.2.2⟩
      have hSubE2 : Finset.Icc A₂ B₂ ⊆ dyadicIoc E₂ := fun d hd =>
        Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hSP2.2.2.2.2.2.2.2.1 (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans hSP2.2.2.2.2.2.2.2.2⟩
      have hEq2E : ∀ q : ℕ,
          (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) =
          (∑ e ∈ Finset.Icc (⌊E₁ * E₂⌋₊ + 1) ⌊2 * (E₁ * E₂)⌋₊, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then β_12 e * α_b d * apWeightC a q (d * e * p * (n₁ * n₂) * n) else 0) +
          (∑ e ∈ Finset.Icc (⌊2 * (E₁ * E₂)⌋₊ + 1) ⌊2 * (2 * (E₁ * E₂))⌋₊, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then β_12 e * α_b d * apWeightC a q (d * e * p * (n₁ * n₂) * n) else 0) := fun q => by
        have h1 := sum_bilinear_eq_two_dyadic (f₁ := α_r) (f₂ := α_r)
          (w := fun e => ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then α_b d * apWeightC a q (d * e * p * (n₁ * n₂) * n) else 0)
          (by linarith only [hE1_1]) (by linarith only [hE2_1]) hSubE1 hSubE2
        have hLhsEq : (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
              ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                  if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                  then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) =
            ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, α_r d₁ * α_r d₂ *
              ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
                ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                  ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                    if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                    then α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0 := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          simp_rw [Finset.mul_sum, hAlphaEq d₁, hAlphaEq d₂]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
        rw [hLhsEq, h1]; congr 1 <;>
        · refine Finset.sum_congr rfl fun e _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
      have hE1_2x : E₁ ≤ 2 * x := hSP1.2.2.2.2.2.2.1.trans ((Nat.cast_le.mpr hSP1.2.1).trans hSP1.2.2.1 |>.trans
        (hy3_16.trans (((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)).trans (by linarith only [hx16]))))
      have hE2_2x : E₂ ≤ 2 * x := hSP2.2.2.2.2.2.2.1.trans (by
        have h1 : (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ := ((Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1).trans (div_le_self hy3nn (by exact_mod_cast hA1_1))
        exact h1.trans (hy3_16.trans (((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)).trans (by linarith only [hx16]))))
      have hE12lo : ((A₁ : ℝ) * (A₂ : ℝ)) / 4 ≤ E₁ * E₂ := by
        have := mul_le_mul hSP1.2.2.2.2.2.1 hSP2.2.2.2.2.2.1 (by positivity) (by linarith only [hE1_1])
        linarith only [this, show ((A₁ : ℝ) / 2) * ((A₂ : ℝ) / 2) = ((A₁ : ℝ) * (A₂ : ℝ)) / 4 by ring]
      have hE12hi : E₁ * E₂ ≤ (A₁ : ℝ) * (A₂ : ℝ) :=
        mul_le_mul hSP1.2.2.2.2.2.2.1 hSP2.2.2.2.2.2.2.1 (by linarith only [hE2_1]) (Nat.cast_nonneg (α := ℝ) A₁)
      have hCallE : ∀ E_sc : ℝ, E₁ * E₂ ≤ E_sc → E_sc ≤ 2 * (E₁ * E₂) →
          (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ e ∈ Finset.Icc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
                ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                  ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                    if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                    then β_12 e * α_b d * apWeightC a (q₁ * q₂) (d * e * p * (n₁ * n₂) * n) else 0‖) ≤
          2 * C_v * x / (Real.log x) ^ A := fun E_sc hElo hEhi => by
        have hConv := hSWconv_pkg (z1Param x ε) E₁ E₂ E_sc A₁ B₁ A₂ B₂ hE1_1 hE2_1 hE1_2x hE2_2x hElo hEhi
          hSP1.2.2.2.2.2.2.2.1 hSP1.2.2.2.2.2.2.2.2 hSP2.2.2.2.2.2.2.2.1 hSP2.2.2.2.2.2.2.2.2
        exact hCall2M E_sc (⌊E_sc⌋₊ + 1) ⌊2 * E_sc⌋₊ β_12
          (Or.inr ((one_le_mul_of_one_le_of_one_le hE1_1 hE2_1).trans hElo))
          (hEhi.trans (by linarith only [hE12hi, hA12leY3]))
          (hE12lo.trans hElo) (hEhi.trans (by linarith only [hE12hi]))
          (Nat.lt_succ_self _) le_rfl hConv.1 hConv.2.1 hConv.2.2
      simp_rw [hEq2E]
      have hTri := sum_q1q2_norm_add_le (a := a) (Q₁ := Q₁) (Q₂ := Q₂)
        (fun q₁ q₂ => ∑ e ∈ Finset.Icc (⌊E₁ * E₂⌋₊ + 1) ⌊2 * (E₁ * E₂)⌋₊, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then β_12 e * α_b d * apWeightC a (q₁ * q₂) (d * e * p * (n₁ * n₂) * n) else 0)
        (fun q₁ q₂ => ∑ e ∈ Finset.Icc (⌊2 * (E₁ * E₂)⌋₊ + 1) ⌊2 * (2 * (E₁ * E₂))⌋₊, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then β_12 e * α_b d * apWeightC a (q₁ * q₂) (d * e * p * (n₁ * n₂) * n) else 0)
      have h1 := hCallE (E₁ * E₂) le_rfl (by linarith only [one_le_mul_of_one_le_of_one_le hE1_1 hE2_1])
      have h2 := hCallE (2 * (E₁ * E₂)) (by linarith only [one_le_mul_of_one_le_of_one_le hE1_1 hE2_1]) le_rfl
      linarith only [hTri, h1, h2, show 2 * C_v * x / (Real.log x) ^ A + 2 * C_v * x / (Real.log x) ^ A = 4 * C_v * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 3000000 in
lemma threePrimes_step3_le (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp) (hTD : TripleDispersion.PropTripleBy true)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_3 : ℝ, 0 < C_3 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ J₁ J₂ : ℕ) (E₁ E₂ : ℝ),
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
        4 ≤ J₁ → 4 ≤ J₂ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂) J₁ A₁ B₁ E₁ →
        h5ThreePrimes_IsShortPiece (y3Param x ε Q₁ Q₂ / (A₁ : ℝ)) J₂ A₂ B₂ E₂ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                ∑ n₂ ∈ (Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)).filter (IsRoughGt (z0Param x)),
                  ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)),
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₁ : ℂ) *
                    (buchstabAlpha (z0Param x) (z1Param x ε) d₂ : ℂ) *
                    apWeightC a (q₁ * q₂) (d₁ * d₂ * n₁ * n₂ * m₃)‖ ≤
          C_3 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW, hCSWpos, x_sw, hxSW16, hSWpkg⟩ := h5ThreePrimes_threePrimes_sw_package
  let E_dec3 : ℕ := h5ThreePrimes_smallSetsExp 2 3 A + 2
  let A_4 : ℝ := A + (E_dec3 : ℝ) + 1
  have hA4pos : 0 < A_4 := by dsimp [A_4]; positivity
  obtain ⟨C_v, hCvPos, x_v, hxV16, hVterm⟩ :=
    h5ThreePrimes_threePrimes_vterm_le hFouvry hSmallDiv ha hε hA (by positivity : 0 < c₁ / 4) (by linarith only [hc1, hc12] : c₁ / 4 ≤ 4 * c₂) hCSWpos
  obtain ⟨C_dec, hCdecPos, x_dec, hxDec16, hDec⟩ := h5ThreePrimes_threePrimes_decouple_d_le (a := a) (A := A) (c₂ := c₂) hA (by linarith only [hc1, hc12])
  obtain ⟨C_4, hC4Pos, x_4, hx4_16, hStep4⟩ := h5ThreePrimes_threePrimes_step4_le hTD ha hε hA4pos hc1 hc12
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
  let x₀ : ℝ := max (max x_sw x_v) (max (max x_dec x_4) x_ev)
  let C_3 : ℝ := 4 * C_v + C_dec + 5 * C_4
  refine ⟨C_3, by positivity, x₀, ((hxSW16.trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ J₁ J₂ E₁ E₂
    hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hJ2 hSP1 hSP2
  have hxSW : x_sw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx0
  have hxV : x_v ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx0
  have hxDec : x_dec ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx4 : x_4 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx16 : 16 ≤ x := hxSW16.trans hxSW
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨hz0z1, hc1Exp⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  obtain ⟨hSWα_pkg, hSWp_pkg, hSWone_pkg, hSWconv_pkg⟩ := hSWpkg x hxSW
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
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3_1; omega
  have hA1_1 : 1 ≤ A₁ := hSP1.1; have hA2_1 : 1 ≤ A₂ := hSP2.1
  have hA1pos : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast hA1_1
  have hA2pos : (0 : ℝ) < (A₂ : ℝ) := by exact_mod_cast hA2_1
  let y₃ : ℝ := y3Param x ε Q₁ Q₂ / ((A₁ : ℝ) * (A₂ : ℝ))
  have hy3_ge1 : 1 ≤ y₃ := by
    have hA2le : (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ / (A₁ : ℝ) := (Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1
    dsimp [y₃]; rw [one_le_div (mul_pos hA1pos hA2pos)]
    have := (le_div_iff₀ hA1pos).mp hA2le; linarith only [this]
  have hy3_le : y₃ ≤ y3Param x ε Q₁ Q₂ :=
    div_le_self hy3nn (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA1_1) (by exact_mod_cast hA2_1))
  let I₁' := Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)
  let I₂' := Finset.Icc ((L₂ - 1) / A₂ + 1) (U₂ / A₂)
  let N₁ : ℝ := P₁ / (A₁ : ℝ); let N₂ : ℝ := P₂ / (A₂ : ℝ)
  have hSc1 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP1_1]) hA1_1 hL1 hU1
  have hSc2 := h5ThreePrimes_Icc_scaled_bounds (by linarith only [hP2_1]) hA2_1 hL2 hU2
  have hN12_13 : x ^ ((1 : ℝ) / 3) ≤ N₁ * N₂ := by
    have hA12le : (A₁ : ℝ) * (A₂ : ℝ) ≤ x ^ ((1 : ℝ) / 16) := by
      have h1 : (A₁ : ℝ) * (A₂ : ℝ) ≤ y3Param x ε Q₁ Q₂ := by
        have := (le_div_iff₀ hA1pos).mp ((Nat.cast_le.mpr hSP2.2.1).trans hSP2.2.2.1); linarith only [this]
      exact h1.trans (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    have hP12 : c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) ≤ P₁ * P₂ := by
      rw [div_le_iff₀ (by positivity)]
      exact hProdLo.trans (mul_le_mul_of_nonneg_left hP3hi (by positivity))
    dsimp [N₁, N₂]; rw [div_mul_div_comm]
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
      _ ≤ (P₁ * P₂) / ((A₁ : ℝ) * (A₂ : ℝ)) := div_le_div₀ (by positivity) hP12 (mul_pos hA1pos hA2pos) hA12le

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
  let S₂' := I₂'.filter (IsRoughGt (z0Param x))
  have hSubS1 : S₁' ⊆ dyadicIoc N₁ := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hSc1.1 h1, h2.trans hSc1.2⟩
  have hSubS2 : S₂' ⊆ dyadicIoc N₂ := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hSc2.1 h1, h2.trans hSc2.2⟩
  let γ_m : ℕ → ℂ := restrictedConv S₁' S₂' (fun _ => 1) (fun _ => 1)
  have hDivγ : DivisorBounded 1 γ_m := by
    have h0 : DivisorBounded 0 (fun _ => (1 : ℂ)) := fun _ _ => by rw [norm_one, Real.rpow_zero]
    have h := divisorBounded_restrictedConv (I₁ := S₁') (I₂ := S₂') le_rfl le_rfl
      (fun n hn => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
      (fun n hn => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega) h0 h0
    simpa only [show (0 : ℝ) + 0 + 1 = 1 by norm_num] using h

  have hV3bound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
                if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
                then α_b d₁ * α_b d₂ * α_b d * apWeightC a (q₁ * q₂) (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0‖) ≤
      4 * C_v * x / (Real.log x) ^ A :=
    threePrimes_step3_v3_le hx16 hε1Pos hCvPos hReg hQlo hy3_16 hy3nn
      hP1_1 hP2_1 hP3_1 hP3lo hP3hi hProdLo hProdHi hL3 hU3 hA1_1 hA2_1 hSP1 hSP2 hy3_ge1 hy3_le hN12_13
      hSubS1 hSubS2 rfl hDivγ hSWα_pkg hSWp_pkg hSWone_pkg hSWconv_pkg
      (fun E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ =>
        hVterm x Q₁ Q₂ E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ hxV)

  let J₃ : ℕ := ⌊(Real.log x) ^ E_dec3⌋₊
  let kY₃ : ℕ := Nat.log 2 ⌊y₃⌋₊ + 1
  have hJ3ge4 : 4 ≤ J₃ := Nat.le_floor (by
    have h2 : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
    have hE2 : 2 ≤ E_dec3 := by have := h5ThreePrimes_smallSetsExp_ge_two 2 3 A; dsimp [E_dec3]; omega
    exact h2.trans (pow_le_pow_right₀ (by linarith only [hlogGe2]) hE2))
  have hJ3lePow : (J₃ : ℝ) ≤ (Real.log x) ^ E_dec3 := Nat.floor_le (pow_nonneg hlogPos.le E_dec3)
  let w₁ : ℕ → ℂ := restrictedConv (Finset.Icc A₁ B₁) S₁' α_b (fun _ => 1)
  let w₂ : ℕ → ℂ := restrictedConv (Finset.Icc A₂ B₂) S₂' α_b (fun _ => 1)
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
  have hMemW2 : ∀ d₂ ∈ Finset.Icc A₂ B₂, ∀ n₂ ∈ S₂', d₂ * n₂ ∈ Finset.Icc 1 ⌊4 * P₂⌋₊ := fun d₂ hd2 n₂ hn2 => by
    have hd2_1 : 1 ≤ d₂ := hA2_1.trans (Finset.mem_Icc.mp hd2).1
    have hn2_1 : 1 ≤ n₂ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1; omega
    have hd2Le : (d₂ : ℝ) ≤ 2 * (A₂ : ℝ) := by
      have h1J : (1 : ℝ) / (J₂ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ J₂ by omega)) (by positivity)
      have hB := hSP2.2.2.2.1; have h1 : (d₂ : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd2).2
      nlinarith only [h1, hB, h1J, Nat.cast_nonneg (α := ℝ) A₂]
    have hn2Le : (n₂ : ℝ) ≤ 2 * N₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).2.trans hSc2.2)).trans (Nat.floor_le (by positivity))
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hd2_1 hn2_1, Nat.le_floor ?_⟩
    push_cast
    calc (d₂ : ℝ) * (n₂ : ℝ) ≤ (2 * (A₂ : ℝ)) * (2 * N₂) := mul_le_mul hd2Le hn2Le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * P₂ := by dsimp [N₂]; field_simp [hA2pos.ne']; ring
  have hCollapse12 : ∀ (F : ℕ → ℕ → ℂ),
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
        α_b d₁ * α_b d₂ * F (d₁ * n₁) (d₂ * n₂)) =
      ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₁ u * w₂ v * F u v := fun F => by
    have hIn : ∀ u : ℕ, (∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₂ ∈ S₂', α_b d₂ * F u (d₂ * n₂)) =
        ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₂ v * F u v := fun u => by
      simpa only [mul_one] using sum_mul_eq_sum_restrictedConv (f₁ := α_b) (f₂ := fun _ => (1 : ℂ)) (w := F u) hMemW2
    calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', α_b d₁ * ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₂ ∈ S₂', α_b d₂ * F (d₁ * n₁) (d₂ * n₂) := by
            refine Finset.sum_congr rfl fun d₁ _ => ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₁ _ => ?_; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun n₂ _ => by ring
      _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ S₁', α_b d₁ * (1 : ℂ) * ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₂ v * F (d₁ * n₁) v := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun n₁ _ => by rw [mul_one, hIn (d₁ * n₁)]
      _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, w₁ u * ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₂ v * F u v :=
            sum_mul_eq_sum_restrictedConv (f₁ := α_b) (f₂ := fun _ => (1 : ℂ)) (w := fun u => ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₂ v * F u v) hMemW1
      _ = _ := Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  have hDecBound := hDec x Q₁ Q₂ y₃ P₁ P₂ P₃ L₃ U₃ (Finset.Icc 1 ⌊4 * P₁⌋₊) (Finset.Icc 1 ⌊4 * P₂⌋₊) w₁ w₂ α_b
    hxDec hQ1 hQ2 hQ34 hy3_ge1 (hy3_le.trans (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))))
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hP3lo)
    hP1_1 hP2_1 hProdHi hL3_1 hU3 (fun _ hu => Finset.mem_Icc.mp hu) (fun _ hv => Finset.mem_Icc.mp hv)
    (divisorBounded_decoupled_factor hA1_1 (by omega)) (divisorBounded_decoupled_factor hA2_1 (by omega))
    (fun d => by dsimp [α_b]; rw [Complex.norm_real]; exact abs_buchstabAlpha_le_one _ _ d)
  have hPiece4 : ∀ (A₃ B₃ : ℕ) (E₃ : ℝ), h5ThreePrimes_IsShortPiece y₃ J₃ A₃ B₃ E₃ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc A₃ B₃,
            ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
              w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃)‖) ≤
      C_4 * x / (Real.log x) ^ A_4 := fun A₃ B₃ E₃ hSP3 => by
    have hEqP : ∀ q : ℕ,
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc A₃ B₃,
          ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
            w₁ u * w₂ v * α_b d₃ * apWeightC a q (u * v * d₃ * n₃)) =
        ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ d₃ ∈ Finset.Icc A₃ B₃,
          ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂', ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
            α_b d₁ * α_b d₂ * α_b d₃ * apWeightC a q (d₁ * d₂ * d₃ * n₁ * n₂ * n₃) := fun q => by
      have h1 := (hCollapse12 (fun u v => ∑ d₃ ∈ Finset.Icc A₃ B₃,
        ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
          α_b d₃ * apWeightC a q (u * v * d₃ * n₃))).symm
      calc _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₁ u * w₂ v *
                ∑ d₃ ∈ Finset.Icc A₃ B₃, ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
                  α_b d₃ * apWeightC a q (u * v * d₃ * n₃) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
              α_b d₁ * α_b d₂ * ∑ d₃ ∈ Finset.Icc A₃ B₃, ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
                α_b d₃ * apWeightC a q ((d₁ * n₁) * (d₂ * n₂) * d₃ * n₃) := h1
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂', ∑ d₃ ∈ Finset.Icc A₃ B₃,
              ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / A₃ + 1) (U₃ / A₃)).filter (IsRoughGt (z0Param x)),
                α_b d₁ * α_b d₂ * α_b d₃ * apWeightC a q (d₁ * d₂ * d₃ * n₁ * n₂ * n₃) := by
              refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₃ _ => Finset.sum_congr rfl fun n₃ _ => ?_
              rw [show (d₁ * n₁) * (d₂ * n₂) * d₃ * n₃ = d₁ * d₂ * d₃ * n₁ * n₂ * n₃ by ring]; ring
        _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              calc _ = ∑ n₁ ∈ _, ∑ d₃ ∈ _, ∑ n₂ ∈ _, ∑ n₃ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
    simp_rw [hEqP]
    exact hStep4 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ A₂ B₂ A₃ B₃ J₁ J₂ J₃ E₁ E₂ E₃
      hx4 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1 hJ2 hJ3ge4 hSP1 hSP2 hSP3

  have hOnePiece : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊,
            ∑ n₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z0Param x)),
              w₁ u * w₂ v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n₃)‖) ≤ C_4 * x / (Real.log x) ^ A := by
    have hEq1 : ∀ q : ℕ,
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊,
          ∑ n₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z0Param x)), w₁ u * w₂ v * α_b 1 * apWeightC a q (u * v * 1 * n₃)) =
        ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc 1 1,
          ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / 1 + 1) (U₃ / 1)).filter (IsRoughGt (z0Param x)), w₁ u * w₂ v * α_b d₃ * apWeightC a q (u * v * d₃ * n₃) := fun q => by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.div_one, Nat.div_one, show L₃ - 1 + 1 = L₃ by omega]
    simp_rw [hEq1]
    exact (hPiece4 1 1 ((1 : ℝ) / 2) (h5ThreePrimes_isShortPiece_one hy3_ge1 (by omega))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC4Pos.le hxPos.le) (Real.rpow_pos_of_pos hlogPos A)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by dsimp [A_4]; linarith [Nat.cast_nonneg (α := ℝ) E_dec3])))
  have hShortPieces : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range kY₃, ∑ t ∈ Finset.range J₃,
            ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t),
              ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / h5ThreePrimes_shortLo j J₃ t + 1) (U₃ / h5ThreePrimes_shortLo j J₃ t)).filter (IsRoughGt (z0Param x)),
                w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃)‖) ≤
      4 * C_4 * x / (Real.log x) ^ A := by
    have hEach : ∀ j ∈ Finset.range kY₃, ∀ t ∈ Finset.range J₃,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t),
              ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / h5ThreePrimes_shortLo j J₃ t + 1) (U₃ / h5ThreePrimes_shortLo j J₃ t)).filter (IsRoughGt (z0Param x)),
                w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃)‖) ≤
        C_4 * x / (Real.log x) ^ A_4 := fun j _ t ht => by
      by_cases hNon : h5ThreePrimes_shortLo j J₃ t ≤ h5ThreePrimes_shortHi y₃ j J₃ t
      · exact hPiece4 (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t) ((2 ^ j : ℕ) : ℝ)
          (h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hy3_ge1]) (by omega) (Finset.mem_range.mp ht) hNon)
      · simp only [Finset.Icc_eq_empty hNon, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
        exact div_nonneg (mul_nonneg hC4Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _)
    have hSw : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range kY₃, ∑ t ∈ Finset.range J₃,
              ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t),
                ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / h5ThreePrimes_shortLo j J₃ t + 1) (U₃ / h5ThreePrimes_shortLo j J₃ t)).filter (IsRoughGt (z0Param x)),
                  w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃)‖) =
        ∑ j ∈ Finset.range kY₃, ∑ t ∈ Finset.range J₃,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t),
                ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / h5ThreePrimes_shortLo j J₃ t + 1) (U₃ / h5ThreePrimes_shortLo j J₃ t)).filter (IsRoughGt (z0Param x)),
                  w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃)‖ := by
      calc _ = ∑ q₁ ∈ _, ∑ j ∈ _, ∑ q₂ ∈ _, ∑ t ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j ∈ _, ∑ q₁ ∈ _, ∑ q₂ ∈ _, ∑ t ∈ _, _ := Finset.sum_comm
        _ = ∑ j ∈ _, ∑ q₁ ∈ _, ∑ t ∈ _, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hkY3le : (kY₃ : ℝ) ≤ 4 * Real.log x :=
      three_rough_log hx16 (((Nat.floor_le (by linarith only [hy3_ge1])).trans
        ((hy3_le.trans hy3_16).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))).trans (by linarith only [hx16]))
    calc _ ≤ ∑ j ∈ Finset.range kY₃, ∑ t ∈ Finset.range J₃, (C_4 * x / (Real.log x) ^ A_4) :=
          ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans_eq hSw).trans
            (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEach j hj t ht)
      _ = (kY₃ : ℝ) * (J₃ : ℝ) * (C_4 * x / (Real.log x) ^ A_4) := by simp [mul_assoc]
      _ ≤ (4 * Real.log x * (Real.log x) ^ E_dec3) * (C_4 * x / (Real.log x) ^ A_4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkY3le hJ3lePow (Nat.cast_nonneg J₃) (by positivity)) (by positivity)
      _ = 4 * C_4 * x / (Real.log x) ^ A := by
          dsimp [A_4]; rw [Real.rpow_add hlogPos, Real.rpow_add hlogPos, Real.rpow_natCast, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_dec3).ne', hlogPos.ne']

  have hMainSplit : ∀ q : ℕ,
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
        ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)), α_b d₁ * α_b d₂ * apWeightC a q (d₁ * d₂ * n₁ * n₂ * m₃)) =
      (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊,
        ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₃ U₃ then w₁ u * w₂ v * α_b d * apWeightC a q (u * v * d * n) else 0) -
      (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
            if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
            then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) := fun q => by
    have hIn : ∀ d₁ d₂ n₁ n₂ : ℕ,
        (∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)), α_b d₁ * α_b d₂ * apWeightC a q (d₁ * d₂ * n₁ * n₂ * m₃)) =
        (∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₃ U₃ then α_b d₁ * α_b d₂ * α_b d * apWeightC a q ((d₁ * n₁) * (d₂ * n₂) * d * n) else 0) -
        (∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
            if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
            then α_b d₁ * α_b d₂ * α_b d * apWeightC a q (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0) := fun d₁ d₂ n₁ n₂ => by
      refine (h5ThreePrimes_buchstab_Icc_expand hz0z1 hy3_ge1 hL3_1 (fun m₃ => α_b d₁ * α_b d₂ * apWeightC a q (d₁ * d₂ * n₁ * n₂ * m₃))).trans
        (congrArg₂ Sub.sub ?_ ?_)
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · rw [show d₁ * d₂ * n₁ * n₂ * (d * n) = (d₁ * n₁) * (d₂ * n₂) * d * n by ring]; dsimp [α_b]; ring
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · rw [show d₁ * d₂ * n₁ * n₂ * (d * p * n) = d * (d₁ * d₂) * p * (n₁ * n₂) * n by ring]; dsimp [α_b]; ring
        · rfl
    simp_rw [hIn, Finset.sum_sub_distrib]
    refine congrArg₂ Sub.sub ?_ rfl
    have hC := hCollapse12 (fun u v => ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
      if d * n ∈ Finset.Icc L₃ U₃ then α_b d * apWeightC a q (u * v * d * n) else 0)
    calc _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂', α_b d₁ * α_b d₂ *
              ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
                if d * n ∈ Finset.Icc L₃ U₃ then α_b d * apWeightC a q ((d₁ * n₁) * (d₂ * n₂) * d * n) else 0 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, w₁ u * w₂ v *
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
              if d * n ∈ Finset.Icc L₃ U₃ then α_b d * apWeightC a q (u * v * d * n) else 0 := hC
      _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hMainSplit (q₁ * q₂))).trans_le ?_
  have hTot := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      h5ThreePrimes_norm_sub_le_decouple_four
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊,
          ∑ n ∈ (Finset.Icc 1 U₃).filter (IsRoughGt (z0Param x)),
            if d * n ∈ Finset.Icc L₃ U₃ then w₁ u * w₂ v * α_b d * apWeightC a (q₁ * q₂) (u * v * d * n) else 0)
        (∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ n ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z0Param x)),
            w₁ u * w₂ v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n))
        (∑ j ∈ Finset.range kY₃, ∑ t ∈ Finset.range J₃,
          ∑ u ∈ Finset.Icc 1 ⌊4 * P₁⌋₊, ∑ v ∈ Finset.Icc 1 ⌊4 * P₂⌋₊, ∑ d₃ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₃ t) (h5ThreePrimes_shortHi y₃ j J₃ t),
            ∑ n₃ ∈ (Finset.Icc ((L₃ - 1) / h5ThreePrimes_shortLo j J₃ t + 1) (U₃ / h5ThreePrimes_shortLo j J₃ t)).filter (IsRoughGt (z0Param x)),
              w₁ u * w₂ v * α_b d₃ * apWeightC a (q₁ * q₂) (u * v * d₃ * n₃))
        (∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ d₂ ∈ Finset.Icc A₂ B₂, ∑ n₁ ∈ S₁', ∑ n₂ ∈ S₂',
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₃⌋₊, ∑ n ∈ Finset.Icc 1 U₃,
              if y₃ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₃ U₃
              then α_b d₁ * α_b d₂ * α_b d * apWeightC a (q₁ * q₂) (d * (d₁ * d₂) * p * (n₁ * n₂) * n) else 0)
  simp only [Finset.sum_add_distrib] at hTot
  linarith only [hTot, hDecBound, hOnePiece, hShortPieces, hV3bound,
    show C_dec * x / (Real.log x) ^ A + C_4 * x / (Real.log x) ^ A + 4 * C_4 * x / (Real.log x) ^ A + 4 * C_v * x / (Real.log x) ^ A =
      C_3 * x / (Real.log x) ^ A by dsimp [C_3]; ring]

end
end MaynardReduction.ThreePrimes
