import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveBranches
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmooth

/- Adapted from SieveAsymptoticPart4 and SieveAsymptotic by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
The two long triple columns are estimated directly over the full
finite range with the private strict smooth estimate. No secondary
asymptotic threshold or unrestricted endpoint conversion is needed. -/

namespace MaynardReduction.Sieve
open Finset Filter TripleBoxes TripleDispersion TypePrep RoughWindows
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sieveAsymptotic_tterm_r0_le
    {a : ℤ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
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
            ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
              ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                if d * ℓ ∈ Finset.Icc L U
                then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_br1, hCbr1Pos, x_br1, hxBr1_16, hBr1⟩ := h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (A := A) (B₀ := 0) (c₂ := 1) hA le_rfl (by norm_num)
  let A_dy : ℝ := A + 2
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s2, hCs2Pos, x_s2, hxs2_16, hSep2⟩ := h5SieveAsymptotic_sep_prod2_Icc_le 0 a A_dy 2 hAdyPos (by norm_num)
  let C_K2 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 0 + 4) + 300⌉₊
  let A_br2 : ℝ := A_dy + (2 * C_K2 : ℝ)
  have hAbr2Pos : 0 < A_br2 := by dsimp [A_br2]; positivity
  obtain ⟨C_br2, hCbr2Pos, x_br2, hxBr2_16, hBr2⟩ := h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (A := A_br2) (B₀ := 0) (c₂ := 2) hAbr2Pos le_rfl (by norm_num)
  have hEv : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (16 : ℝ)
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_br1 x_br2) (max x_s2 x_ev)
  refine ⟨C_br1 + 12 * (C_s2 + C_br2), by positivity, x₀, hxBr1_16.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hxBr1 : x_br1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx0)
  have hxBr2 : x_br2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx0)
  have hxS2 : x_s2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx0)
  have h16half : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  have hx16 : 16 ≤ x := hxBr1_16.trans hxBr1
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
  obtain ⟨hY1_100, hY1_16, _, hQY1⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hLgeX4 : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLlo
    linarith only [h1, h2, hx16]
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  have hUle2X : (U : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le (by linarith only [hxPos]))
  have hY1leX : ⌊y₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hY1_16.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))

  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTriD : ∀ q : ℕ,
      ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * ℓ) else 0‖ ≤
      ‖∑ u ∈ Finset.Icc 1 1, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)), (1 : ℂ) * apWeightC a q (u * ℓ)‖ +
      ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * ℓ) else 0‖ := fun q => by
    rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp)]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (congrArg norm ?_)) le_rfl)
    simp only [Finset.Icc_self, Finset.sum_singleton, one_mul, show buchstabAlpha (z0Param x) z₁ 1 = 1 by simp [buchstabAlpha],
      Complex.ofReal_one]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hr⟩, hlu⟩; exact ⟨hlu, hr⟩
    · rintro ⟨⟨hl, hu⟩, hr⟩; exact ⟨⟨⟨hL1.trans hl, hu⟩, hr⟩, ⟨hl, hu⟩⟩

  have hPart1 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Icc 1 1, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)), (1 : ℂ) * apWeightC a (q₁ * q₂) (u * ℓ)‖) ≤
      C_br1 * x / (Real.log x) ^ A :=
    hBr1 x Q₁ Q₂ ((1 : ℝ) / 2) x 1 1 L U (fun _ => 1) hxBr1 hQ1 hQ2 hQ11 le_rfl (by linarith only [hx16])
      (by linarith only [hxPos])
      ((by have hQnn : (0 : ℝ) ≤ Q₁ * Q₂ := (by nlinarith only [hQ1, hQ2]); linarith only [hQ11, hQnn] : (Q₁ * Q₂) * ((1 : ℝ) / 2) ≤ x ^ ((11 : ℝ) / 21)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)))
      le_rfl (by norm_num) hL1 hUhi (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])

  have hPart2 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖) ≤
      12 * (C_s2 + C_br2) * x / (Real.log x) ^ A := by
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hY1leX
    have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 (by linarith only [hUle2X, hxPos])
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let ρ : ℕ → ℂ := fun ℓ => if ℓ ∈ Finset.Icc 1 U ∧ IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
    have hDivα : DivisorBounded 0 α_d := fun d _ => by
      dsimp [α_d]; split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
      · simp
    have hRewrite : ∀ q : ℕ,
        (∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * ℓ) else 0) =
        ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0 := fun q => by
      have hSw :
          (∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0) =
          ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0 :=
        (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
      rw [show (∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
            ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0) =
          ∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0 by
        refine Finset.sum_congr rfl fun jD _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm, hSw]
      have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
      have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
      rw [← Finset.sum_subset hSubD]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
        have hNoL1 : (if IsRoughGt (z0Param x) 1
            then (if d * 1 ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * 1) else 0) else 0) = 0 := by
          split_ifs with _ hc
          · exfalso
            have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
            have hLleD : (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by simpa using (Finset.mem_Icc.mp hc).1 : L ≤ d)
            have hY1lt : y₁ < x / 4 := by
              have h1 : 4 * y₁ < x := by
                calc 4 * y₁ ≤ 4 * x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := mul_le_mul_of_nonneg_left hY1_16 (by norm_num)
                  _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16) :=
                      mul_le_mul (by linarith only [h16half]) (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])) (by positivity) (by positivity)
                  _ = x ^ ((9 : ℝ) / 16) := by rw [← Real.rpow_add hxPos]; norm_num
                  _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by norm_num)
                  _ = x := Real.rpow_one x
              linarith only [h1]
            linarith only [hLgeX4, hLleD, hdLe, hY1lt]
          · rfl
          · rfl
        rw [Finset.sum_filter]
        by_cases hU0 : U = 0
        · subst hU0; simp [ρ]
        · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
            ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
          rw [hIcc1, Finset.sum_insert (by simp), hNoL1, zero_add, ← Finset.sum_subset hSubN]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hℓ).1; omega, (Finset.mem_Ioc.mp hℓ).2⟩
            dsimp [α_d, ρ]; simp only [hdI, hℓI, true_and, ↓reduceIte]
            by_cases hr : IsRoughGt (z0Param x) ℓ <;> by_cases hlu : d * ℓ ∈ Finset.Icc L U <;> simp [hr, hlu]
          · intro ℓ hℓ hℓNot
            have hℓGt1 : 1 < ℓ := by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hℓ
              have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
              exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
            have hℓNotI : ℓ ∉ Finset.Icc 1 U := fun hm => hℓNot (Finset.mem_Ioc.mpr ⟨hℓGt1, (Finset.mem_Icc.mp hm).2⟩)
            split_ifs <;> simp only [ρ, hℓNotI, false_and, ↓reduceIte, mul_zero, zero_mul]
      · intro d hd hdNot
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        have hdGt1 : 1 < d := by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
          have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
          exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
        have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
        split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, zero_mul]
    have hEach : ∀ jD ∈ Finset.range k_D, ∀ jN ∈ Finset.range k_N,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖) ≤
        (C_s2 + C_br2) * x / (Real.log x) ^ A_dy := by
      intro jD _ jN _
      let D : ℝ := (2 : ℝ) ^ jD * 1
      let N : ℝ := (2 : ℝ) ^ jN * 1
      have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
      have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
      by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ ℓ ∈ dyadicIoc N, d * ℓ ∈ Finset.Icc L U ∧ α_d d ≠ 0
      · obtain ⟨d₀, hd0, ℓ₀, hℓ0, hd0ℓ0, hαNe⟩ := hNonzero
        have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
        have hd0Gt : D < (d₀ : ℝ) := by
          have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
          linarith [Nat.lt_floor_add_one D]
        have hℓ0Gt : N < (ℓ₀ : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (ℓ₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ0).1
          linarith [Nat.lt_floor_add_one N]
        have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
        have hℓ0Le2 : (ℓ₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ0).2).trans (Nat.floor_le (by linarith only [hN1]))
        have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
        have hDNhi : D * N ≤ 2 * x := by
          have h1 : D * N < (d₀ : ℝ) * (ℓ₀ : ℝ) := mul_lt_mul'' hd0Gt hℓ0Gt (by linarith only [hD1]) (by linarith only [hN1])
          have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0ℓ0).2
          linarith only [h1, h2, hUle2X]
        have hDNlo : x / 16 ≤ D * N := by
          have h1 : (L : ℝ) ≤ (d₀ : ℝ) * (ℓ₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0ℓ0).1
          have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ 4 * (D * N) := by nlinarith only [hd0Le2, hℓ0Le2, hD1, hN1]
          linarith only [hLgeX4, h1, h2]
        have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
          have h1 : x ^ ((1 : ℝ) / 10) * D ≤ N * D := by
            calc x ^ ((1 : ℝ) / 10) * D ≤ x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 16) :=
                  mul_le_mul_of_nonneg_left ((hDleY1.trans hY1_16).trans
                    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))) (by positivity)
              _ = x ^ ((13 : ℝ) / 80) := by rw [← Real.rpow_add hxPos]; norm_num
              _ ≤ x / 16 := by
                  rw [le_div_iff₀ (by norm_num)]
                  calc x ^ ((13 : ℝ) / 80) * 16 ≤ x ^ ((13 : ℝ) / 80) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h16half (by positivity)
                    _ = x ^ ((53 : ℝ) / 80) := by rw [← Real.rpow_add hxPos]; norm_num
                    _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans_eq (Real.rpow_one x)
              _ ≤ N * D := by linarith only [hDNlo, mul_comm N D]
          exact le_of_mul_le_mul_right h1 (by linarith only [hD1])
        have hQD : (Q₁ * Q₂) * D ≤ x ^ ((1 : ℝ) - 1 / 200) :=
          (mul_le_mul_of_nonneg_left hDleY1 (by nlinarith only [hQ1, hQ2])).trans
            (hQY1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
        refine hSep2 x Q₁ Q₂ D N C_br2 L U (fun d ℓ => α_d d * ρ ℓ) hxS2 hQ1 hQ2 hQ34 hD1 hN10 hDNhi hL1 hCbr2Pos.le ?_ ?_
        · intro d _ ℓ _
          rw [pow_zero, norm_mul]
          have h1 : ‖α_d d‖ ≤ 1 := by
            dsimp [α_d]; split_ifs
            · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
            · simp
          have h2 : ‖ρ ℓ‖ ≤ 1 := by dsimp [ρ]; split_ifs <;> simp
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · intro D₁ D₂ N₁ N₂ hD1lt hD2le hN1lt hN2le
          have hN1_1 : 1 ≤ N₁ := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hN1; omega
          have hD1_1 : 1 ≤ D₁ := by have : 1 ≤ ⌊D⌋₊ := Nat.le_floor hD1; omega
          have hEq : ∀ q : ℕ,
              (∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc N₁ N₂, α_d d * ρ ℓ * apWeightC a q (d * ℓ)) =
              ∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)),
                α_d d * apWeightC a q (d * ℓ) := fun q => by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_filter]
            have hSub : Finset.Icc N₁ (min N₂ U) ⊆ Finset.Icc N₁ N₂ := fun ℓ hℓ =>
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (min_le_left _ _)⟩
            rw [← Finset.sum_subset hSub]
            · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hN1_1.trans (Finset.mem_Icc.mp hℓ).1,
                (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)⟩
              by_cases hr : IsRoughGt (z0Param x) ℓ <;>
                simp only [ρ, hℓI, hr, and_self, and_false, ↓reduceIte, mul_one, mul_zero, zero_mul]
            · intro ℓ hℓ hℓNot
              have hℓNotU : ℓ ∉ Finset.Icc 1 U := fun hm =>
                hℓNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 (Finset.mem_Icc.mp hm).2⟩)
              simp only [ρ, hℓNotU, false_and, ↓reduceIte, mul_zero, zero_mul]
          simp_rw [hEq]
          exact hBr2 x Q₁ Q₂ D N D₁ D₂ N₁ (min N₂ U) α_d hxBr2 hQ1 hQ2 hQ11 (by linarith only [hD1]) hN1 hDNhi hQD
            hD1_1 hD2le hN1_1 ((min_le_left _ _).trans hN2le) hDivα
      · push Not at hNonzero
        have hZ : ∀ q : ℕ, (∑ d ∈ dyadicIoc D, ∑ ℓ ∈ dyadicIoc N,
            if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a q (d * ℓ) else 0) = 0 :=
          fun q => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ => by
            by_cases hlu : d * ℓ ∈ Finset.Icc L U
            · simp [hlu, hNonzero d hd ℓ hℓ hlu]
            · simp [hlu]
        dsimp only [D, N] at hZ
        calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                  ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
          _ = 0 := by simp
          _ ≤ _ := by positivity
    simp_rw [hRewrite]
    have hTri : ∀ q₁ q₂ : ℕ,
        ‖∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖ ≤
        ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖ :=
      fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
      ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
      (Finset.range k_D) (Finset.range k_N)
      (fun q₁ q₂ jD jN =>
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if d * ℓ ∈ Finset.Icc L U then (α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖)
    calc
      _ ≤ ∑ jD ∈ Finset.range k_D, ∑ _jN ∈ Finset.range k_N, ((C_s2 + C_br2) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jN hjN => hEach jD hjD jN hjN)
      _ = (k_D : ℝ) * (k_N : ℝ) * ((C_s2 + C_br2) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
      _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s2 + C_br2) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkDle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 12 * (C_s2 + C_br2) * x / (Real.log x) ^ A := by
        dsimp [A_dy]; rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring
  have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTriD (q₁ * q₂)
  simp only [Finset.sum_add_distrib] at hSum
  linarith only [hSum, hPart1, hPart2, show C_br1 * x / (Real.log x) ^ A + 12 * (C_s2 + C_br2) * x / (Real.log x) ^ A =
    (C_br1 + 12 * (C_s2 + C_br2)) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sieveAsymptotic_tterm_r1_le
    {a : ℤ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P_sc M_in : ℝ) (P₁ P₂ L U : ℕ) (γ : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ P_sc → P_sc ≤ z2Param x ε →
        1 ≤ M_in → x / 64 ≤ P_sc * M_in → P_sc * M_in ≤ 4 * x →
        ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 1 γ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ Finset.Icc P₁ P₂,
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
                ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                  if d * ℓ ∈ Finset.Icc L U
                  then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (p * (d * ℓ)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_br1, hCbr1Pos, x_br1, hxBr1_16, hBr1⟩ := h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (A := A) (B₀ := 1) (c₂ := 4) hA (by norm_num) (by norm_num)
  let A_dy : ℝ := A + 2
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s3, hCs3Pos, x_s3, hxs3_16, hSep3⟩ := h5SieveAsymptotic_sep_prod3_le 1 a A_dy 8 hAdyPos (by norm_num)
  let C_K3 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 1 + 6) + 300⌉₊
  let A_br2 : ℝ := A_dy + (3 * C_K3 : ℝ)
  have hAbr2Pos : 0 < A_br2 := by dsimp [A_br2]; positivity
  obtain ⟨C_br2, hCbr2Pos, x_br2, hxBr2_16, hBr2⟩ := h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (A := A_br2) (B₀ := 2) (c₂ := 16) hAbr2Pos (by norm_num) (by norm_num)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ≤ x ^ ((11 : ℝ) / 2800) ∧ (256 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 2800)).eventually_ge_atTop (2 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (256 : ℝ)
    filter_upwards [h1, h2] with x a1 a2; exact ⟨a1, a2⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_br1 x_br2) (max x_s3 x_ev)
  refine ⟨C_br1 + 12 * (C_s3 + C_br2), by positivity, x₀, hxBr1_16.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P_sc M_in P₁ P₂ L U γ hx0 hReg hQlo hPsc1 hPscHi hMin1 hPMlo hPMhi hP1lt hP2le hLlt hUle hDivγ y₁ z₁
  have hxBr1 : x_br1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx0)
  have hxBr2 : x_br2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx0)
  have hxS3 : x_s3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h2_2800, h256_4⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  have hx16 : 16 ≤ x := hxBr1_16.trans hxBr1
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
  obtain ⟨hY1_100, hY1_16, _, hQY1⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hP1_1 : 1 ≤ P₁ := by have : 1 ≤ ⌊P_sc⌋₊ := Nat.le_floor hPsc1; omega
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
  have hUle2Min : (U : ℝ) ≤ 2 * M_in := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hMin1]))
  have hUle8x : (U : ℝ) ≤ 8 * x := hUle2Min.trans (by nlinarith only [hPsc1, hMin1, hPMhi])
  have hY1leX : ⌊y₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hY1_16.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))
  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTriD : ∀ q : ℕ,
      ‖∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0‖ ≤
      ‖∑ p ∈ Finset.Icc P₁ P₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)), γ p * apWeightC a q (p * ℓ)‖ +
      ‖∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0‖ := fun q => by
    have hEq :
        (∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0) =
        (∑ p ∈ Finset.Icc P₁ P₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)), γ p * apWeightC a q (p * ℓ)) +
        (∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0) := by
      simp_rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp), Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_
      simp only [one_mul, show buchstabAlpha (z0Param x) z₁ 1 = 1 by simp [buchstabAlpha], Complex.ofReal_one, mul_one]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hr⟩, hlu⟩; exact ⟨hlu, hr⟩
      · rintro ⟨⟨hl, hu⟩, hr⟩; exact ⟨⟨⟨hL1.trans hl, hu⟩, hr⟩, ⟨hl, hu⟩⟩
    rw [hEq]; exact norm_add_le _ _

  have hPart1 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ Finset.Icc P₁ P₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)), γ p * apWeightC a (q₁ * q₂) (p * ℓ)‖) ≤
      C_br1 * x / (Real.log x) ^ A := by
    have hQP : (Q₁ * Q₂) * P_sc ≤ x ^ ((1 : ℝ) - 1 / 200) := by
      calc (Q₁ * Q₂) * P_sc ≤ x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 7 + 3 * ε₁) :=
            mul_le_mul hQ11 hPscHi (by linarith only [hPsc1]) (by positivity)
        _ = x ^ ((20 : ℝ) / 21 + 3 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) - 1 / 200) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])
    exact hBr1 x Q₁ Q₂ P_sc M_in P₁ P₂ L U γ hxBr1 hQ1 hQ2 hQ11 (by linarith only [hPsc1]) hMin1 hPMhi hQP hP1_1 hP2le hL1 hUle hDivγ

  have hPart2 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (p * (d * ℓ)) else 0‖) ≤
      12 * (C_s3 + C_br2) * x / (Real.log x) ^ A := by
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hY1leX
    have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 hUle8x
    let γ' : ℕ → ℂ := fun p => if p ∈ Finset.Icc P₁ P₂ then γ p else 0
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let ρ : ℕ → ℂ := fun ℓ => if ℓ ∈ Finset.Icc 1 U ∧ IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
    have hDivγ' : DivisorBounded 1 γ' := fun p hp => by dsimp [γ']; split_ifs; exact hDivγ p hp; rw [norm_zero]; positivity
    have hDivα : DivisorBounded 0 α_d := fun d _ => by
      dsimp [α_d]; split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
      · simp
    have hRewrite : ∀ q : ℕ,
        (∑ p ∈ Finset.Icc P₁ P₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0) =
        ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
            then (γ' p * α_d d * ρ ℓ) * apWeightC a q (p * d * ℓ) else 0 := fun q => by
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      have hSw :
          (∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
            ∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if d * ℓ ∈ Finset.Icc L U then (γ' p * α_d d * ρ ℓ) * apWeightC a q (p * d * ℓ) else 0) =
          ∑ p ∈ dyadicIoc P_sc,
            ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if d * ℓ ∈ Finset.Icc L U then (γ' p * α_d d * ρ ℓ) * apWeightC a q (p * d * ℓ) else 0 := by
        calc _ = ∑ jD ∈ Finset.range k_D, ∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
                  ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                    if d * ℓ ∈ Finset.Icc L U then (γ' p * α_d d * ρ ℓ) * apWeightC a q (p * d * ℓ) else 0 := by
              refine Finset.sum_congr rfl fun jD _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
          _ = _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
      rw [hSw]
      have hSubP : Finset.Icc P₁ P₂ ⊆ dyadicIoc P_sc := fun p hp =>
        Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hP1lt (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans hP2le⟩
      have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
      have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
      rw [← Finset.sum_subset hSubP]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
          have hNoL1 : (if IsRoughGt (z0Param x) 1
              then (if d * 1 ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (p * (d * 1)) else 0) else 0) = 0 := by
            split_ifs with _ hc
            · exfalso
              have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
              have hMltD : M_in < (d : ℝ) := by
                have h1 : (⌊M_in⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (by simpa using (Finset.mem_Icc.mp hc).1))
                linarith [Nat.lt_floor_add_one M_in]
              have hPscY1 : P_sc * y₁ < x / 64 := by
                have h1 : 64 * (P_sc * y₁) < x := by
                  calc 64 * (P_sc * y₁) ≤ x ^ ((1 : ℝ) / 4) * (x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((1 : ℝ) / 16)) :=
                        mul_le_mul (by linarith only [h256_4]) (mul_le_mul hPscHi (hY1_16.trans
                          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))) hY1pos.le (by positivity))
                          (by positivity) (by positivity)
                    _ = x ^ ((83 : ℝ) / 112 + 3 * ε₁) := by rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
                    _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
                    _ = x := Real.rpow_one x
                linarith only [h1]
              have h2 : P_sc * M_in < P_sc * y₁ := mul_lt_mul_of_pos_left (hMltD.trans_le hdLe) (by linarith only [hPsc1])
              linarith only [h2, hPscY1, hPMlo]
            · rfl
            · rfl
          rw [Finset.sum_filter]
          by_cases hU0 : U = 0
          · subst hU0; simp [ρ]
          · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
              ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
            rw [hIcc1, Finset.sum_insert (by simp), hNoL1, zero_add, ← Finset.sum_subset hSubN]
            · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hℓ).1; omega, (Finset.mem_Ioc.mp hℓ).2⟩
              dsimp [γ', α_d, ρ]; simp only [hp, hdI, hℓI, true_and, ↓reduceIte, ← Nat.mul_assoc]
              by_cases hr : IsRoughGt (z0Param x) ℓ <;> by_cases hlu : d * ℓ ∈ Finset.Icc L U <;> simp [hr, hlu]
            · intro ℓ hℓ hℓNot
              have hℓGt1 : 1 < ℓ := by
                obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hℓ
                have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
                exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
              have hℓNotI : ℓ ∉ Finset.Icc 1 U := fun hm => hℓNot (Finset.mem_Ioc.mpr ⟨hℓGt1, (Finset.mem_Icc.mp hm).2⟩)
              split_ifs <;> simp only [ρ, hℓNotI, false_and, ↓reduceIte, mul_zero, zero_mul]
        · intro d hd hdNot
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          have hdGt1 : 1 < d := by
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
            have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
            exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
          have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
          split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, mul_zero, zero_mul]
      · intro p _ hpNot
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun ℓ _ => ?_
        split_ifs <;> simp only [γ', hpNot, ↓reduceIte, zero_mul]
    have hEach : ∀ jD ∈ Finset.range k_D, ∀ jN ∈ Finset.range k_N,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
              then (γ' p * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (p * d * ℓ) else 0‖) ≤
        (C_s3 + C_br2) * x / (Real.log x) ^ A_dy := by
      intro jD _ jN _
      let D : ℝ := (2 : ℝ) ^ jD * 1
      let N : ℝ := (2 : ℝ) ^ jN * 1
      have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
      have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
      by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ ℓ ∈ dyadicIoc N, d * ℓ ∈ Finset.Icc L U ∧ α_d d ≠ 0
      · obtain ⟨d₀, hd0, ℓ₀, hℓ0, hd0ℓ0, hαNe⟩ := hNonzero
        have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
        have hd0Gt : D < (d₀ : ℝ) := by
          have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
          linarith [Nat.lt_floor_add_one D]
        have hℓ0Gt : N < (ℓ₀ : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (ℓ₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ0).1
          linarith [Nat.lt_floor_add_one N]
        have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
        have hℓ0Le2 : (ℓ₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ0).2).trans (Nat.floor_le (by linarith only [hN1]))
        have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
        have hDNhi : D * N ≤ 2 * M_in := by
          have h1 : D * N < (d₀ : ℝ) * (ℓ₀ : ℝ) := mul_lt_mul'' hd0Gt hℓ0Gt (by linarith only [hD1]) (by linarith only [hN1])
          have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0ℓ0).2
          linarith only [h1, h2, hUle2Min]
        have hDNlo : M_in / 4 ≤ D * N := by
          have h1 : M_in < (d₀ : ℝ) * (ℓ₀ : ℝ) := by
            have : (⌊M_in⌋₊ : ℝ) + 1 ≤ ((d₀ * ℓ₀ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (Finset.mem_Icc.mp hd0ℓ0).1)
            push_cast at this; linarith [Nat.lt_floor_add_one M_in]
          have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ 4 * (D * N) := by nlinarith only [hd0Le2, hℓ0Le2, hD1, hN1]
          linarith only [h1, h2]
        have hPDNhi : P_sc * D * N ≤ 8 * x := by
          have h1 := mul_le_mul_of_nonneg_left hDNhi (show 0 ≤ P_sc by linarith only [hPsc1])
          rw [← mul_assoc] at h1; linarith only [h1, hPMhi]
        have hPDNlo : x / 256 ≤ P_sc * D * N := by
          have h1 := mul_le_mul_of_nonneg_left hDNlo (show 0 ≤ P_sc by linarith only [hPsc1])
          rw [← mul_assoc] at h1; linarith only [h1, hPMlo]
        have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
          have h1 : x ^ ((1 : ℝ) / 10) * (P_sc * D) ≤ N * (P_sc * D) := by
            have hPD : P_sc * D ≤ x ^ ((55 : ℝ) / 112 + 3 * ε₁) := by
              calc P_sc * D ≤ x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((1 : ℝ) / 16) :=
                    mul_le_mul hPscHi ((hDleY1.trans hY1_16).trans
                      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))) (by linarith only [hD1]) (by positivity)
                _ = x ^ ((55 : ℝ) / 112 + 3 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
            calc x ^ ((1 : ℝ) / 10) * (P_sc * D) ≤ x ^ ((1 : ℝ) / 10) * x ^ ((55 : ℝ) / 112 + 3 * ε₁) :=
                  mul_le_mul_of_nonneg_left hPD (by positivity)
              _ = x ^ ((331 : ℝ) / 560 + 3 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
              _ ≤ x / 256 := by
                  rw [le_div_iff₀ (by norm_num)]
                  calc x ^ ((331 : ℝ) / 560 + 3 * ε₁) * 256 ≤ x ^ ((331 : ℝ) / 560 + 3 * ε₁) * x ^ ((1 : ℝ) / 4) :=
                        mul_le_mul_of_nonneg_left h256_4 (by positivity)
                    _ = x ^ ((471 : ℝ) / 560 + 3 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
                    _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
              _ ≤ N * (P_sc * D) := by linarith only [hPDNlo, show N * (P_sc * D) = P_sc * D * N by ring]
          exact le_of_mul_le_mul_right h1 (by nlinarith only [hPsc1, hD1])
        have hQ2PD : (Q₁ * Q₂) * (2 * (P_sc * D)) ≤ x ^ ((1 : ℝ) - 1 / 200) := by
          have hQD : (Q₁ * Q₂) * D ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) :=
            (mul_le_mul_of_nonneg_left hDleY1 (by nlinarith only [hQ1, hQ2])).trans hQY1
          calc (Q₁ * Q₂) * (2 * (P_sc * D)) = 2 * (((Q₁ * Q₂) * D) * P_sc) := by ring
            _ ≤ x ^ ((11 : ℝ) / 2800) * (x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) :=
                mul_le_mul h2_2800 (mul_le_mul hQD hPscHi (by linarith only [hPsc1]) (by positivity))
                  (by positivity) (by positivity)
            _ = x ^ ((11 : ℝ) / 2800 + ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁ + ((3 : ℝ) / 7 + 3 * ε₁))) := by
                rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
            _ ≤ x ^ ((1 : ℝ) - 1 / 200) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
        refine hSep3 x Q₁ Q₂ P_sc D N C_br2 y₁ L U false true (fun p d ℓ => γ' p * α_d d * ρ ℓ)
          hxS3 hQ1 hQ2 hQ34 hPsc1 hD1 hN10 hPDNhi hL1 hCbr2Pos.le (fun h => absurd h (by decide)) ?_ ?_
        · intro p hp d hd ℓ hℓ
          have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
          have hDivP : (p.divisors.card : ℝ) ≤ ((p * d * ℓ).divisors.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.mul_pos hp1 hd1) hℓ1).ne'
              ⟨d * ℓ, by ring⟩))
          rw [pow_one, norm_mul, norm_mul]
          have h1 : ‖γ' p‖ ≤ ((p * d * ℓ).divisors.card : ℝ) := by
            have := hDivγ' p hp1; rw [Real.rpow_one] at this; exact this.trans hDivP
          have h2 : ‖α_d d‖ ≤ 1 := by
            dsimp [α_d]; split_ifs
            · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
            · simp
          have h3 : ‖ρ ℓ‖ ≤ 1 := by dsimp [ρ]; split_ifs <;> simp
          calc _ ≤ (((p * d * ℓ).divisors.card : ℝ) * 1) * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)) h3 (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
            _ = _ := by ring
        · intro P₁' P₂' D₁ D₂ N₁ N₂ hP1'lt hP2'le hD1lt hD2le hN1lt hN2le
          have hP1'_1 : 1 ≤ P₁' := by have : 1 ≤ ⌊P_sc⌋₊ := Nat.le_floor hPsc1; omega
          have hD1_1 : 1 ≤ D₁ := by have : 1 ≤ ⌊D⌋₊ := Nat.le_floor hD1; omega
          have hN1_1 : 1 ≤ N₁ := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hN1; omega
          let U_hi : ℕ := ⌊4 * (P_sc * D)⌋₊
          let η_pd : ℕ → ℂ := restrictedConv (Finset.Icc P₁' P₂') (Finset.Icc D₁ D₂) γ' α_d
          have hMemU : ∀ p ∈ Finset.Icc P₁' P₂', ∀ d ∈ Finset.Icc D₁ D₂, p * d ∈ Finset.Icc 1 U_hi := fun p hp d hd => by
            have hp1 : 1 ≤ p := hP1'_1.trans (Finset.mem_Icc.mp hp).1
            have hd1 : 1 ≤ d := hD1_1.trans (Finset.mem_Icc.mp hd).1
            have hpLe : (p : ℝ) ≤ 2 * P_sc := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hP2'le)).trans (Nat.floor_le (by linarith only [hPsc1]))
            have hdLe : (d : ℝ) ≤ 2 * D := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hD2le)).trans (Nat.floor_le (by linarith only [hD1]))
            refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1 hd1, Nat.le_floor ?_⟩
            push_cast; linarith only [mul_le_mul hpLe hdLe (Nat.cast_nonneg _) (by linarith only [hPsc1]),
              show (2 * P_sc) * (2 * D) = 4 * (P_sc * D) by ring]
          have hDivη : DivisorBounded 2 η_pd := by
            have h := divisorBounded_restrictedConv (I₁ := Finset.Icc P₁' P₂') (I₂ := Finset.Icc D₁ D₂)
              (by norm_num : (0 : ℝ) ≤ 1) le_rfl (fun p hp => hP1'_1.trans (Finset.mem_Icc.mp hp).1)
              (fun d hd => hD1_1.trans (Finset.mem_Icc.mp hd).1) hDivγ' hDivα
            simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using h
          have hEq : ∀ q : ℕ,
              (∑ p ∈ Finset.Icc P₁' P₂', ∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc N₁ N₂,
                γ' p * α_d d * ρ ℓ * apWeightC a q (p * d * ℓ)) =
              ∑ u ∈ Finset.Icc 1 U_hi, ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)),
                η_pd u * apWeightC a q (u * ℓ) := fun q => by
            have hInner : ∀ p d : ℕ,
                (∑ ℓ ∈ Finset.Icc N₁ N₂, γ' p * α_d d * ρ ℓ * apWeightC a q (p * d * ℓ)) =
                γ' p * α_d d * ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), apWeightC a q ((p * d) * ℓ) := fun p d => by
              rw [Finset.mul_sum, Finset.sum_filter]
              have hSub : Finset.Icc N₁ (min N₂ U) ⊆ Finset.Icc N₁ N₂ := fun ℓ hℓ =>
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (min_le_left _ _)⟩
              rw [← Finset.sum_subset hSub]
              · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hN1_1.trans (Finset.mem_Icc.mp hℓ).1,
                  (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)⟩
                by_cases hr : IsRoughGt (z0Param x) ℓ <;>
                  simp only [ρ, hℓI, hr, and_self, and_false, ↓reduceIte, mul_one, mul_zero, zero_mul, mul_assoc]
              · intro ℓ hℓ hℓNot
                have hℓNotU : ℓ ∉ Finset.Icc 1 U := fun hm =>
                  hℓNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 (Finset.mem_Icc.mp hm).2⟩)
                simp only [ρ, hℓNotU, false_and, ↓reduceIte, mul_zero, zero_mul]
            simp_rw [hInner]
            have hC := sum_mul_eq_sum_restrictedConv (f₁ := γ') (f₂ := α_d)
              (w := fun u => ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), apWeightC a q (u * ℓ)) hMemU
            rw [hC]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          simp_rw [hEq]
          exact hBr2 x Q₁ Q₂ (2 * (P_sc * D)) N 1 U_hi N₁ (min N₂ U) η_pd hxBr2 hQ1 hQ2 hQ11
            (by nlinarith only [hPsc1, hD1]) hN1
            (by linarith only [hPDNhi, show 2 * (P_sc * D) * N = 2 * (P_sc * D * N) by ring])
            hQ2PD le_rfl (by dsimp [U_hi]; rw [show 2 * (2 * (P_sc * D)) = 4 * (P_sc * D) by ring])
            hN1_1 ((min_le_left _ _).trans hN2le) hDivη
      · push Not at hNonzero
        have hZ : ∀ q : ℕ, (∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc D, ∑ ℓ ∈ dyadicIoc N,
            if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
            then (γ' p * α_d d * ρ ℓ) * apWeightC a q (p * d * ℓ) else 0) = 0 :=
          fun q => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ => by
            by_cases hlu : d * ℓ ∈ Finset.Icc L U
            · simp [hlu, hNonzero d hd ℓ hℓ hlu]
            · simp [hlu]
        dsimp only [D, N] at hZ
        calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                  ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
          _ = 0 := by simp
          _ ≤ _ := by positivity
    simp_rw [hRewrite]
    have hTri : ∀ q₁ q₂ : ℕ,
        ‖∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
            then (γ' p * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (p * d * ℓ) else 0‖ ≤
        ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
          ‖∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
            then (γ' p * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (p * d * ℓ) else 0‖ :=
      fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
      ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
      (Finset.range k_D) (Finset.range k_N)
      (fun q₁ q₂ jD jN =>
        ‖∑ p ∈ dyadicIoc P_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if false then y₁ < (p : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else p * d * ℓ) ∈ Finset.Icc L U
          then (γ' p * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (p * d * ℓ) else 0‖)
    calc
      _ ≤ ∑ jD ∈ Finset.range k_D, ∑ _jN ∈ Finset.range k_N, ((C_s3 + C_br2) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jN hjN => hEach jD hjD jN hjN)
      _ = (k_D : ℝ) * (k_N : ℝ) * ((C_s3 + C_br2) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
      _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s3 + C_br2) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkDle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 12 * (C_s3 + C_br2) * x / (Real.log x) ^ A := by
        dsimp [A_dy]; rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring
  have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTriD (q₁ * q₂)
  simp only [Finset.sum_add_distrib] at hSum
  linarith only [hSum, hPart1, hPart2, show C_br1 * x / (Real.log x) ^ A + 12 * (C_s3 + C_br2) * x / (Real.log x) ^ A =
    (C_br1 + 12 * (C_s3 + C_br2)) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_tterm_ge2_part2_rewrite
    {a : ℤ} {x y₁ z₁ V_sc K_sc M_in : ℝ} {V₁ V₂ K₁ K₂ L U q : ℕ} {γ η : ℕ → ℂ}
    (hY1pos : 0 < y₁) (hV1lt : ⌊V_sc⌋₊ < V₁) (hV2le : V₂ ≤ ⌊2 * V_sc⌋₊)
    (hK1lt : ⌊K_sc⌋₊ < K₁) (hK2le : K₂ ≤ ⌊2 * K_sc⌋₊) (hLlt : ⌊M_in⌋₊ < L) (hY1leMin : y₁ ≤ M_in) :
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let γ' : ℕ → ℂ := fun v => if v ∈ Finset.Icc V₁ V₂ then γ v else 0
    let η' : ℕ → ℂ := fun k => if k ∈ Finset.Icc K₁ K₂ then η k else 0
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let ρ : ℕ → ℂ := fun ℓ => if ℓ ∈ Finset.Icc 1 U ∧ IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
    (∑ v ∈ Finset.Icc V₁ V₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
      ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d * ℓ ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * ℓ)) else 0) =
    ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
      ∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
        then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a q (v * k * d * ℓ) else 0 := by
  intro k_D k_N γ' η' α_d ρ
  simp only [Bool.false_eq_true, ↓reduceIte, true_and]
  have hSw :
      (∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
        ∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if d * ℓ ∈ Finset.Icc L U then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a q (v * k * d * ℓ) else 0) =
      ∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc,
        ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if d * ℓ ∈ Finset.Icc L U then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a q (v * k * d * ℓ) else 0 := by
    calc _ = ∑ jD ∈ Finset.range k_D, ∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
              ∑ ℓ ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if d * ℓ ∈ Finset.Icc L U then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a q (v * k * d * ℓ) else 0 := by
          refine Finset.sum_congr rfl fun jD _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
  rw [hSw]
  have hSubV : Finset.Icc V₁ V₂ ⊆ dyadicIoc V_sc := fun v hv =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hV1lt (Finset.mem_Icc.mp hv).1, (Finset.mem_Icc.mp hv).2.trans hV2le⟩
  have hSubK : Finset.Icc K₁ K₂ ⊆ dyadicIoc K_sc := fun k hk =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1lt (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hK2le⟩
  have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
  have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubV]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_subset hSubK]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_subset hSubD]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
        have hNoL1 : (if IsRoughGt (z0Param x) 1
            then (if d * 1 ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * 1)) else 0) else 0) = 0 := by
          split_ifs with _ hc
          · exfalso
            have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
            have hMltD : M_in < (d : ℝ) := by
              have h1 : (⌊M_in⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (by simpa using (Finset.mem_Icc.mp hc).1))
              linarith [Nat.lt_floor_add_one M_in]
            linarith only [hdLe, hMltD, hY1leMin]
          · rfl
          · rfl
        rw [Finset.sum_filter]
        by_cases hU0 : U = 0
        · subst hU0; simp [ρ]
        · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
            ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
          rw [hIcc1, Finset.sum_insert (by simp), hNoL1, zero_add, ← Finset.sum_subset hSubN]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hℓ).1; omega, (Finset.mem_Ioc.mp hℓ).2⟩
            dsimp [γ', η', α_d, ρ]; simp only [hv, hk, hdI, hℓI, true_and, ↓reduceIte, ← Nat.mul_assoc]
            by_cases hr : IsRoughGt (z0Param x) ℓ <;> by_cases hlu : d * ℓ ∈ Finset.Icc L U <;> simp [hr, hlu]
          · intro ℓ hℓ hℓNot
            have hℓGt1 : 1 < ℓ := by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hℓ
              have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
              exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
            have hℓNotI : ℓ ∉ Finset.Icc 1 U := fun hm => hℓNot (Finset.mem_Ioc.mpr ⟨hℓGt1, (Finset.mem_Icc.mp hm).2⟩)
            split_ifs <;> simp only [ρ, hℓNotI, false_and, ↓reduceIte, mul_zero, zero_mul]
      · intro d hd hdNot
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        have hdGt1 : 1 < d := by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
          have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
          exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
        have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
        split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, mul_zero, zero_mul]
    · intro k _ hkNot
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun ℓ _ => ?_
      split_ifs <;> simp only [η', hkNot, ↓reduceIte, mul_zero, zero_mul]
  · intro v _ hvNot
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun ℓ _ => ?_
    split_ifs <;> simp only [γ', hvNot, ↓reduceIte, zero_mul]

set_option maxHeartbeats 1800000 in
private lemma sieveAsymptotic_tterm_ge2_part2_splitVD
    {a : ℤ} {x V_sc D : ℝ} {V₁' V₂' K₁' K₂' D₁ D₂ N₁ N₂ U q : ℕ} {γ' η' α_d : ℕ → ℂ}
    (hVsc1 : 1 ≤ V_sc) (hD1 : 1 ≤ D) (hN1_1 : 1 ≤ N₁)
    (hV1'lt : ⌊V_sc⌋₊ < V₁') (hV2'le : V₂' ≤ ⌊2 * V_sc⌋₊)
    (hD1lt : ⌊D⌋₊ < D₁) (hD2le : D₂ ≤ ⌊2 * D⌋₊) :
    let ρ : ℕ → ℂ := fun ℓ => if ℓ ∈ Finset.Icc 1 U ∧ IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
    let α_vd : ℕ → ℂ := restrictedConv (Finset.Icc V₁' V₂') (Finset.Icc D₁ D₂) γ' α_d
    (∑ v ∈ Finset.Icc V₁' V₂', ∑ k ∈ Finset.Icc K₁' K₂', ∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc N₁ N₂,
      γ' v * η' k * α_d d * ρ ℓ * apWeightC a q (v * k * d * ℓ)) =
    ∑ i ∈ Finset.range 2,
      ∑ k ∈ Finset.Icc K₁' K₂',
        ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
          ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)),
            η' k * α_vd u * apWeightC a q (k * u * ℓ) := by
  intro ρ α_vd
  let I_VD := Finset.Ioc ⌊V_sc * D⌋₊ ⌊(2 : ℝ) ^ 2 * (V_sc * D)⌋₊
  have hMemVD : ∀ v ∈ Finset.Icc V₁' V₂', ∀ d ∈ Finset.Icc D₁ D₂, v * d ∈ I_VD := fun v hv d hd => by
    have hvGt : V_sc < (v : ℝ) := by
      have : (⌊V_sc⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le hV1'lt (Finset.mem_Icc.mp hv).1)
      linarith [Nat.lt_floor_add_one V_sc]
    have hdGt : D < (d : ℝ) := by
      have : (⌊D⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD1lt (Finset.mem_Icc.mp hd).1)
      linarith [Nat.lt_floor_add_one D]
    have hvLe : (v : ℝ) ≤ 2 * V_sc := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hv).2.trans hV2'le)).trans (Nat.floor_le (by linarith only [hVsc1]))
    have hdLe : (d : ℝ) ≤ 2 * D := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hD2le)).trans (Nat.floor_le (by linarith only [hD1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · exact_mod_cast (Nat.floor_le (by nlinarith only [hVsc1, hD1])).trans_lt
        (mul_lt_mul'' hvGt hdGt (by linarith only [hVsc1]) (by linarith only [hD1]))
    · push_cast; linarith only [mul_le_mul hvLe hdLe (Nat.cast_nonneg _) (by linarith only [hVsc1]),
        show (2 * V_sc) * (2 * D) = (2 : ℝ) ^ 2 * (V_sc * D) by ring]
  have hStep1 :
      (∑ v ∈ Finset.Icc V₁' V₂', ∑ k ∈ Finset.Icc K₁' K₂', ∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc N₁ N₂,
        γ' v * η' k * α_d d * ρ ℓ * apWeightC a q (v * k * d * ℓ)) =
      ∑ k ∈ Finset.Icc K₁' K₂', ∑ u ∈ I_VD,
        ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a q (k * u * ℓ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hIn : ∀ v d : ℕ,
        (∑ ℓ ∈ Finset.Icc N₁ N₂, γ' v * η' k * α_d d * ρ ℓ * apWeightC a q (v * k * d * ℓ)) =
        γ' v * α_d d * (∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * apWeightC a q (k * (v * d) * ℓ)) := fun v d => by
      rw [Finset.mul_sum, Finset.sum_filter]
      have hSub : Finset.Icc N₁ (min N₂ U) ⊆ Finset.Icc N₁ N₂ := fun ℓ hℓ =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (min_le_left _ _)⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓI : ℓ ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hN1_1.trans (Finset.mem_Icc.mp hℓ).1,
          (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)⟩
        rw [show v * k * d * ℓ = k * (v * d) * ℓ by ring]
        by_cases hr : IsRoughGt (z0Param x) ℓ
        · simp only [ρ, hℓI, hr, and_self, ↓reduceIte, mul_one]; ring
        · simp only [ρ, hℓI, hr, and_false, ↓reduceIte, mul_zero, zero_mul]
      · intro ℓ hℓ hℓNot
        have hℓNotU : ℓ ∉ Finset.Icc 1 U := fun hm =>
          hℓNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 (Finset.mem_Icc.mp hm).2⟩)
        simp only [ρ, hℓNotU, false_and, ↓reduceIte, mul_zero, zero_mul]
    simp_rw [hIn]
    have hC := sum_mul_eq_sum_restrictedConv (f₁ := γ') (f₂ := α_d)
      (w := fun u => ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * apWeightC a q (k * u * ℓ)) hMemVD
    rw [hC]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hStep1]
  have hIvdEq : I_VD = (Finset.range 2).biUnion (fun i => dyadicIoc ((2 : ℝ) ^ i * (V_sc * D))) :=
    Ioc_pow2_eq_biUnion_dyadicIoc (by nlinarith only [hVsc1, hD1]) 2
  rw [hIvdEq]
  have hInBi : ∀ k ∈ Finset.Icc K₁' K₂',
      (∑ u ∈ (Finset.range 2).biUnion (fun i => dyadicIoc ((2 : ℝ) ^ i * (V_sc * D))),
        ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a q (k * u * ℓ)) =
      ∑ i ∈ Finset.range 2, ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
        ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a q (k * u * ℓ) := fun k _ => by
    rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by nlinarith only [hVsc1, hD1]) 2)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hInBi, Finset.sum_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma h5SieveAsymptotic_sieveAsymptotic_tterm_ge2_part2_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ V_sc K_sc M_in : ℝ) (V₁ V₂ K₁ K₂ L U : ℕ) (γ η : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ V_sc → V_sc ≤ 2 * z2Param x ε →
        x ^ ((1 : ℝ) / 7) ≤ K_sc → K_sc ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        1 ≤ M_in → x / 64 ≤ V_sc * K_sc * M_in → V_sc * K_sc * M_in ≤ 4 * x →
        ⌊V_sc⌋₊ < V₁ → V₂ ≤ ⌊2 * V_sc⌋₊ →
        ⌊K_sc⌋₊ < K₁ → K₂ ≤ ⌊2 * K_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 1 γ → DivisorBounded 1 η →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ v ∈ Finset.Icc V₁ V₂,
              ∑ k ∈ Finset.Icc K₁ K₂,
                ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
                  ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                    if d * ℓ ∈ Finset.Icc L U
                    then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (v * k * (d * ℓ)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let A_dy : ℝ := A + 2
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s4, hCs4Pos, x_s4, hxs4_16, hSep4⟩ := h5SieveAsymptotic_sep_prod4_le 2 a A_dy 8 hAdyPos (by norm_num)
  let C_K4 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 2 + 8) + 300⌉₊
  let A_ti2 : ℝ := A_dy + (4 * C_K4 : ℝ)
  have hAti2Pos : 0 < A_ti2 := by dsimp [A_ti2]; positivity
  obtain ⟨C_ti2, hCti2Pos, hTi2⟩ := TripleBoxes.typeI_smooth_q1q2_le ha hε hAti2Pos
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (1 : ℝ) / 256 ≤ 16)
  have hEv : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ ε₁ ∧ (512 : ℝ) ≤ x ^ ((1 : ℝ) / 8) := by
    have h1 := (tendsto_rpow_atTop hε1Pos).eventually_ge_atTop (4 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (512 : ℝ)
    filter_upwards [h1, h2] with x a1 a2; exact ⟨a1, a2⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max 16 (max x_s4 x_ev)
  refine ⟨12 * (C_s4 + 2 * C_ti2), by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ V_sc K_sc M_in V₁ V₂ K₁ K₂ L U γ η hx0 hReg hQlo hVsc1 hVscHi hKsc17 hKscHi hMin1 hVKMlo hVKMhi
    hV1lt hV2le hK1lt hK2le hLlt hUle hDivγ hDivη y₁ z₁
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx0
  have hxS4 : x_s4 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h4eps, h512_8⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hKsc1 : 1 ≤ K_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hKsc17
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, hY1_16, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
  have hUle2Min : (U : ℝ) ≤ 2 * M_in := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hMin1]))
  have hUle8x : (U : ℝ) ≤ 8 * x := hUle2Min.trans (by
    have hVK1 : 1 ≤ V_sc * K_sc := one_le_mul_of_one_le_of_one_le hVsc1 hKsc1
    nlinarith only [hVK1, hMin1, hVKMhi])
  have hY1leX : ⌊y₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hY1_16.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))
  have hY1leMin : y₁ ≤ M_in := by
    have hVK : V_sc * K_sc ≤ 2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by
      calc V_sc * K_sc ≤ (2 * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) * x ^ ((1 : ℝ) / 4 + 2 * ε₁) :=
            mul_le_mul hVscHi hKscHi (by linarith only [hKsc1]) (by positivity)
        _ = 2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
    have h1 : 64 * (V_sc * K_sc * y₁) < x := by
      calc 64 * (V_sc * K_sc * y₁) ≤ 64 * ((2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) * x ^ ((1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hVK (hY1_16.trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))) hY1pos.le (by positivity)) (by norm_num)
        _ = 128 * x ^ ((83 : ℝ) / 112 + 5 * ε₁) := by
            rw [mul_assoc 2, ← Real.rpow_add hxPos, ← mul_assoc]
            congr 1; · norm_num
            · congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 8) * x ^ ((83 : ℝ) / 112 + 5 * ε₁) :=
            mul_le_mul_of_nonneg_right (by linarith only [h512_8]) (by positivity)
        _ = x ^ ((97 : ℝ) / 112 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    have h2 : (V_sc * K_sc) * y₁ ≤ (V_sc * K_sc) * M_in := by linarith only [h1, hVKMlo]
    exact le_of_mul_le_mul_left h2 (by nlinarith only [hVsc1, hKsc1])
  let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hY1leX
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 hUle8x
  let γ' : ℕ → ℂ := fun v => if v ∈ Finset.Icc V₁ V₂ then γ v else 0
  let η' : ℕ → ℂ := fun k => if k ∈ Finset.Icc K₁ K₂ then η k else 0
  let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
  let ρ : ℕ → ℂ := fun ℓ => if ℓ ∈ Finset.Icc 1 U ∧ IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
  have hDivγ' : DivisorBounded 1 γ' := fun v hv => by dsimp [γ']; split_ifs; exact hDivγ v hv; rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDivη' : DivisorBounded 2 η' := fun k hk => by
    have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩
    dsimp [η']; split_ifs
    · exact (hDivη k hk).trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDivα : DivisorBounded 0 α_d := fun d _ => by
    dsimp [α_d]; split_ifs
    · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
    · simp
  have hEach : ∀ jD ∈ Finset.range k_D, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
            then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (v * k * d * ℓ) else 0‖) ≤
      (C_s4 + 2 * C_ti2) * x / (Real.log x) ^ A_dy := by
    intro jD _ jN _
    let D : ℝ := (2 : ℝ) ^ jD * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ ℓ ∈ dyadicIoc N, d * ℓ ∈ Finset.Icc L U ∧ α_d d ≠ 0
    · obtain ⟨d₀, hd0, ℓ₀, hℓ0, hd0ℓ0, hαNe⟩ := hNonzero
      have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
      have hd0Gt : D < (d₀ : ℝ) := by
        have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
        linarith [Nat.lt_floor_add_one D]
      have hℓ0Gt : N < (ℓ₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (ℓ₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ0).1
        linarith [Nat.lt_floor_add_one N]
      have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
      have hℓ0Le2 : (ℓ₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
      have hDNhi : D * N ≤ 2 * M_in := by
        have h1 : D * N < (d₀ : ℝ) * (ℓ₀ : ℝ) := mul_lt_mul'' hd0Gt hℓ0Gt (by linarith only [hD1]) (by linarith only [hN1])
        have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0ℓ0).2
        linarith only [h1, h2, hUle2Min]
      have hDNlo : M_in / 4 ≤ D * N := by
        have h1 : M_in < (d₀ : ℝ) * (ℓ₀ : ℝ) := by
          have : (⌊M_in⌋₊ : ℝ) + 1 ≤ ((d₀ * ℓ₀ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (Finset.mem_Icc.mp hd0ℓ0).1)
          push_cast at this; linarith [Nat.lt_floor_add_one M_in]
        have h2 : (d₀ : ℝ) * (ℓ₀ : ℝ) ≤ 4 * (D * N) := by nlinarith only [hd0Le2, hℓ0Le2, hD1, hN1]
        linarith only [h1, h2]
      have hVKDNhi : V_sc * K_sc * D * N ≤ 8 * x := by
        have h1 := mul_le_mul_of_nonneg_left hDNhi (show 0 ≤ V_sc * K_sc by nlinarith only [hVsc1, hKsc1])
        linarith only [h1, hVKMhi, show V_sc * K_sc * (D * N) = V_sc * K_sc * D * N by ring,
          show V_sc * K_sc * (2 * M_in) = 2 * (V_sc * K_sc * M_in) by ring]
      have hVKDNlo : x / 256 ≤ V_sc * K_sc * D * N := by
        have h1 := mul_le_mul_of_nonneg_left hDNlo (show 0 ≤ V_sc * K_sc by nlinarith only [hVsc1, hKsc1])
        linarith only [h1, hVKMlo, show V_sc * K_sc * (D * N) = V_sc * K_sc * D * N by ring,
          show V_sc * K_sc * (M_in / 4) = (V_sc * K_sc * M_in) / 4 by ring]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * (V_sc * K_sc * D) ≤ N * (V_sc * K_sc * D) := by
          have hVKD : V_sc * K_sc * D ≤ 2 * x ^ ((83 : ℝ) / 112 + 5 * ε₁) := by
            have hVK : V_sc * K_sc ≤ 2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by
              calc V_sc * K_sc ≤ (2 * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) * x ^ ((1 : ℝ) / 4 + 2 * ε₁) :=
                    mul_le_mul hVscHi hKscHi (by linarith only [hKsc1]) (by positivity)
                _ = 2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
            calc V_sc * K_sc * D ≤ (2 * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) * x ^ ((1 : ℝ) / 16) :=
                  mul_le_mul hVK ((hDleY1.trans hY1_16).trans
                    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))) (by linarith only [hD1]) (by positivity)
              _ = 2 * x ^ ((83 : ℝ) / 112 + 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          calc x ^ ((1 : ℝ) / 10) * (V_sc * K_sc * D) ≤ x ^ ((1 : ℝ) / 10) * (2 * x ^ ((83 : ℝ) / 112 + 5 * ε₁)) :=
                mul_le_mul_of_nonneg_left hVKD (by positivity)
            _ = 2 * x ^ ((471 : ℝ) / 560 + 5 * ε₁) := by rw [mul_left_comm, ← Real.rpow_add hxPos]; congr 2; ring
            _ ≤ x / 256 := by
                rw [le_div_iff₀ (by norm_num)]
                calc 2 * x ^ ((471 : ℝ) / 560 + 5 * ε₁) * 256 = 512 * x ^ ((471 : ℝ) / 560 + 5 * ε₁) := by ring
                  _ ≤ x ^ ((1 : ℝ) / 8) * x ^ ((471 : ℝ) / 560 + 5 * ε₁) := mul_le_mul_of_nonneg_right h512_8 (by positivity)
                  _ = x ^ ((541 : ℝ) / 560 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
                  _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
            _ ≤ N * (V_sc * K_sc * D) := by linarith only [hVKDNlo, show N * (V_sc * K_sc * D) = V_sc * K_sc * D * N by ring]
        have hVKDpos : 0 < V_sc * K_sc * D := mul_pos (mul_pos (by linarith only [hVsc1]) (by linarith only [hKsc1])) (by linarith only [hD1])
        exact le_of_mul_le_mul_right h1 hVKDpos
      refine hSep4 x Q₁ Q₂ V_sc K_sc D N (2 * C_ti2) y₁ L U false true (fun v k d ℓ => γ' v * η' k * α_d d * ρ ℓ)
        hxS4 hQ1 hQ2 hQ34 hVsc1 hKsc1 hD1 hN10 hVKDNhi hL1 (by positivity) (fun h => absurd h (by decide)) ?_ ?_
      · intro v hv k hk d hd ℓ hℓ
        have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
        have hProdPos : (v * k * d * ℓ) ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv1 hk1) hd1) hℓ1).ne'
        have hDivV : (v.divisors.card : ℝ) ≤ ((v * k * d * ℓ).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hProdPos ⟨k * d * ℓ, by ring⟩))
        have hDivK : (k.divisors.card : ℝ) ≤ ((v * k * d * ℓ).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hProdPos ⟨v * d * ℓ, by ring⟩))
        rw [norm_mul, norm_mul, norm_mul]
        have h1 : ‖γ' v‖ ≤ ((v * k * d * ℓ).divisors.card : ℝ) := by
          have := hDivγ' v hv1; rw [Real.rpow_one] at this; exact this.trans hDivV
        have h2 : ‖η' k‖ ≤ ((v * k * d * ℓ).divisors.card : ℝ) := by
          have h : ‖η' k‖ ≤ (k.divisors.card : ℝ) ^ (1 : ℝ) := by
            dsimp [η']; split_ifs
            · exact hDivη k hk1
            · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
          rw [Real.rpow_one] at h; exact h.trans hDivK
        have h3 : ‖α_d d‖ ≤ 1 := by
          dsimp [α_d]; split_ifs
          · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
          · simp
        have h4 : ‖ρ ℓ‖ ≤ 1 := by dsimp [ρ]; split_ifs <;> simp
        calc _ ≤ (((v * k * d * ℓ).divisors.card : ℝ) * ((v * k * d * ℓ).divisors.card : ℝ) * 1) * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)) h3 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                h4 (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
          _ = ((v * k * d * ℓ).divisors.card : ℝ) ^ 2 := by ring
      · intro V₁' V₂' K₁' K₂' D₁ D₂ N₁ N₂ hV1'lt hV2'le hK1'lt hK2'le hD1lt hD2le hN1lt hN2le
        have hV1'_1 : 1 ≤ V₁' := by have : 1 ≤ ⌊V_sc⌋₊ := Nat.le_floor hVsc1; omega
        have hD1_1 : 1 ≤ D₁ := by have : 1 ≤ ⌊D⌋₊ := Nat.le_floor hD1; omega
        have hN1_1 : 1 ≤ N₁ := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hN1; omega
        let α_vd : ℕ → ℂ := restrictedConv (Finset.Icc V₁' V₂') (Finset.Icc D₁ D₂) γ' α_d
        have hDivVD : DivisorBounded 2 α_vd := by
          have h := divisorBounded_restrictedConv (I₁ := Finset.Icc V₁' V₂') (I₂ := Finset.Icc D₁ D₂)
            (by norm_num : (0 : ℝ) ≤ 1) le_rfl (fun v hv => hV1'_1.trans (Finset.mem_Icc.mp hv).1)
            (fun d hd => hD1_1.trans (Finset.mem_Icc.mp hd).1) hDivγ' hDivα
          simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using h
        have hEachI : ∀ i ∈ Finset.range 2,
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ k ∈ Finset.Icc K₁' K₂',
                  ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                    ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)),
                      η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖) ≤
            C_ti2 * x / (Real.log x) ^ A_ti2 := by
          intro i hi
          have hi2 : i < 2 := Finset.mem_range.mp hi
          let N_sc : ℝ := (2 : ℝ) ^ i * (V_sc * D)
          have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
          have hVD1 : 1 ≤ V_sc * D := one_le_mul_of_one_le_of_one_le hVsc1 hD1
          have hNsc1 : 1 ≤ N_sc := one_le_mul_of_one_le_of_one_le h2iGe1 hVD1
          have hNscLo : x / 256 ≤ K_sc * N_sc * N := by
            have h1 : V_sc * K_sc * D * N ≤ K_sc * N_sc * N := by
              have h2 := mul_le_mul_of_nonneg_right h2iGe1 (show 0 ≤ V_sc * K_sc * D * N by positivity)
              linarith only [h2, show (2 : ℝ) ^ i * (V_sc * K_sc * D * N) = K_sc * N_sc * N by dsimp [N_sc]; ring]
            linarith only [hVKDNlo, h1]
          have hNscHi : K_sc * N_sc * N ≤ 16 * x := by
            have h1 : K_sc * N_sc * N ≤ 2 * (V_sc * K_sc * D * N) := by
              have h2 := mul_le_mul_of_nonneg_right h2iLe2 (show 0 ≤ V_sc * K_sc * D * N by positivity)
              linarith only [h2, show (2 : ℝ) ^ i * (V_sc * K_sc * D * N) = K_sc * N_sc * N by dsimp [N_sc]; ring]
            linarith only [hVKDNhi, h1]
          have hNscBound : N_sc ≤ x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
            calc N_sc ≤ 2 * ((2 * x ^ ((3 : ℝ) / 7 + 3 * ε₁)) * y₁) :=
                  mul_le_mul h2iLe2 (mul_le_mul hVscHi hDleY1 (by linarith only [hD1]) (by positivity))
                    (by linarith only [hVD1]) (by norm_num)
              _ = (4 * x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ (1 - 20 * ε₁)) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
                  dsimp [y₁, y1Param]; ring
              _ ≤ (x ^ ε₁ * x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ (1 - 20 * ε₁)) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4eps (by positivity)) (by positivity)) (by positivity)
              _ = x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
                  rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 2; ring
          exact hTi2 x Q₁ Q₂ K_sc N_sc N K₁' K₂' (⌊N_sc⌋₊ + 1) ⌊2 * N_sc⌋₊ N₁ (min N₂ U) η' α_vd
            hx16 hReg hQlo hKsc1 (by linarith only [hNsc1]) hN1 (by linarith only [hNscLo]) hNscHi hKsc17 hKscHi hNscBound
            hK1'lt hK2'le (Nat.lt_succ_self _) le_rfl hN1lt ((min_le_left _ _).trans hN2le) hDivη' hDivVD
        have hSplitVD : ∀ q : ℕ,
            (∑ v ∈ Finset.Icc V₁' V₂', ∑ k ∈ Finset.Icc K₁' K₂', ∑ d ∈ Finset.Icc D₁ D₂, ∑ ℓ ∈ Finset.Icc N₁ N₂,
              γ' v * η' k * α_d d * ρ ℓ * apWeightC a q (v * k * d * ℓ)) =
            ∑ i ∈ Finset.range 2,
              ∑ k ∈ Finset.Icc K₁' K₂',
                ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                  ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)),
                    η' k * α_vd u * apWeightC a q (k * u * ℓ) := fun q =>
          sieveAsymptotic_tterm_ge2_part2_splitVD (a := a) (x := x) (U := U) (q := q)
            (γ' := γ') (η' := η') (α_d := α_d) hVsc1 hD1 hN1_1 hV1'lt hV2'le hD1lt hD2le
        simp_rw [hSplitVD]
        have hTriI : ∀ q₁ q₂ : ℕ,
            ‖∑ i ∈ Finset.range 2, ∑ k ∈ Finset.Icc K₁' K₂',
              ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖ ≤
            ∑ i ∈ Finset.range 2,
              ‖∑ k ∈ Finset.Icc K₁' K₂',
                ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                  ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖ :=
          fun _ _ => norm_sum_le _ _
        have hSwI :
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range 2,
                  ‖∑ k ∈ Finset.Icc K₁' K₂',
                    ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                      ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖) =
            ∑ i ∈ Finset.range 2,
              ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                  ‖∑ k ∈ Finset.Icc K₁' K₂',
                    ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                      ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖ := by
          calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                    ∑ i ∈ Finset.range 2, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                      ‖∑ k ∈ Finset.Icc K₁' K₂',
                        ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (V_sc * D)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (V_sc * D))⌋₊,
                          ∑ ℓ ∈ (Finset.Icc N₁ (min N₂ U)).filter (IsRoughGt (z0Param x)), η' k * α_vd u * apWeightC a (q₁ * q₂) (k * u * ℓ)‖ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        calc _ ≤ ∑ _i ∈ Finset.range 2, (C_ti2 * x / (Real.log x) ^ A_ti2) :=
              ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriI q₁ q₂).trans_eq hSwI).trans
                (Finset.sum_le_sum fun i hi => hEachI i hi)
          _ = (2 * C_ti2) * x / (Real.log x) ^ A_ti2 := by simp; ring
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc D, ∑ ℓ ∈ dyadicIoc N,
          if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
          then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a q (v * k * d * ℓ) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ => by
          by_cases hlu : d * ℓ ∈ Finset.Icc L U
          · simp [hlu, hNonzero d hd ℓ hℓ hlu]
          · simp [hlu]
      dsimp only [D, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_tterm_ge2_part2_rewrite hY1pos hV1lt hV2le hK1lt hK2le hLlt hY1leMin]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
        ∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
          then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (v * k * d * ℓ) else 0‖ ≤
      ∑ jD ∈ Finset.range k_D, ∑ jN ∈ Finset.range k_N,
        ‖∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
          then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (v * k * d * ℓ) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_D) (Finset.range k_N)
    (fun q₁ q₂ jD jN =>
      ‖∑ v ∈ dyadicIoc V_sc, ∑ k ∈ dyadicIoc K_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if false then y₁ < (k : ℝ) * (d : ℝ) else True) ∧ (if true then d * ℓ else k * d * ℓ) ∈ Finset.Icc L U
        then (γ' v * η' k * α_d d * ρ ℓ) * apWeightC a (q₁ * q₂) (v * k * d * ℓ) else 0‖)
  calc
    _ ≤ ∑ jD ∈ Finset.range k_D, ∑ _jN ∈ Finset.range k_N, ((C_s4 + 2 * C_ti2) * x / (Real.log x) ^ A_dy) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
        (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jN hjN => hEach jD hjD jN hjN)
    _ = (k_D : ℝ) * (k_N : ℝ) * ((C_s4 + 2 * C_ti2) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s4 + 2 * C_ti2) * x / (Real.log x) ^ A_dy) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hkDle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 12 * (C_s4 + 2 * C_ti2) * x / (Real.log x) ^ A := by
      dsimp [A_dy]; rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma sieveAsymptotic_tterm_ge2_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ V_sc K_sc M_in : ℝ) (V₁ V₂ K₁ K₂ L U : ℕ) (γ η : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ V_sc → V_sc ≤ 2 * z2Param x ε →
        x ^ ((1 : ℝ) / 7) ≤ K_sc → K_sc ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        1 ≤ M_in → x / 64 ≤ V_sc * K_sc * M_in → V_sc * K_sc * M_in ≤ 4 * x →
        ⌊V_sc⌋₊ < V₁ → V₂ ≤ ⌊2 * V_sc⌋₊ →
        ⌊K_sc⌋₊ < K₁ → K₂ ≤ ⌊2 * K_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 1 γ → DivisorBounded 1 η →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ v ∈ Finset.Icc V₁ V₂,
              ∑ k ∈ Finset.Icc K₁ K₂,
                ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
                  ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                    if d * ℓ ∈ Finset.Icc L U
                    then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (v * k * (d * ℓ)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨_, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_ti1, hCti1Pos, hTi1⟩ := TripleBoxes.typeI_smooth_q1q2_le ha hε hA
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (1 : ℝ) / 64 ≤ 4)
  obtain ⟨C_p2, hCp2Pos, x_p2, hxP2_16, hP2⟩ := h5SieveAsymptotic_sieveAsymptotic_tterm_ge2_part2_le ha hε hA
  have hEv : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (2 : ℝ)
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max 16 (max x_p2 x_ev)
  refine ⟨C_ti1 + C_p2, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ V_sc K_sc M_in V₁ V₂ K₁ K₂ L U γ η hx0 hReg hQlo hVsc1 hVscHi hKsc17 hKscHi hMin1 hVKMlo hVKMhi
    hV1lt hV2le hK1lt hK2le hLlt hUle hDivγ hDivη y₁ z₁
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx0
  have hxP2 : x_p2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx0)
  have h2_100 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hKsc1 : 1 ≤ K_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hKsc17
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTriD : ∀ q : ℕ,
      ‖∑ v ∈ Finset.Icc V₁ V₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * ℓ)) else 0‖ ≤
      ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ v ∈ Finset.Icc V₁ V₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
        η k * γ v * apWeightC a q (k * v * ℓ)‖ +
      ‖∑ v ∈ Finset.Icc V₁ V₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * ℓ)) else 0‖ := fun q => by
    have hEq :
        (∑ v ∈ Finset.Icc V₁ V₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if d * ℓ ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * ℓ)) else 0) =
        (∑ k ∈ Finset.Icc K₁ K₂, ∑ v ∈ Finset.Icc V₁ V₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
          η k * γ v * apWeightC a q (k * v * ℓ)) +
        (∑ v ∈ Finset.Icc V₁ V₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
            if d * ℓ ∈ Finset.Icc L U then γ v * η k * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (v * k * (d * ℓ)) else 0) := by
      simp_rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp), Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [one_mul, show buchstabAlpha (z0Param x) z₁ 1 = 1 by simp [buchstabAlpha], Complex.ofReal_one, mul_one]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun ℓ _ => by rw [show v * k * ℓ = k * v * ℓ by ring]; ring
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hr⟩, hlu⟩; exact ⟨hlu, hr⟩
      · rintro ⟨⟨hl, hu⟩, hr⟩; exact ⟨⟨⟨hL1.trans hl, hu⟩, hr⟩, ⟨hl, hu⟩⟩
    rw [hEq]; exact norm_add_le _ _
  have hPart1 :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ v ∈ Finset.Icc V₁ V₂, ∑ ℓ ∈ (Finset.Icc L U).filter (IsRoughGt (z0Param x)),
            η k * γ v * apWeightC a (q₁ * q₂) (k * v * ℓ)‖) ≤
      C_ti1 * x / (Real.log x) ^ A := by
    have hVnhi : V_sc ≤ x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
      have hQ15 : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
        have h := Real.rpow_le_rpow (by nlinarith only [hQ1, hQ2]) hQ11 (by norm_num : (0 : ℝ) ≤ 15 / 8)
        rw [← Real.rpow_mul hxPos.le] at h
        simpa only [show (11 : ℝ) / 21 * (15 / 8) = 55 / 56 by norm_num] using h
      calc V_sc ≤ 2 * x ^ ((3 : ℝ) / 7 + 3 * ε₁) := hVscHi
        _ ≤ x ^ ((1 : ℝ) / 100) * x ^ ((3 : ℝ) / 7 + 3 * ε₁) := mul_le_mul_of_nonneg_right h2_100 (by positivity)
        _ = x ^ ((1 : ℝ) / 100 + 3 / 7 + 3 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((25 : ℝ) / 56 - 16 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x ^ ((10 : ℝ) / 7 - 16 * ε₁) / x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
        _ ≤ x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15
    exact hTi1 x Q₁ Q₂ K_sc V_sc M_in K₁ K₂ V₁ V₂ L U η γ hx16 hReg hQlo hKsc1 (by linarith only [hVsc1]) hMin1
      (by linarith only [hVKMlo, show K_sc * V_sc * M_in = V_sc * K_sc * M_in by ring])
      (by linarith only [hVKMhi, show K_sc * V_sc * M_in = V_sc * K_sc * M_in by ring])
      hKsc17 hKscHi hVnhi hK1lt hK2le hV1lt hV2le hLlt hUle hDivη hDivγ
  have hPart2 := hP2 x Q₁ Q₂ V_sc K_sc M_in V₁ V₂ K₁ K₂ L U γ η hxP2 hReg hQlo hVsc1 hVscHi hKsc17 hKscHi
    hMin1 hVKMlo hVKMhi hV1lt hV2le hK1lt hK2le hLlt hUle hDivγ hDivη
  have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTriD (q₁ * q₂)
  simp only [Finset.sum_add_distrib] at hSum
  linarith only [hSum, hPart1, hPart2, show C_ti1 * x / (Real.log x) ^ A + C_p2 * x / (Real.log x) ^ A =
    (C_ti1 + C_p2) * x / (Real.log x) ^ A by ring]

end
end MaynardReduction.Sieve
