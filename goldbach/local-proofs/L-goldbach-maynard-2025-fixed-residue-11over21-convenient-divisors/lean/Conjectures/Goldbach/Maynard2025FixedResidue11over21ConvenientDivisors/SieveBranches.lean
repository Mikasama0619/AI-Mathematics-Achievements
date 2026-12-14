import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveColumns

/- Adapted from SieveAsymptoticPart2 and Part3 by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
Both dyadic ranges of the larger Buchstab prime and the two divisor
branches use the unconditional rough subinterval estimates, including the
free lower prime threshold, and the private five-factor bound. -/

namespace MaynardReduction.Sieve
open Finset Filter TripleBoxes TripleDispersion TypePrep RoughWindows
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_r0_part2_rewrite
    {a : ℤ} {x y₁ z₁ : ℝ} {L U q : ℕ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hLgeX4 : x / 4 ≤ (L : ℝ)) (hProdLt : y₁ * z₁ < x / 4) :
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
    (∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
          then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0) =
    ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n)
        else 0 := by
  intro k_D k_P k_N α_d π_p ν
  have hSwap :
      (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
      ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
        ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := by
    have h1 : ∀ jD jP : ℕ,
        (∑ jN ∈ Finset.range k_N, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := fun jD jP => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
    have h2 : ∀ jD : ℕ,
        (∑ jP ∈ Finset.range k_P, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
              then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := fun jD => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
    calc _ = ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P,
              ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
                ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                  if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
                  then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => Finset.sum_congr rfl fun jP _ => h1 jD jP
      _ = ∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
                then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => h2 jD
      _ = _ := (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
  rw [hSwap]
  have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    fun p hp => h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubD]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
    rw [← Finset.sum_subset hSubP]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
      have hNoN1 : (if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) 1 ∧ d * p * 1 ∈ Finset.Icc L U
          then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * 1) else 0) = 0 := by
        split_ifs with hc
        · exfalso
          have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
          have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
          have hLleDP : x / 4 ≤ (d : ℝ) * (p : ℝ) :=
            hLgeX4.trans (by exact_mod_cast (show L ≤ d * p by simpa using (Finset.mem_Icc.mp hc.2.2.2).1))
          have h2 := mul_le_mul hdLe hpLe (Nat.cast_nonneg _) hY1pos.le
          linarith only [h2, hLleDP, hProdLt]
        · rfl
      by_cases hU0 : U = 0
      · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        refine (Finset.sum_eq_zero fun n _ => ?_).symm
        have hNotI : n ∉ Finset.Icc 1 0 := by simp
        split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
      · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add, ← Finset.sum_subset hSubN]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
          simp only [α_d, π_p, ν, hdI, hpI, hpPr, hpZ0, and_self, hnI, ↓reduceIte, mul_one]
          by_cases hAll : y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
          · simp only [hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2, and_self, ↓reduceIte]
          · simp only [hAll, ↓reduceIte]
            split_ifs with hA hB
            · exact (hAll ⟨hA.1, hB.1, hB.2, hA.2⟩).elim
            · simp
            · rfl
        · intro n hn hnNot
          have hnGt1 : 1 < n := by
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
            have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
            exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
          have hnNotI : n ∉ Finset.Icc 1 U := fun hm => hnNot (Finset.mem_Ioc.mpr ⟨hnGt1, (Finset.mem_Icc.mp hm).2⟩)
          split_ifs <;> simp only [ν, hnNotI, ↓reduceIte, mul_zero, zero_mul]
    · intro p _ hpNot
      refine Finset.sum_eq_zero fun n _ => ?_
      have hπ0 : π_p p = 0 := by
        dsimp [π_p]; split_ifs with hI hPr
        · exact (hpNot (Finset.mem_filter.mpr ⟨hI, hPr⟩)).elim
        · rfl
        · rfl
      split_ifs <;> simp [hπ0]
  · intro d hd hdNot
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => ?_
    have hdGt1 : 1 < d := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
      have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
      exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
    have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
    split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, zero_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_r0_part2_le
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
            ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_d, hCSWdPos, hSWd⟩ := siegelWalfiszSubinterval_buchstabAlpha_all_P' (by norm_num : (0 : ℝ) < 1 / 300)
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 300)
  let C_SW : ℝ → ℝ := fun A' => max (C_SW_d A') (C_SW_p A')
  have hCSWPos : ∀ A', 0 < C_SW A' := fun A' => lt_of_lt_of_le (hCSWdPos A') (le_max_left _ _)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW A' := fun A' _ => hCSWPos A'
  let A_dy : ℝ := A + 3
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s3, hCs3Pos, x_s3, hxs3_16, hSep3⟩ := h5SieveAsymptotic_sep_prod3_le 1 a A_dy 2 hAdyPos (by norm_num)
  let C_K3 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 1 + 6) + 300⌉₊
  let A_vb : ℝ := A_dy + (3 * C_K3 : ℝ)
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
  let x₀ : ℝ := max x_s3 (max 16 x_ev)
  refine ⟨36 * (C_s3 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hxS3 : x_s3 ≤ x := (le_max_left _ _).trans hx0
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
  obtain ⟨hY1_100, hY1_16, hY1z1, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hZ1ge1 : 1 ≤ z₁ := hY1ge1.trans hY1z1
  have hLgeX4 : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLlo
    linarith only [h1, h2, hx16]
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  have hUle2X : (U : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le (by linarith only [hxPos]))
  have hY1leX : y₁ ≤ x := hY1_16.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x))
  have hZ1leX : z₁ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (show (1 : ℝ) / 7 + 5 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hProdLt : y₁ * z₁ < x / 4 := by
    have h1 : 4 * (y₁ * z₁) < x := by
      calc 4 * (y₁ * z₁) ≤ x ^ ((1 : ℝ) / 300) * (x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁) :=
            mul_le_mul h4_300 (mul_le_mul_of_nonneg_right hY1_16 (by positivity)) (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 300 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) := by
            dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Pos])
        _ = x := Real.rpow_one x
    linarith only [h1]
  let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, _⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 1) le_rfl hCSWPos
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
  have hDivν : DivisorBounded 1 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs <;> simp [hd1]
  let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
  let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  obtain ⟨hDivα, hRoughα, hSWα⟩ := h5SieveAsymptotic_buchstabAlpha_restrict_props (z₁ := z₁) (y₁ := y₁) (C_SW := C_SW)
    le_rfl hx16 hCSWdPos (fun A' => le_max_left _ _) (fun N P' hN3 hN300 hN2x => hSWd x N z₁ P' hx16 hN3 hN300 hN2x)
  obtain ⟨hDivπ, hRoughπ, hSWπ⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := 1) (U_p := ⌊z₁⌋₊) (C_SW := C_SW)
    le_rfl hCSWpPos (fun A' => le_max_right _ _) (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hY1leX)
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hZ1leX)
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 (by linarith only [hUle2X, hxPos])
  have hEach2 : ∀ jD ∈ Finset.range k_D, ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n)
            else 0‖) ≤
      (C_s3 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jD _ jP _ jN _
    let D : ℝ := (2 : ℝ) ^ jD * 1
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N,
        y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U ∧ α_d d ≠ 0 ∧ π_p p ≠ 0
    · obtain ⟨d₀, hd0, p₀, hp0, n₀, hn0, hd0p0, hd0p0n0, hαNe, hπNe⟩ := hNonzero
      have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
      have hp0In : p₀ ∈ Finset.Icc 1 ⌊z₁⌋₊ := by by_contra h; exact hπNe (by simp only [π_p, h, ↓reduceIte])
      have hd0Gt : D < (d₀ : ℝ) := by
        have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
        linarith [Nat.lt_floor_add_one D]
      have hp0Gt : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0Gt : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
      have hp0Le2 : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2 : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
      have hDleZ1 : D ≤ z₁ := hDleY1.trans hY1z1
      have hPleZ1 : P ≤ z₁ := (hp0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity)))).le
      have hY1lt4DP : y₁ < 4 * (D * P) := by
        have h1 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg _) (by linarith only [hD1])
        linarith only [hd0p0, h1, show (2 * D) * (2 * P) = 4 * (D * P) by ring]
      have hMaxDP : x ^ ((1 : ℝ) / 300) ≤ max D P := by
        have hSq : (x ^ ((1 : ℝ) / 300)) ^ 2 ≤ (max D P) ^ 2 := by
          have h1 : (x ^ ((1 : ℝ) / 300)) ^ 2 * 4 ≤ y₁ := by
            calc (x ^ ((1 : ℝ) / 300)) ^ 2 * 4 ≤ (x ^ ((1 : ℝ) / 300)) ^ 2 * x ^ ((1 : ℝ) / 300) :=
                  mul_le_mul_of_nonneg_left h4_300 (by positivity)
              _ = x ^ ((1 : ℝ) / 100) := by
                  rw [sq, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; norm_num
              _ ≤ y₁ := hY1_100
          have h2 : D * P ≤ (max D P) ^ 2 := by
            rw [sq]; exact mul_le_mul (le_max_left D P) (le_max_right D P) (by linarith only [hP1]) (by linarith only [hD1, le_max_left D P])
          linarith only [h1, hY1lt4DP, h2]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith only [hD1, le_max_left D P]) hSq
      have hDPNhi : D * P * N ≤ 2 * x := by
        have h1 : D * P * N < (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) :=
          mul_lt_mul'' (mul_lt_mul'' hd0Gt hp0Gt (by linarith only [hD1]) (by linarith only [hP1])) hn0Gt (by positivity) (by linarith only [hN1])
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0p0n0).2
        linarith only [h1, h2, hUle2X]
      have hDPNlo : x / 32 ≤ D * P * N := by
        have h1 : (L : ℝ) ≤ (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0p0n0).1
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ 8 * (D * P * N) := by
          have h12 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg _) (by linarith only [hD1])
          have h123 := mul_le_mul h12 hn0Le2 (Nat.cast_nonneg _) (by positivity)
          linarith only [h123, show (2 * D) * (2 * P) * (2 * N) = 8 * (D * P * N) by ring]
        linarith only [hLgeX4, h1, h2]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * (D * P) ≤ N * (D * P) := by
          have hDPle : D * P ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁ :=
            mul_le_mul (hDleY1.trans hY1_16) hPleZ1 (by linarith only [hP1]) (by positivity)
          calc x ^ ((1 : ℝ) / 10) * (D * P) ≤ x ^ ((1 : ℝ) / 10) * (x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁) :=
                mul_le_mul_of_nonneg_left hDPle (by positivity)
            _ = x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) := by
                dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x / 32 := by
              rw [le_div_iff₀ (by norm_num)]
              have h32 : (32 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by linarith only [h64_half]
              calc _ ≤ x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left h32 (by positivity)
                _ = x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁) + 1 / 2) := by
                    rw [← Real.rpow_add hxPos]
                _ ≤ x := by
                    simpa only [Real.rpow_one] using
                      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                        (show (1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁) + 1 / 2 ≤ 1 by linarith only [hε1Pos]))
            _ ≤ N * (D * P) := by linarith only [hDPNlo]
        exact le_of_mul_le_mul_right h1 (by nlinarith only [hD1, hP1])
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]
          rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt4DP]
      have hSep := hSep3 x Q₁ Q₂ D P N C_vb y₁ L U true false
        (fun d p n => if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0)
        hxS3 hQ1 hQ2 hQ34 hD1 hP1 hN10 (by linarith only [hDPNhi]) hL1 hCvbPos.le (fun _ => ⟨hY1pos, hMaxDP⟩)
      have hEqBool : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
          ∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
        fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [D, P, N] at hEqBool hSep
      rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hEqBool (q₁ * q₂))]
      refine hSep ?_ ?_
      · intro d hd p hp n hn
        have hdpn1 : 1 ≤ d * p * n := Nat.mul_pos (Nat.mul_pos (by have := (Finset.mem_Ioc.mp hd).1; omega)
          (by have := (Finset.mem_Ioc.mp hp).1; omega)) (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have hd1 : (1 : ℝ) ≤ ((d * p * n).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
        split_ifs
        · rw [norm_mul, norm_mul]
          have h1 : ‖α_d d‖ ≤ 1 := by
            dsimp [α_d]; split_ifs
            · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
            · simp
          have h2 : ‖π_p p‖ ≤ 1 := by dsimp [π_p]; split_ifs <;> simp
          have h3 : ‖ν n‖ ≤ 1 := by dsimp [ν]; split_ifs <;> simp
          calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)
            _ = 1 := by norm_num
            _ ≤ ((d * p * n).divisors.card : ℝ) ^ 1 := by rw [pow_one]; exact hd1
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro D₁ D₂ P₁ P₂ N₁ N₂ hD1_lt hD2le hP1_lt hP2le hN1_lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n)) =
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                then α_d d * one1 e * π_p p * one1 m * ν n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, mul_one]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x D ((1 : ℝ) / 2) P ((1 : ℝ) / 2) N Q₁ Q₂ D₁ D₂ 1 1 P₁ P₂ 1 1 N₁ N₂
          α_d one1 π_p one1 ν true hx16 hReg hQlo (by linarith only [hD1]) le_rfl hP1 le_rfl (by linarith only [hN1])
          hDleZ1 (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hDPNlo, show D * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = D * P * N / 4 by ring])
          (by linarith only [hDPNhi, hxPos, show D * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = D * P * N / 4 by ring])
          hD1_lt hD2le (by norm_num) (by norm_num) hP1_lt hP2le (by norm_num) (by norm_num) hN1_lt hN2le
          hDivα hDivOne hDivπ hDivOne hDivν hRoughα hRoughOne hRoughπ (fun P' => hSWα D P') (hSWOne ((1 : ℝ) / 2)) (hSWπ P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases h1 : y₁ < (d : ℝ) * (p : ℝ)
          · by_cases h2 : d * p * n ∈ Finset.Icc L U
            · by_cases hα : α_d d = 0
              · simp [h1, h2, hα]
              · have hπ : π_p p = 0 := hNonzero d hd p hp n hn h1 h2 hα
                simp [h1, h2, hπ]
            · simp [h1, h2]
          · simp [h1]
      dsimp only [D, P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_r0_part2_rewrite hY1pos (by positivity) hLgeX4 hProdLt]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
      ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_D) (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jD jP jN =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖)
  calc _ ≤ ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach2 jD hjD jP hjP jN hjN)
    _ = (k_D : ℝ) * (k_P : ℝ) * (k_N : ℝ) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (3 * Real.log x) * (4 * Real.log x) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hkDle hkPle (Nat.cast_nonneg _) (by positivity)) hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 36 * (C_s3 + C_vb) * x * ((Real.log x) ^ 3 / (Real.log x) ^ (A + 3)) := by dsimp [A_dy]; ring
    _ ≤ 36 * (C_s3 + C_vb) * x * (1 / (Real.log x) ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
          ← Real.rpow_natCast (Real.log x) 3, ← Real.rpow_add hlogPos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by push_cast; linarith only [hA])
    _ = 36 * (C_s3 + C_vb) * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 1800000 in
lemma h5SieveAsymptotic_sieveAsymptotic_vterm_r0_le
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
            ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC1Pos, x₁, hx1_16, hP1⟩ := sieveAsymptotic_vterm_r0_part1_le ha hε hA
  obtain ⟨C₂, hC2Pos, x₂, hx2_16, hP2⟩ := sieveAsymptotic_vterm_r0_part2_le ha hε hA
  refine ⟨C₁ + C₂, by positivity, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx0
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans hx0
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTriD : ∀ q : ℕ,
      ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0‖ ≤
      ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a q (p * n) else 0‖ +
      ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0‖ := fun q => by
    rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp)]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (congrArg norm ?_)) le_rfl)
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    have hba1 : buchstabAlpha (z0Param x) z₁ 1 = 1 := by simp [buchstabAlpha]
    have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
    simp only [Nat.cast_one, one_mul, hR1, true_and, hba1, Complex.ofReal_one]
  calc
    _ ≤ (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (p * n) else 0‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriD (q₁ * q₂)
    _ ≤ C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A := add_le_add (hP1 x Q₁ Q₂ L U hx1 hReg hQlo hLlo hUhi) (hP2 x Q₁ Q₂ L U hx2 hReg hQlo hLlo hUhi)

    _ = (C₁ + C₂) * x / (Real.log x) ^ A := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_ge1_d1_rewrite
    {a : ℤ} {x y₁ z₁ M_sc M_in : ℝ} {M₁ M₂ L U q : ℕ} {γ : ℕ → ℂ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hM1lt : ⌊M_sc⌋₊ < M₁) (hM2le : M₂ ≤ ⌊2 * M_sc⌋₊)
    (hLlt : ⌊M_in⌋₊ < L) (hZ1leMin : z₁ ≤ M_in) :
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let γ' : ℕ → ℂ := fun u => if u ∈ Finset.Icc M₁ M₂ then γ u else 0
    let π₁ : ℕ → ℂ := fun p =>
      if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0
    (∑ u ∈ Finset.Icc M₁ M₂,
      ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
          then γ u * apWeightC a q (u * (p * n)) else 0) =
    ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
        then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0 := by
  intro k_P k_N γ' π₁ ν
  have hSwapU :
      (∑ jP ∈ Finset.range k_P, ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
        ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          if p * n ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0) =
      ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
        ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          if p * n ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ =>
      (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
  simp only [Bool.false_eq_true, ↓reduceIte, true_and]
  rw [show (∑ jP ∈ Finset.range k_P, ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
        ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          if p * n ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0) =
      ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
        ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0 by
    refine Finset.sum_congr rfl fun jP _ => ?_
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm] at hSwapU
  rw [hSwapU]
  have hSubU : Finset.Icc M₁ M₂ ⊆ dyadicIoc M_sc := fun u hu =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hM2le⟩
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := fun p hp =>
    h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubU]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_subset hSubP]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
      have hNoN1 : (if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) 1 ∧ p * 1 ∈ Finset.Icc L U
          then γ u * apWeightC a q (u * (p * 1)) else 0) = 0 := by
        split_ifs with hc
        · exfalso
          have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
          have hLgt : M_in < (p : ℝ) := by
            have h1 : (⌊M_in⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
              exact_mod_cast (lt_of_lt_of_le hLlt (by simpa using (Finset.mem_Icc.mp hc.2.2).1))
            linarith [Nat.lt_floor_add_one M_in]
          linarith only [hpLe, hLgt, hZ1leMin]
        · rfl
      by_cases hU0 : U = 0
      · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        refine (Finset.sum_eq_zero fun n _ => ?_).symm
        have hNotI : n ∉ Finset.Icc 1 0 := by simp
        split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
      · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add, ← Finset.sum_subset hSubN]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
          have hYiff : y₁ < (p : ℝ) ↔ p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := by
            simp only [Finset.mem_Icc, (Finset.mem_Icc.mp hpI).2, and_true]
            exact ⟨fun h => Nat.succ_le_of_lt ((Nat.floor_lt hY1pos.le).mpr h), fun h => (Nat.floor_lt hY1pos.le).mp (by omega)⟩
          simp only [γ', π₁, ν, hu, hnI, hpPr, hpZ0, and_self, ↓reduceIte, mul_one, ← Nat.mul_assoc]
          by_cases hAll : y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
          · simp only [hAll.1, hAll.2.1, hAll.2.2, hYiff.mp hAll.1, and_self, ↓reduceIte, mul_one]
          · simp only [hAll, ↓reduceIte]
            split_ifs with hLU hR hI
            · exact (hAll ⟨hYiff.mpr hI, hR, hLU⟩).elim
            · simp
            · simp
            · rfl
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
        · exact (hpNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
            (Finset.mem_Icc.mp hI).2⟩, hPr⟩)).elim
        · rfl
        · rfl
      split_ifs <;> simp [hπ0]
  · intro u _ huNot
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => ?_
    split_ifs <;> simp only [γ', huNot, ↓reduceIte, zero_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_ge1_d1_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ M_sc M_in : ℝ) (M₁ M₂ L U : ℕ) (γ : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M_sc → M_sc ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * internalEps ε) →
        1 ≤ M_in → x / 64 ≤ M_sc * M_in → M_sc * M_in ≤ 4 * x →
        ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 2 γ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc M₁ M₂,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
                  then γ u * apWeightC a (q₁ * q₂) (u * (p * n)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 300)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW_p A' := fun A' _ => hCSWpPos A'
  let A_dy : ℝ := A + 2
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s3, hCs3Pos, x_s3, hxs3_16, hSep3⟩ := h5SieveAsymptotic_sep_prod3_le 2 a A_dy 8 hAdyPos (by norm_num)
  let C_K3 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 2 + 6) + 300⌉₊
  let A_vb : ℝ := A_dy + (3 * C_K3 : ℝ)
  have hAvbPos : 0 < A_vb := by dsimp [A_vb]; positivity
  obtain ⟨C_vb, hCvbPos, hVb⟩ := TypePrep.vBounds ha hε hAvbPos (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 1024) (by norm_num : (1 : ℝ) / 1024 ≤ 4) hCSW
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (5 * ε₁) ∧ (2048 : ℝ) ≤ x ^ ((9 : ℝ) / 560) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 5 * ε₁ by positivity)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 560)).eventually_ge_atTop (2048 : ℝ)
    filter_upwards [h1, h2] with x a1 a2; exact ⟨a1, a2⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max x_s3 (max 16 x_ev)
  refine ⟨12 * (C_s3 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ M_sc M_in M₁ M₂ L U γ hx0 hReg hQlo hMsc1 hMscHi hMin1 hMprodLo hMprodHi hM1lt hM2le hLlt hUle hDivγ y₁ z₁
  have hxS3 : x_s3 ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := (le_max_left 16 x_ev).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h8eps, h2048⟩ := hxEv x ((le_max_right 16 x_ev).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hZ1ge1 : 1 ≤ z₁ := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
  have hUle2Min : (U : ℝ) ≤ 2 * M_in := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hMin1]))
  have hUle8x : (U : ℝ) ≤ 8 * x := hUle2Min.trans (by nlinarith only [hMsc1, hMin1, hMprodHi])
  have hZ1leX : ⌊z₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
  have hZ1leMin : z₁ ≤ M_in := by
    have h1 : 64 * (z₁ * M_sc) < x := by
      calc 64 * (z₁ * M_sc) ≤ 64 * (z₁ * (4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMscHi (by positivity)) (by norm_num)
        _ = 256 * (x ^ ((1 : ℝ) / 7 + 5 * ε₁) * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) := by dsimp [z₁, z1Param]; ring
        _ = 256 * x ^ ((23 : ℝ) / 28 + 10 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ ≤ x ^ ((9 : ℝ) / 560) * x ^ ((23 : ℝ) / 28 + 10 * ε₁) :=
            mul_le_mul_of_nonneg_right ((by norm_num : (256 : ℝ) ≤ 2048).trans h2048) (by positivity)
        _ = x ^ ((9 : ℝ) / 560 + (23 / 28 + 10 * ε₁)) := (Real.rpow_add hxPos _ _).symm
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    have h2 : z₁ * M_sc ≤ M_in * M_sc := by linarith only [h1, hMprodLo, mul_comm M_in M_sc]
    exact le_of_mul_le_mul_right h2 (by linarith only [hMsc1])
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hZ1leX
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 hUle8x
  let one1 : ℕ → ℂ := fun d => if d = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, hSWOneP'⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 2) (by norm_num) hCSWpPos
  let γ' : ℕ → ℂ := fun u => if u ∈ Finset.Icc M₁ M₂ then γ u else 0
  let π₁ : ℕ → ℂ := fun p => if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0
  have hDivγ' : DivisorBounded 2 γ' := fun u hu => by dsimp [γ']; split_ifs; exact hDivγ u hu; rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDivν : DivisorBounded 2 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs; rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num); rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hDivπ1, hRoughπ1, hSWπ1⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := ⌊y₁⌋₊ + 1) (U_p := ⌊z₁⌋₊) (C_SW := C_SW_p)
    (by norm_num : (1 : ℝ) ≤ 2) hCSWpPos (fun _ => le_rfl) (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  have hEach : ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
            then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (u * p * n) else 0‖) ≤
      (C_s3 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jP _ jN _
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N, p * n ∈ Finset.Icc L U ∧ π₁ p ≠ 0
    · obtain ⟨p₀, hp0, n₀, hn0, hp0n0, hπNe⟩ := hNonzero
      have hp0In : p₀ ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := by by_contra h; exact hπNe (by simp only [π₁, h, ↓reduceIte])
      have hp0Gt : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0Gt : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hp0Le2 : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2 : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hPleZ1 : P ≤ z₁ := (hp0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity)))).le
      have hY1lt2P : y₁ < 2 * P := by
        have h1 : y₁ < (p₀ : ℝ) := (Nat.floor_lt hY1pos.le).mp (by have := (Finset.mem_Icc.mp hp0In).1; omega)
        linarith only [h1, hp0Le2]
      have hPNhi : P * N ≤ 2 * M_in := by
        have h1 : P * N < (p₀ : ℝ) * (n₀ : ℝ) := mul_lt_mul'' hp0Gt hn0Gt (by linarith only [hP1]) (by linarith only [hN1])
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0n0).2
        linarith only [h1, h2, hUle2Min]
      have hPNlo : M_in / 4 ≤ P * N := by
        have h1 : M_in < (p₀ : ℝ) * (n₀ : ℝ) := by
          have : (⌊M_in⌋₊ : ℝ) + 1 ≤ ((p₀ * n₀ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (Finset.mem_Icc.mp hp0n0).1)
          push_cast at this; linarith [Nat.lt_floor_add_one M_in]
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ 4 * (P * N) := by nlinarith only [hp0Le2, hn0Le2, hP1, hN1]
        linarith only [h1, h2]
      have hMPNhi : M_sc * P * N ≤ 8 * x := by
        have h1 := mul_le_mul_of_nonneg_left hPNhi (show 0 ≤ M_sc by linarith only [hMsc1])
        rw [← mul_assoc] at h1; linarith only [h1, hMprodHi]
      have hMPNlo : x / 256 ≤ M_sc * P * N := by
        have h1 := mul_le_mul_of_nonneg_left hPNlo (show 0 ≤ M_sc by linarith only [hMsc1])
        rw [← mul_assoc] at h1; linarith only [h1, hMprodLo]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * (M_sc * P) ≤ N * (M_sc * P) := by
          have hMP : M_sc * P ≤ 4 * x ^ ((23 : ℝ) / 28 + 10 * ε₁) := by
            calc M_sc * P ≤ (4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) * z₁ := mul_le_mul hMscHi hPleZ1 (by linarith only [hP1]) (by positivity)
              _ = 4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁ + (1 / 7 + 5 * ε₁)) := by dsimp [z₁, z1Param]; rw [mul_assoc, ← Real.rpow_add hxPos]
              _ = 4 * x ^ ((23 : ℝ) / 28 + 10 * ε₁) := by congr 2; ring
          calc x ^ ((1 : ℝ) / 10) * (M_sc * P) ≤ x ^ ((1 : ℝ) / 10) * (4 * x ^ ((23 : ℝ) / 28 + 10 * ε₁)) :=
                mul_le_mul_of_nonneg_left hMP (by positivity)
            _ = 4 * x ^ ((1 : ℝ) / 10 + (23 / 28 + 10 * ε₁)) := by rw [mul_comm 4, ← mul_assoc, ← Real.rpow_add hxPos]; ring
            _ ≤ x / 256 := by
                rw [le_div_iff₀ (by norm_num)]
                have h1024 : (1024 : ℝ) ≤ x ^ ((9 : ℝ) / 560) := (by norm_num : (1024 : ℝ) ≤ 2048).trans h2048
                calc 4 * x ^ ((1 : ℝ) / 10 + (23 / 28 + 10 * ε₁)) * 256
                      = 1024 * x ^ ((1 : ℝ) / 10 + (23 / 28 + 10 * ε₁)) := by ring
                  _ ≤ x ^ ((9 : ℝ) / 560) * x ^ ((1 : ℝ) / 10 + (23 / 28 + 10 * ε₁)) := mul_le_mul_of_nonneg_right h1024 (by positivity)
                  _ = x ^ ((9 : ℝ) / 560 + (1 / 10 + (23 / 28 + 10 * ε₁))) := (Real.rpow_add hxPos _ _).symm
                  _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
            _ ≤ N * (M_sc * P) := by linarith only [hMPNlo, show N * (M_sc * P) = M_sc * P * N by ring]
        exact le_of_mul_le_mul_right h1 (by nlinarith only [hMsc1, hP1])
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]; rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt2P]
      refine hSep3 x Q₁ Q₂ M_sc P N C_vb y₁ L U false true
        (fun u p n => if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0)
        hxS3 hQ1 hQ2 hQ34 hMsc1 hP1 hN10 hMPNhi hL1 hCvbPos.le (fun h => absurd h (by decide)) ?_ ?_
      · intro u hu p hp n hn
        have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
        have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hDivU : (u.divisors.card : ℝ) ≤ ((u * p * n).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.mul_pos hu1 hp1) hn1).ne'
            ⟨p * n, by ring⟩))
        split_ifs
        · rw [norm_mul, norm_mul]
          have h1 : ‖γ' u‖ ≤ ((u * p * n).divisors.card : ℝ) ^ 2 := by
            calc ‖γ' u‖ ≤ (u.divisors.card : ℝ) ^ (2 : ℝ) := hDivγ' u hu1
              _ = (u.divisors.card : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
              _ ≤ ((u * p * n).divisors.card : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hDivU 2
          have h2 : ‖π₁ p‖ ≤ 1 := by dsimp [π₁]; split_ifs <;> simp
          have h3 : ‖ν n‖ ≤ 1 := by dsimp [ν]; split_ifs <;> simp
          calc _ ≤ (((u * p * n).divisors.card : ℝ) ^ 2 * 1) * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)) h3 (norm_nonneg _)
                  (mul_nonneg (sq_nonneg _) zero_le_one)
            _ = _ := by ring
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro U₁ U₂ P₁ P₂ N₁ N₂ hU1lt hU2le hP1lt hP2le hN1lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ u ∈ Finset.Icc U₁ U₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n)) =
            ∑ d ∈ Finset.Icc 1 1, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ u ∈ Finset.Icc U₁ U₂, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                then one1 d * one1 e * π₁ p * γ' u * ν n * apWeightC a q (d * e * p * u * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => ?_
          have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
          simp only [hR1, true_and, show p * u * n = u * p * n by ring]; split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x ((1 : ℝ) / 2) ((1 : ℝ) / 2) P M_sc N Q₁ Q₂ 1 1 1 1 P₁ P₂ U₁ U₂ N₁ N₂
          one1 one1 π₁ γ' ν true hx16 hReg hQlo le_rfl le_rfl hP1 (by linarith only [hMsc1]) (by linarith only [hN1])
          (by linarith only [hZ1ge1]) (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hMPNlo, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * M_sc * N = (M_sc * P * N) / 4 by ring])
          (by linarith only [hMPNhi, hxPos, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * M_sc * N = (M_sc * P * N) / 4 by ring])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP1lt hP2le hU1lt hU2le hN1lt hN2le
          hDivOne hDivOne hDivπ1 hDivγ' hDivν hRoughOne hRoughOne hRoughπ1
          (fun P' => hSWOneP' ((1 : ℝ) / 2) P') (hSWOne ((1 : ℝ) / 2)) (hSWπ1 P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a q (u * p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases hLU : p * n ∈ Finset.Icc L U
          · simp [hLU, hNonzero p hp n hn hLU]
          · simp [hLU]
      dsimp only [P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_ge1_d1_rewrite hY1pos (by positivity) hM1lt hM2le hLlt hZ1leMin]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (u * p * n) else 0‖ ≤
      ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
          then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (u * p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jP jN =>
      ‖∑ u ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if false then y₁ < (u : ℝ) * (p : ℝ) else True) ∧ (if true then p * n else u * p * n) ∈ Finset.Icc L U
        then (if RoughWindows.IsRoughGe (p : ℝ) n then γ' u * π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (u * p * n) else 0‖)
  calc
    _ ≤ ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
        (Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach jP hjP jN hjN)
    _ = (k_P : ℝ) * (k_N : ℝ) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hkPle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 12 * (C_s3 + C_vb) * x / (Real.log x) ^ A := by
      dsimp [A_dy]; rw [Real.rpow_add hlogPos A 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_ge1_dge2_rewrite
    {a : ℤ} {x y₁ z₁ M_sc M_in : ℝ} {M₁ M₂ L U q : ℕ} {γ : ℕ → ℂ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hM1lt : ⌊M_sc⌋₊ < M₁) (hM2le : M₂ ≤ ⌊2 * M_sc⌋₊)
    (hLlt : ⌊M_in⌋₊ < L) (hYZleMin : y₁ * z₁ ≤ M_in) :
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let γ' : ℕ → ℂ := fun u => if u ∈ Finset.Icc M₁ M₂ then γ u else 0
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0
    (∑ u ∈ Finset.Icc M₁ M₂,
      ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * n)) else 0) =
    ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 := by
  intro k_D k_P k_N γ' α_d π_p ν
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hSwap :
      (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0) =
      ∑ u ∈ dyadicIoc M_sc,
        ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
              then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 := by
    have h1 : ∀ jD jP : ℕ,
        (∑ jN ∈ Finset.range k_N, ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
          ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0) =
        ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 := fun jD jP => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
    have h2 : ∀ jD : ℕ,
        (∑ jP ∈ Finset.range k_P, ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
          ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0) =
        ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
              then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 := fun jD => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
    calc _ = ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
              ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
                then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => Finset.sum_congr rfl fun jP _ => h1 jD jP
      _ = ∑ jD ∈ Finset.range k_D, ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U
                then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => h2 jD
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
  rw [hSwap]
  have hSubU : Finset.Icc M₁ M₂ ⊆ dyadicIoc M_sc := fun u hu =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hM2le⟩
  have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := fun p hp =>
    h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubU]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_subset hSubD]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
      rw [← Finset.sum_subset hSubP]
      · refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
        have hNoN1 : (if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) 1 ∧ d * p * 1 ∈ Finset.Icc L U
            then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * 1)) else 0) = 0 := by
          split_ifs with hc
          · exfalso
            have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
            have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
            have hLgt : M_in < (d : ℝ) * (p : ℝ) := by
              have h1 : (⌊M_in⌋₊ : ℝ) + 1 ≤ ((d * p : ℕ) : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le hLlt (by simpa using (Finset.mem_Icc.mp hc.2.2.2).1))
              push_cast at h1; linarith [Nat.lt_floor_add_one M_in]
            have hdpLe : (d : ℝ) * (p : ℝ) ≤ y₁ * z₁ := mul_le_mul hdLe hpLe (Nat.cast_nonneg _) hY1pos.le
            linarith only [hLgt, hdpLe, hYZleMin]
          · rfl
        by_cases hU0 : U = 0
        · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
          refine (Finset.sum_eq_zero fun n _ => ?_).symm
          have hNotI : n ∉ Finset.Icc 1 0 := by simp
          split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
        · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
          rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add, ← Finset.sum_subset hSubN]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
            simp only [γ', α_d, π_p, ν, hu, hdI, hpI, hnI, hpPr, hpZ0, and_self, ↓reduceIte, mul_one,
              show u * (d * p * n) = u * d * p * n by ring]
            by_cases hAll : y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            · simp only [hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2, and_self, ↓reduceIte]
            · simp only [hAll, ↓reduceIte]
              split_ifs with hA hB
              · exact (hAll ⟨hA.1, hB.1, hB.2, hA.2⟩).elim
              · simp
              · rfl
          · intro n hn hnNot
            have hnGt1 : 1 < n := by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
              have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
              exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
            have hnNotI : n ∉ Finset.Icc 1 U := fun hm => hnNot (Finset.mem_Ioc.mpr ⟨hnGt1, (Finset.mem_Icc.mp hm).2⟩)
            split_ifs <;> simp only [ν, hnNotI, ↓reduceIte, mul_zero, zero_mul]
      · intro p _ hpNot
        refine Finset.sum_eq_zero fun n _ => ?_
        have hπ0 : π_p p = 0 := by
          dsimp [π_p]; split_ifs with hI hPr
          · exact (hpNot (Finset.mem_filter.mpr ⟨hI, hPr⟩)).elim
          · rfl
          · rfl
        split_ifs <;> simp [hπ0]
    · intro d hd hdNot
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => ?_
      have hdGt1 : 1 < d := by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
        have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
        exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
      have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
      split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, mul_zero, zero_mul]
  · intro u _ huNot
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => ?_
    split_ifs <;> simp only [γ', huNot, ↓reduceIte, zero_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_vterm_ge1_dge2_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ M_sc M_in : ℝ) (M₁ M₂ L U : ℕ) (γ : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M_sc → M_sc ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * internalEps ε) →
        1 ≤ M_in → x / 64 ≤ M_sc * M_in → M_sc * M_in ≤ 4 * x →
        ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 2 γ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc M₁ M₂,
              ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
                ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                  ∑ n ∈ Finset.Icc 1 U,
                    if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                    then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p * n)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_d, hCSWdPos, hSWd⟩ := siegelWalfiszSubinterval_buchstabAlpha_all_P' (by norm_num : (0 : ℝ) < 1 / 300)
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime (by norm_num : (0 : ℝ) < 1 / 300)
  let C_SW : ℝ → ℝ := fun A' => max (C_SW_d A') (C_SW_p A')
  have hCSWPos : ∀ A', 0 < C_SW A' := fun A' => lt_of_lt_of_le (hCSWdPos A') (le_max_left _ _)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW A' := fun A' _ => hCSWPos A'
  let A_dy : ℝ := A + 3
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s4, hCs4Pos, x_s4, hxs4_16, hSep4⟩ := h5SieveAsymptotic_sep_prod4_le 2 a A_dy 8 hAdyPos (by norm_num)
  let C_K4 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 2 + 8) + 300⌉₊
  let A_vb : ℝ := A_dy + (4 * C_K4 : ℝ)
  have hAvbPos : 0 < A_vb := by dsimp [A_vb]; positivity
  obtain ⟨C_vb, hCvbPos, hVb⟩ := TypePrep.vBounds ha hε hAvbPos (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 1024) (by norm_num : (1 : ℝ) / 1024 ≤ 4) hCSW
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (5 * ε₁) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 300) ∧ (2048 : ℝ) ≤ x ^ ((9 : ℝ) / 560) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 5 * ε₁ by positivity)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 560)).eventually_ge_atTop (2048 : ℝ)
    filter_upwards [h1, h2, h3] with x a1 a2 a3; exact ⟨a1, a2, a3⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max x_s4 (max 16 x_ev)
  refine ⟨36 * (C_s4 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ M_sc M_in M₁ M₂ L U γ hx0 hReg hQlo hMsc1 hMscHi hMin1 hMprodLo hMprodHi hM1lt hM2le hLlt hUle hDivγ y₁ z₁
  have hxS4 : x_s4 ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := (le_max_left 16 x_ev).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h8eps, h4_300, h2048⟩ := hxEv x ((le_max_right 16 x_ev).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, hY1_16, hY1z1, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hZ1ge1 : 1 ≤ z₁ := hY1ge1.trans hY1z1
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
  have hUle2Min : (U : ℝ) ≤ 2 * M_in := (Nat.cast_le.mpr hUle).trans (Nat.floor_le (by linarith only [hMin1]))
  have hUle8x : (U : ℝ) ≤ 8 * x := hUle2Min.trans (by nlinarith only [hMsc1, hMin1, hMprodHi])
  have hY1leX : ⌊y₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hY1_16.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))
  have hZ1leX : ⌊z₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
  have hYZleMin : y₁ * z₁ ≤ M_in := by
    have hYZle : y₁ * z₁ ≤ x ^ ((23 : ℝ) / 112 + 5 * ε₁) := by
      calc y₁ * z₁ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * x ^ ((1 : ℝ) / 7 + 5 * ε₁) :=
            mul_le_mul hY1_16 le_rfl (by positivity) (by positivity)
        _ = x ^ ((23 : ℝ) / 112 - (225 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((23 : ℝ) / 112 + 5 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
    have h1 : 64 * (x ^ ((23 : ℝ) / 112 + 5 * ε₁) * M_sc) < x := by
      calc 64 * (x ^ ((23 : ℝ) / 112 + 5 * ε₁) * M_sc)
            ≤ 64 * (x ^ ((23 : ℝ) / 112 + 5 * ε₁) * (4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMscHi (by positivity)) (by norm_num)
        _ = 256 * (x ^ ((23 : ℝ) / 112 + 5 * ε₁) * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) := by ring
        _ = 256 * x ^ ((99 : ℝ) / 112 + 10 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ ≤ x ^ ((9 : ℝ) / 560) * x ^ ((99 : ℝ) / 112 + 10 * ε₁) :=
              mul_le_mul_of_nonneg_right ((by norm_num : (256 : ℝ) ≤ 2048).trans h2048) (by positivity)
        _ = x ^ ((9 : ℝ) / 560 + (99 / 112 + 10 * ε₁)) := (Real.rpow_add hxPos _ _).symm
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    have h2 : (y₁ * z₁) * M_sc ≤ M_in * M_sc := by
      have h3 := mul_le_mul_of_nonneg_right hYZle (show 0 ≤ M_sc by linarith only [hMsc1])
      linarith only [h1, h3, hMprodLo, mul_comm M_in M_sc]
    exact le_of_mul_le_mul_right h2 (by linarith only [hMsc1])
  let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hY1leX
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 hZ1leX
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 hUle8x
  let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, _⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 2) (by norm_num) hCSWPos
  let γ' : ℕ → ℂ := fun u => if u ∈ Finset.Icc M₁ M₂ then γ u else 0
  let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
  let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0
  have hDivγ' : DivisorBounded 2 γ' := fun u hu => by dsimp [γ']; split_ifs; exact hDivγ u hu; rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDivν : DivisorBounded 2 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs; rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num); rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hDivα, hRoughα, hSWα⟩ := h5SieveAsymptotic_buchstabAlpha_restrict_props (y₁ := y₁) (z₁ := z₁) (C_SW := C_SW)
    (by norm_num : (1 : ℝ) ≤ 2) hx16 hCSWdPos (fun A' => le_max_left _ _)
    (fun N P' hN3 hN300 hN2x => hSWd x N z₁ P' hx16 hN3 hN300 hN2x)
  obtain ⟨hDivπ, hRoughπ, hSWπ⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := 1) (U_p := ⌊z₁⌋₊) (C_SW := C_SW)
    (by norm_num : (1 : ℝ) ≤ 2) hCSWpPos (fun A' => le_max_right _ _)
    (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  have hEach : ∀ jD ∈ Finset.range k_D, ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (u * d * p * n) else 0‖) ≤
      (C_s4 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jD _ jP _ jN _
    let D : ℝ := (2 : ℝ) ^ jD * 1
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N,
        y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U ∧ α_d d ≠ 0 ∧ π_p p ≠ 0
    · obtain ⟨d₀, hd0, p₀, hp0, n₀, hn0, hd0p0Y, hd0p0n0, hαNe, hπNe⟩ := hNonzero
      have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
      have hp0In : p₀ ∈ Finset.Icc 1 ⌊z₁⌋₊ := by by_contra h; exact hπNe (by simp only [π_p, h, ↓reduceIte])
      have hd0Gt : D < (d₀ : ℝ) := by
        have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
        linarith [Nat.lt_floor_add_one D]
      have hp0Gt : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0Gt : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
      have hp0Le2 : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2 : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
      have hDleZ1 : D ≤ z₁ := hDleY1.trans hY1z1
      have hPleZ1 : P ≤ z₁ := (hp0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity)))).le
      have hY1lt4DP : y₁ < 4 * (D * P) := by
        have h1 : (d₀ : ℝ) * (p₀ : ℝ) ≤ 4 * (D * P) := by nlinarith only [hd0Le2, hp0Le2, hD1, hP1]
        linarith only [hd0p0Y, h1]
      have hMaxDP : x ^ ((1 : ℝ) / 300) ≤ max D P := by
        have hSq : (x ^ ((1 : ℝ) / 300)) ^ 2 ≤ (max D P) ^ 2 := by
          have h1 : 4 * (x ^ ((1 : ℝ) / 300)) ^ 2 ≤ y₁ := by
            calc 4 * (x ^ ((1 : ℝ) / 300)) ^ 2 ≤ x ^ ((1 : ℝ) / 300) * (x ^ ((1 : ℝ) / 300)) ^ 2 :=
                  mul_le_mul_of_nonneg_right h4_300 (sq_nonneg _)
              _ = x ^ ((1 : ℝ) / 300) * x ^ ((2 : ℝ) / 300) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 2; push_cast; norm_num
              _ = x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hxPos]; norm_num
              _ ≤ y₁ := hY1_100
          have h2 : D * P ≤ (max D P) ^ 2 := by
            rw [sq]; exact mul_le_mul (le_max_left D P) (le_max_right D P) (by linarith only [hP1]) (by linarith only [hD1, le_max_left D P])
          linarith only [h1, hY1lt4DP, h2]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith only [hD1, le_max_left D P]) hSq
      have hDPNhi : D * P * N ≤ 2 * M_in := by
        have h1 : D * P * N < (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) :=
          mul_lt_mul'' (mul_lt_mul'' hd0Gt hp0Gt (by linarith only [hD1]) (by linarith only [hP1])) hn0Gt (by positivity) (by linarith only [hN1])
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0p0n0).2
        linarith only [h1, h2, hUle2Min]
      have hDPNlo : M_in / 8 ≤ D * P * N := by
        have h1 : M_in < (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) := by
          have : (⌊M_in⌋₊ : ℝ) + 1 ≤ ((d₀ * p₀ * n₀ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hLlt (Finset.mem_Icc.mp hd0p0n0).1)
          push_cast at this; linarith [Nat.lt_floor_add_one M_in]
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ 8 * (D * P * N) := by
          have h12 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg _) (by linarith only [hD1])
          have h123 := mul_le_mul h12 hn0Le2 (Nat.cast_nonneg _) (by positivity)
          linarith only [h123, show (2 * D) * (2 * P) * (2 * N) = 8 * (D * P * N) by ring]
        linarith only [h1, h2]
      have hMDPNhi : M_sc * D * P * N ≤ 8 * x := by
        have h1 := mul_le_mul_of_nonneg_left hDPNhi (show 0 ≤ M_sc by linarith only [hMsc1])
        linarith only [h1, hMprodHi, show M_sc * (D * P * N) = M_sc * D * P * N by ring,
          show M_sc * (2 * M_in) = 2 * (M_sc * M_in) by ring]
      have hMDPNlo : x / 512 ≤ M_sc * D * P * N := by
        have h1 := mul_le_mul_of_nonneg_left hDPNlo (show 0 ≤ M_sc by linarith only [hMsc1])
        linarith only [h1, hMprodLo, show M_sc * (D * P * N) = M_sc * D * P * N by ring,
          show M_sc * (M_in / 8) = (M_sc * M_in) / 8 by ring]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * (M_sc * D * P) ≤ N * (M_sc * D * P) := by
          have hMDP : M_sc * D * P ≤ 4 * x ^ ((99 : ℝ) / 112 - (145 : ℝ) / 16 * ε₁) := by
            have hMD : M_sc * D ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁ + ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁)) := by
              calc M_sc * D ≤ (4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) * x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) :=
                    mul_le_mul hMscHi (hDleY1.trans hY1_16) (by linarith only [hD1]) (by positivity)
                _ = 4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁ + ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁)) := by
                    rw [mul_assoc, ← Real.rpow_add hxPos]
            calc M_sc * D * P ≤ (4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁ + ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁))) * z₁ :=
                  mul_le_mul hMD hPleZ1 (by linarith only [hP1]) (by positivity)
              _ = 4 * x ^ ((99 : ℝ) / 112 - (145 : ℝ) / 16 * ε₁) := by
                  dsimp [z₁, z1Param]; rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          calc x ^ ((1 : ℝ) / 10) * (M_sc * D * P) ≤ x ^ ((1 : ℝ) / 10) * (4 * x ^ ((99 : ℝ) / 112 - (145 : ℝ) / 16 * ε₁)) :=
                mul_le_mul_of_nonneg_left hMDP (by positivity)
            _ = 4 * x ^ ((551 : ℝ) / 560 - (145 : ℝ) / 16 * ε₁) := by
                rw [mul_left_comm, ← Real.rpow_add hxPos]; congr 2; ring
            _ ≤ x / 512 := by
                rw [le_div_iff₀ (by norm_num)]
                calc 4 * x ^ ((551 : ℝ) / 560 - (145 : ℝ) / 16 * ε₁) * 512
                      = 2048 * x ^ ((551 : ℝ) / 560 - (145 : ℝ) / 16 * ε₁) := by ring
                  _ ≤ x ^ ((9 : ℝ) / 560) * x ^ ((551 : ℝ) / 560 - (145 : ℝ) / 16 * ε₁) :=
                      mul_le_mul_of_nonneg_right h2048 (by positivity)
                  _ = x ^ ((9 : ℝ) / 560 + ((551 : ℝ) / 560 - (145 : ℝ) / 16 * ε₁)) := (Real.rpow_add hxPos _ _).symm
                  _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)
            _ ≤ N * (M_sc * D * P) := by linarith only [hMDPNlo, show N * (M_sc * D * P) = M_sc * D * P * N by ring]
        have hMDPpos : 0 < M_sc * D * P := mul_pos (mul_pos (by linarith only [hMsc1]) (by linarith only [hD1])) (by linarith only [hP1])
        exact le_of_mul_le_mul_right h1 hMDPpos
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]; rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt4DP]
      refine hSep4 x Q₁ Q₂ M_sc D P N C_vb y₁ L U true false
        (fun u d p n => if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0)
        hxS4 hQ1 hQ2 hQ34 hMsc1 hD1 hP1 hN10 hMDPNhi hL1 hCvbPos.le (fun _ => ⟨hY1pos, hMaxDP⟩) ?_ ?_
      · intro u hu d hd p hp n hn
        have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hDivU : (u.divisors.card : ℝ) ≤ ((u * d * p * n).divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu1 hd1) hp1) hn1).ne' ⟨d * p * n, by ring⟩))
        split_ifs
        · rw [norm_mul, norm_mul, norm_mul]
          have h1 : ‖γ' u‖ ≤ ((u * d * p * n).divisors.card : ℝ) ^ 2 := by
            calc ‖γ' u‖ ≤ (u.divisors.card : ℝ) ^ (2 : ℝ) := hDivγ' u hu1
              _ = (u.divisors.card : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
              _ ≤ ((u * d * p * n).divisors.card : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hDivU 2
          have h2 : ‖α_d d‖ ≤ 1 := by
            dsimp [α_d]; split_ifs
            · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
            · simp
          have h3 : ‖π_p p‖ ≤ 1 := by dsimp [π_p]; split_ifs <;> simp
          have h4 : ‖ν n‖ ≤ 1 := by dsimp [ν]; split_ifs <;> simp
          calc _ ≤ (((u * d * p * n).divisors.card : ℝ) ^ 2 * 1 * 1) * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)) h3 (norm_nonneg _)
                  (mul_nonneg (sq_nonneg _) zero_le_one))
                  h4 (norm_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) zero_le_one) zero_le_one)
            _ = _ := by ring
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro U₁ U₂ D₁ D₂ P₁ P₂ N₁ N₂ hU1lt hU2le hD1lt hD2le hP1lt hP2le hN1lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ u ∈ Finset.Icc U₁ U₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n)) =
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ u ∈ Finset.Icc U₁ U₂, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                then α_d d * one1 e * π_p p * γ' u * ν n * apWeightC a q (d * e * p * u * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, mul_one]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => ?_
          rw [show d * p * u * n = u * d * p * n by ring]; split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x D ((1 : ℝ) / 2) P M_sc N Q₁ Q₂ D₁ D₂ 1 1 P₁ P₂ U₁ U₂ N₁ N₂
          α_d one1 π_p γ' ν true hx16 hReg hQlo (by linarith only [hD1]) le_rfl hP1 (by linarith only [hMsc1]) (by linarith only [hN1])
          hDleZ1 (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hMDPNlo, show D * (1 / 2) * P * M_sc * N = (M_sc * D * P * N) / 2 by ring])
          (by linarith only [hMDPNhi, show D * (1 / 2) * P * M_sc * N = (M_sc * D * P * N) / 2 by ring])
          hD1lt hD2le (by norm_num) (by norm_num) hP1lt hP2le hU1lt hU2le hN1lt hN2le
          hDivα hDivOne hDivπ hDivγ' hDivν hRoughα hRoughOne hRoughπ (fun P' => hSWα D P') (hSWOne ((1 : ℝ) / 2)) (hSWπ P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a q (u * d * p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases h1 : y₁ < (d : ℝ) * (p : ℝ)
          · by_cases h2 : d * p * n ∈ Finset.Icc L U
            · by_cases hα : α_d d = 0
              · simp [h1, h2, hα]
              · have hπ : π_p p = 0 := hNonzero d hd p hp n hn h1 h2 hα
                simp [h1, h2, hπ]
            · simp [h1, h2]
          · simp [h1]
      dsimp only [D, P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_ge1_dge2_rewrite hY1pos (by positivity) hM1lt hM2le hLlt hYZleMin]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (u * d * p * n) else 0‖ ≤
      ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (u * d * p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_D) (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jD jP jN =>
      ‖∑ u ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n then γ' u * α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (u * d * p * n) else 0‖)
  calc
    _ ≤ ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s4 + C_vb) * x / (Real.log x) ^ A_dy) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
        (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach jD hjD jP hjP jN hjN)
    _ = (k_D : ℝ) * (k_P : ℝ) * (k_N : ℝ) * ((C_s4 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (3 * Real.log x) * (4 * Real.log x) * ((C_s4 + C_vb) * x / (Real.log x) ^ A_dy) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hkDle hkPle (Nat.cast_nonneg _) (by positivity)) hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 36 * (C_s4 + C_vb) * x / (Real.log x) ^ A := by
      dsimp [A_dy]
      rw [Real.rpow_add hlogPos A 3, show (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
      field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring

set_option maxHeartbeats 1800000 in
lemma h5SieveAsymptotic_sieveAsymptotic_vterm_ge1_le
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ M_sc M_in : ℝ) (M₁ M₂ L U : ℕ) (γ : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M_sc → M_sc ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * internalEps ε) →
        1 ≤ M_in → x / 64 ≤ M_sc * M_in → M_sc * M_in ≤ 4 * x →
        ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
        DivisorBounded 2 γ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc M₁ M₂,
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
                ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                  ∑ n ∈ Finset.Icc 1 U,
                    if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                    then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p * n)) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC1Pos, x₁, hx1_16, hD1⟩ := sieveAsymptotic_vterm_ge1_d1_le ha hε hA
  obtain ⟨C₂, hC2Pos, x₂, hx2_16, hD2⟩ := sieveAsymptotic_vterm_ge1_dge2_le ha hε hA
  refine ⟨C₁ + C₂, by positivity, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ M_sc M_in M₁ M₂ L U γ hx0 hReg hQlo hMsc1 hMscHi hMin1 hMprodLo hMprodHi hM1lt hM2le hLlt hUle hDivγ y₁ z₁
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx0
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans hx0
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTri : ∀ q : ℕ,
      ‖∑ u ∈ Finset.Icc M₁ M₂,
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
          ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
              then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * n)) else 0‖ ≤
      ‖∑ u ∈ Finset.Icc M₁ M₂,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
            then γ u * apWeightC a q (u * (p * n)) else 0‖ +
      ‖∑ u ∈ Finset.Icc M₁ M₂,
        ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
          ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
              then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * n)) else 0‖ := fun q => by
    have hEq :
        (∑ u ∈ Finset.Icc M₁ M₂,
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
            ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * n)) else 0) =
        (∑ u ∈ Finset.Icc M₁ M₂,
          ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y₁ < (p : ℝ) ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
              then γ u * apWeightC a q (u * (p * n)) else 0) +
        (∑ u ∈ Finset.Icc M₁ M₂,
          ∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
            ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                then γ u * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (u * (d * p * n)) else 0) := by
      simp_rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp), Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
      have hba1 : buchstabAlpha (z0Param x) z₁ 1 = 1 := by simp [buchstabAlpha]
      have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
      simp only [Nat.cast_one, one_mul, hR1, true_and, hba1, Complex.ofReal_one, mul_one]
    rw [hEq]; exact norm_add_le _ _
  have hB1 := hD1 x Q₁ Q₂ M_sc M_in M₁ M₂ L U γ hx1 hReg hQlo hMsc1 hMscHi hMin1 hMprodLo hMprodHi hM1lt hM2le hLlt hUle hDivγ
  have hB2 := hD2 x Q₁ Q₂ M_sc M_in M₁ M₂ L U γ hx2 hReg hQlo hMsc1 hMscHi hMin1 hMprodLo hMprodHi hM1lt hM2le hLlt hUle hDivγ
  have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri (q₁ * q₂)
  simp only [Finset.sum_add_distrib] at hSum
  linarith only [hSum, hB1, hB2, show C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A = (C₁ + C₂) * x / (Real.log x) ^ A by ring]

end
end MaynardReduction.Sieve
