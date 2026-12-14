import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreeAtoms
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallType

/- Three-prime sieve boundaries and the three distinct V-term cases.
Finite decompositions adapted from ThreePrimes of Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
Here the prime and Buchstab leaves use unconditional interval estimates. -/

namespace MaynardReduction.ThreePrimes
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows TypePrep
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_splitD
    {a : ℤ} {x E_sc M_sc P_k y_k z₁ : ℝ} {L_E U_E L_M U_M L_k U_k : ℕ}
    {β γ : ℕ → ℂ}
    (hyk1 : 1 ≤ y_k) (hykz1 : y_k ≤ z₁) (hz1Ge1 : 1 ≤ z₁) (hPkz1 : z₁ ≤ P_k)
    (hLE : ⌊E_sc⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E_sc⌋₊)
    (hLM : ⌊M_sc⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M_sc⌋₊)
    (hLk : ⌊P_k⌋₊ < L_k) (hLk1 : 1 ≤ L_k) (q : ℕ) :
    let β_I : ℕ → ℂ := fun e => if e ∈ Finset.Icc L_E U_E then β e else 0
    let γ_I : ℕ → ℂ := fun m => if m ∈ Finset.Icc L_M U_M then γ m else 0
    let α_d : ℕ → ℂ := fun d =>
      if d ∈ Finset.Icc 1 ⌊y_k⌋₊ then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0
    let k_D : ℕ := Nat.log 2 ⌊y_k⌋₊ + 1
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U_k + 1
    (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
      ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Icc 1 U_k,
          if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
          then β e * γ m * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * e * p * m * n) else 0) =
    (∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
        ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
             p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0) +
    ((∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P,
      ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
             p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) +
     (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
             IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0)) := by
  intro β_I γ_I α_d k_D k_P k_N
  have hPltLk : P_k < (L_k : ℝ) := by
    have : (⌊P_k⌋₊ : ℝ) + 1 ≤ (L_k : ℝ) := by exact_mod_cast hLk
    linarith [Nat.lt_floor_add_one P_k]
  have hAlphaEq : ∀ d ∈ Finset.Icc 1 ⌊y_k⌋₊, (buchstabAlpha (z0Param x) z₁ d : ℂ) = α_d d := fun d hd => by
    dsimp [α_d]; simp only [hd, ↓reduceIte]
    by_cases hR : IsRoughGt (z0Param x) d
    · simp only [hR, ↓reduceIte]
    · simp only [hR, ↓reduceIte]
      have hZero : buchstabAlpha (z0Param x) z₁ d = 0 := by
        dsimp [buchstabAlpha]; split_ifs with hc
        · exfalso; apply hR; intro p hp hpd
          exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
        · rfl
      rw [hZero]; simp
  have hAlpha1 : buchstabAlpha (z0Param x) z₁ 1 = 1 := by dsimp [buchstabAlpha]; simp
  have hD1noN1 : ∀ p ∈ Finset.Icc 1 ⌊z₁⌋₊, 1 * p * 1 ∉ Finset.Icc L_k U_k := fun p hp hLU => by
    have hpZ1 : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2).trans (Nat.floor_le (by linarith only [hz1Ge1]))
    have hLle : (L_k : ℝ) ≤ (p : ℝ) := by have := (Finset.mem_Icc.mp hLU).1; rw [one_mul, mul_one] at this; exact_mod_cast this
    linarith only [hPltLk, hPkz1, hpZ1, hLle]
  have hSubE : Finset.Icc L_E U_E ⊆ dyadicIoc E_sc := fun e he =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hLE (Finset.mem_Icc.mp he).1, (Finset.mem_Icc.mp he).2.trans hUE⟩
  have hSubM : Finset.Icc L_M U_M ⊆ dyadicIoc M_sc := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hLM (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hUM⟩
  have hFlYk1 : 1 ≤ ⌊y_k⌋₊ := Nat.le_floor hyk1
  have hIccD : Finset.Icc 1 ⌊y_k⌋₊ = insert 1 (Finset.Ioc 1 ⌊y_k⌋₊) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hSubD : Finset.Ioc 1 ⌊y_k⌋₊ ⊆ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    three_rough_Ioc_one ⌊y_k⌋₊
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := fun p hp =>
    three_rough_Ioc_one ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN : Finset.Ioc 1 U_k ⊆ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    three_rough_Ioc_one U_k
  have hD1sum :
      (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U_k,
            if y_k < (1 : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) 1 ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ 1 * p * n ∈ Finset.Icc L_k U_k
            then β e * γ m * (buchstabAlpha (z0Param x) z₁ 1 : ℂ) * apWeightC a q (1 * e * p * m * n) else 0) =
      ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
               p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0 := by
    have hBi : (∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
          ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
            ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
                 p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0) =
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
                 p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0 := by
      calc _ = ∑ jP ∈ _, ∑ e ∈ _, ∑ jN ∈ _, ∑ m ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jP ∈ _, ∑ jN ∈ _, ∑ m ∈ _, _ := Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jP ∈ _, ∑ m ∈ _, ∑ jN ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ m ∈ _, ∑ jP ∈ _, ∑ jN ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)]
          refine Finset.sum_congr rfl fun jP _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
    rw [hBi, ← Finset.sum_subset hSubE]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_subset hSubM]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_subset hSubP]
        · refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
          have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
          have hyIff : y_k < (p : ℝ) ↔ ⌊y_k⌋₊ + 1 ≤ p :=
            ⟨fun h => Nat.succ_le_of_lt ((Nat.floor_lt (by linarith only [hyk1])).mpr h),
             fun h => (Nat.floor_lt (by linarith only [hyk1])).mp (by omega)⟩
          by_cases hUk0 : U_k = 0
          · subst hUk0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
            symm; refine Finset.sum_eq_zero fun n _ => ?_
            have hNot : p * n ∉ Finset.Icc L_k 0 := fun h => by have := (Finset.mem_Icc.mp h).1; have := (Finset.mem_Icc.mp h).2; omega
            simp only [hNot, false_and, ↓reduceIte]
          · have hIccN : Finset.Icc 1 U_k = insert 1 (Finset.Ioc 1 U_k) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
            rw [hIccN, Finset.sum_insert (by simp), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hD1noN1 p hpI h.2.2.2)), zero_add]
            rw [← Finset.sum_subset hSubN]
            · refine Finset.sum_congr rfl fun n _ => ?_
              simp only [β_I, γ_I, he, hm, ↓reduceIte, hAlpha1, Complex.ofReal_one, mul_one, one_mul, hR1, true_and, hpPr, hpZ0, and_true]
              have hPiff : y_k < (p : ℝ) ↔ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ := by
                rw [hyIff]; simp only [Finset.mem_Icc, (Finset.mem_Icc.mp hpI).2, and_true]
              by_cases h1 : p * n ∈ Finset.Icc L_k U_k <;> by_cases h2 : RoughWindows.IsRoughGe (p : ℝ) n <;> by_cases h3 : y_k < (p : ℝ)
              · simp [h1, h2, h3, hPiff.mp h3]
              · simp [h1, h2, h3, mt hPiff.mpr h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
            · intro n hn hnot
              have hnGt1 : 1 < n := by
                obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
                have : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
                exact lt_of_le_of_lt this (Finset.mem_Ioc.mp hj).1
              have hnGtUk : U_k < n := by by_contra hle; exact hnot (Finset.mem_Ioc.mpr ⟨hnGt1, by omega⟩)
              have hNot : p * n ∉ Finset.Icc L_k U_k := fun h => by
                have := (Finset.mem_Icc.mp h).2; nlinarith only [this, hnGtUk, hpPr.two_le]
              simp only [hNot, false_and, ↓reduceIte]
        · intro p _ hnot; refine Finset.sum_eq_zero fun n _ => ?_
          have hNotP : ¬ (p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)) := by
            rintro ⟨hI, hPr, hZ0⟩
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hPr, hZ0⟩)
          split_ifs with hc
          · exact absurd hc.2.2 hNotP
          · rfl
      · intro m _ hmNot
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp only [γ_I, hmNot, ↓reduceIte, mul_zero, zero_mul, ite_self]
    · intro e _ heNot
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp only [β_I, heNot, ↓reduceIte, zero_mul, ite_self]
  have hD2n1sum :
      (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Ioc 1 ⌊y_k⌋₊,
            if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) 1 ∧ d * p * 1 ∈ Finset.Icc L_k U_k
            then β e * γ m * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * e * p * m * 1) else 0) =
      ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P,
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
            if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
               p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0 := by
    have hBi : (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P,
          ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
            ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
              if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
                 p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) =
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
                 p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0 := by
      calc _ = ∑ jD ∈ _, ∑ e ∈ _, ∑ jP ∈ _, ∑ m ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jD ∈ _, ∑ jP ∈ _, ∑ m ∈ _, _ := Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jD ∈ _, ∑ m ∈ _, ∑ jP ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ m ∈ _, ∑ jD ∈ _, ∑ jP ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P), Finset.sum_comm]
          refine Finset.sum_congr rfl fun jP _ => ?_
          have hSwD : (∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
                if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
                   p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) =
              ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
                if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
                   p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0 := by
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          rw [hSwD]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
    rw [hBi, ← Finset.sum_subset hSubE]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_subset hSubM]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_subset hSubP]
        · refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
          rw [← Finset.sum_subset hSubD]
          · refine Finset.sum_congr rfl fun d hd => ?_
            have hdI : d ∈ Finset.Icc 1 ⌊y_k⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
            have hR1 : RoughWindows.IsRoughGe (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
            simp only [β_I, γ_I, he, hm, ↓reduceIte, hAlphaEq d hdI, hpI, hpPr, hpZ0, hR1, mul_one, true_and, and_true]
            by_cases hLU : d * p ∈ Finset.Icc L_k U_k
            · have hyLt : y_k < (d : ℝ) * (p : ℝ) := by
                have h1 : (L_k : ℝ) ≤ (d : ℝ) * (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hLU).1
                linarith only [hykz1, hPkz1, hPltLk, h1]
              by_cases hRd : IsRoughGt (p : ℝ) d
              · simp only [hLU, hyLt, hRd, and_self, ↓reduceIte]; ring
              · simp only [hLU, hyLt, hRd, false_and, and_false, ↓reduceIte]
            · simp [hLU]
          · intro d hd hnot
            have hdGt1 : 1 < d := by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
              have : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
              exact lt_of_le_of_lt this (Finset.mem_Ioc.mp hj).1
            have hdNotI : d ∉ Finset.Icc 1 ⌊y_k⌋₊ := fun hm => hnot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
            split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, zero_mul]
        · intro p _ hnot; refine Finset.sum_eq_zero fun _ _ => ?_
          have hNotP : ¬ (p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)) := fun hc => hnot (Finset.mem_filter.mpr hc)
          split_ifs with hc
          · exact absurd hc.2.2 hNotP
          · rfl
      · intro m _ hmNot
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp only [γ_I, hmNot, ↓reduceIte, mul_zero, zero_mul, ite_self]
    · intro e _ heNot
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp only [β_I, heNot, ↓reduceIte, mul_zero, zero_mul, ite_self]
  have hD2n2sum :
      (∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Ioc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Ioc 1 U_k,
            if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
            then β e * γ m * (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * e * p * m * n) else 0) =
      ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0 := by
    have hBi : (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
          ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
            ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
                 IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0) =
        ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
                   IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0 := by
      have hIn : ∀ jD jP : ℕ,
          (∑ jN ∈ Finset.range k_N, ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
            ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
              if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
                 IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0) =
          ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
                 IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0 := fun jD jP => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
        exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
      simp_rw [hIn]
      calc _ = ∑ jD ∈ _, ∑ e ∈ _, ∑ jP ∈ _, ∑ m ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jD ∈ _, ∑ jP ∈ _, ∑ m ∈ _, _ := Finset.sum_comm
        _ = ∑ e ∈ _, ∑ jD ∈ _, ∑ m ∈ _, ∑ jP ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ _, ∑ m ∈ _, ∑ jD ∈ _, ∑ jP ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P), Finset.sum_comm]
          refine Finset.sum_congr rfl fun jP _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
    rw [hBi, ← Finset.sum_subset hSubE]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_subset hSubM]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_subset hSubP]
        · refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
          rw [← Finset.sum_subset hSubD]
          · refine Finset.sum_congr rfl fun d hd => ?_
            have hdI : d ∈ Finset.Icc 1 ⌊y_k⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
            rw [← Finset.sum_subset hSubN]
            · refine Finset.sum_congr rfl fun n _ => ?_
              simp only [β_I, γ_I, he, hm, ↓reduceIte, hAlphaEq d hdI, hpI, hpPr, hpZ0, and_true]
              by_cases h1 : y_k < (d : ℝ) * (p : ℝ) <;> by_cases h2 : d * p * n ∈ Finset.Icc L_k U_k <;>
                by_cases h3 : IsRoughGt (p : ℝ) d <;> by_cases h4 : RoughWindows.IsRoughGe (p : ℝ) n
              · simp only [h1, h2, h3, h4, and_self, ↓reduceIte]; ring
              all_goals simp [h1, h2, h3, h4]
            · intro n hn hnot
              have hnGt1 : 1 < n := by
                obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
                have : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
                exact lt_of_le_of_lt this (Finset.mem_Ioc.mp hj).1
              have hnGtUk : U_k < n := by by_contra hle; exact hnot (Finset.mem_Ioc.mpr ⟨hnGt1, by omega⟩)
              have hNot : d * p * n ∉ Finset.Icc L_k U_k := fun h => by
                have hU := (Finset.mem_Icc.mp h).2
                have hdp1 : 1 ≤ d * p := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hd).1; omega) hpPr.pos
                nlinarith only [hU, hdp1, hnGtUk]
              simp only [hNot, false_and, and_false, ↓reduceIte]
          · intro d hd hnot; refine Finset.sum_eq_zero fun n _ => ?_
            have hdGt1 : 1 < d := by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
              have : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
              exact lt_of_le_of_lt this (Finset.mem_Ioc.mp hj).1
            have hdNotI : d ∉ Finset.Icc 1 ⌊y_k⌋₊ := fun hm => hnot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
            split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, zero_mul]
        · intro p _ hnot; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          have hNotP : ¬ (p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)) := fun hc => hnot (Finset.mem_filter.mpr hc)
          split_ifs with hc
          · exact absurd hc.2.2.2.2 hNotP
          · rfl
      · intro m _ hmNot
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp only [γ_I, hmNot, ↓reduceIte, mul_zero, zero_mul, ite_self]
    · intro e _ heNot
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp only [β_I, heNot, ↓reduceIte, mul_zero, zero_mul, ite_self]
  simp_rw [hIccD, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Ioc 1 ⌊y_k⌋₊), Finset.sum_add_distrib]
  simp only [Nat.cast_one]
  rw [hD1sum]; congr 1
  by_cases hUk0 : U_k = 0
  · subst hUk0
    have hZero1 : ∀ d p : ℕ, d * p ∉ Finset.Icc L_k 0 := fun d p h => by have := (Finset.mem_Icc.mp h).1; have := (Finset.mem_Icc.mp h).2; omega
    have hZero2 : ∀ d p n : ℕ, d * p * n ∉ Finset.Icc L_k 0 := fun d p n h => by have := (Finset.mem_Icc.mp h).1; have := (Finset.mem_Icc.mp h).2; omega
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, Finset.sum_const_zero]
    symm
    rw [Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun p _ => by simp [hZero1 d p],
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => by simp [hZero2 d p n], add_zero]

  · have hIccN : Finset.Icc 1 U_k = insert 1 (Finset.Ioc 1 U_k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    simp_rw [hIccN, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Ioc 1 U_k), Finset.sum_add_distrib]
    rw [hD2n1sum, hD2n2sum]

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_sum_comm_2_2 {α β γ δ M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (t₁ : Finset γ) (t₂ : Finset δ) (f : α → β → γ → δ → M) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ t₁, ∑ d ∈ t₂, f a b c d) =
    ∑ c ∈ t₁, ∑ d ∈ t₂, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d := by
  calc _ = ∑ a ∈ s₁, ∑ c ∈ t₁, ∑ b ∈ s₂, ∑ d ∈ t₂, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c ∈ t₁, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ t₂, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ t₁, ∑ a ∈ s₁, ∑ d ∈ t₂, ∑ b ∈ s₂, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 3000000 in
private lemma sum_comm_2_3 {α β γ δ ε M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (t₁ : Finset γ) (t₂ : Finset δ) (t₃ : Finset ε) (f : α → β → γ → δ → ε → M) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ t₁, ∑ d ∈ t₂, ∑ e ∈ t₃, f a b c d e) =
    ∑ c ∈ t₁, ∑ d ∈ t₂, ∑ e ∈ t₃, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d e := by
  rw [h5ThreePrimes_sum_comm_2_2 s₁ s₂ t₁ t₂ (fun a b c d => ∑ e ∈ t₃, f a b c d e)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  calc _ = ∑ a ∈ s₁, ∑ e ∈ t₃, ∑ b ∈ s₂, f a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_part1_each_le
    {a : ℤ} {ε A_dyad c₁ c₂ C_vb C_err3 C_err4 x Q₁ Q₂ E_sc M_sc P_k y_k : ℝ}
    {C_SW : ℝ → ℝ} {L_k U_k C_K3 C_K4 C_K5 : ℕ}
    {β_I γ_I one1 π_d1 ν1 : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hCK34 : C_K3 ≤ C_K4) (hCK45 : C_K4 ≤ C_K5)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hEhalf : (1 : ℝ) / 2 ≤ E_sc) (hEz1 : E_sc ≤ z1Param x ε)
    (hM1 : 1 ≤ M_sc) (hz1Ge1 : 1 ≤ z1Param x ε) (_hLk1 : 1 ≤ L_k)
    (hPltLk : P_k < (L_k : ℝ)) (hUk2Pk : (U_k : ℝ) ≤ 2 * P_k)
    (hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k)
    (hBaseLo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y3Param x ε Q₁ Q₂ / 16)
    (hEMPkLo : c₁ * x ≤ E_sc * M_sc * P_k) (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x)
    (hCvbPos : 0 < C_vb) (hCerr3Pos : 0 < C_err3) (_hCerr4Pos : 0 < C_err4)
    (hOne1Def : one1 = fun d => if d = 1 then (1 : ℂ) else 0)
    (hPiDef : π_d1 = fun p => if p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)
    (hNuDef : ν1 = fun _ => (1 : ℂ))
    (hDivOne1 : DivisorBounded 3 one1) (hDivβI : DivisorBounded 3 β_I) (hDivPi : DivisorBounded 3 π_d1)
    (hDivγI : DivisorBounded 1 γ_I) (hDivγI3 : DivisorBounded 3 γ_I) (hDivν1 : DivisorBounded 3 ν1)
    (hRoughOne1 : RoughSupported (z0Param x) one1) (hRoughβI : RoughSupported (z0Param x) β_I) (hRoughPi : RoughSupported (z0Param x) π_d1)
    (hSW1 : ∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ ((1 : ℝ) / 2) → 3 ≤ ((1 : ℝ) / 2) → ((1 : ℝ) / 2) ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW ((1 : ℝ) / 2) (fun d => if RoughWindows.IsRoughGe P' d then one1 d else 0))
    (hSWβI : x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β_I)
    (hSWpi : ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π_d1)
    (hMax2Ge : ∀ A' B' : ℝ, 0 ≤ A' → 0 ≤ B' → P_k / 4 ≤ A' * B' → (Real.log x) ^ C_K5 ≤ max A' B')
    (hMonoExp : ∀ k : ℕ, k ≤ 5 * C_K5 →
      C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)) ≤ C_vb * x / (Real.log x) ^ (A_dyad + ((k : ℕ) : ℝ)))
    (hVb : ∀ (D E P M N : ℝ) (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ) (α β π γ ν : ℕ → ℂ) (strict : Bool),
      16 ≤ x → MaynardModuliRegion x ε Q₁ Q₂ → x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
      (c₁ / 8) * x ≤ D * E * P * M * N → D * E * P * M * N ≤ (2 * c₂) * x →
      ⌊D⌋₊ < D₁ → D₂ ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < E₁ → E₂ ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < P₁ → P₂ ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
      DivisorBounded 3 α → DivisorBounded 3 β → DivisorBounded 3 π → DivisorBounded 3 γ → DivisorBounded 3 ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π →
      (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
      (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E β) →
      (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if (if strict = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β e * π p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)))
    (hSep3 : ∀ (N : Fin 3 → ℝ) (α : (Fin 3 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 3, N i) ≤ 4 * c₂ * x → (Real.log x) ^ C_K3 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 3 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 1 * n 2 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i) else 0‖ ≤
        (C_err3 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 2 * c₂ * x → (Real.log x) ^ C_K4 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 2 * n 3 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad)
    (jP jN : ℕ) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
               p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β_I e * γ_I m * apWeightC a (q₁ * q₂) (e * p * m * n) else 0‖ ≤
      (max C_err3 C_err4 + C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  let z₁ : ℝ := z1Param x ε
  let P_sc : ℝ := (2 : ℝ) ^ jP * 1
  let N_sc : ℝ := (2 : ℝ) ^ jN * 1
  have hP1 : 1 ≤ P_sc := by dsimp [P_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  have hN1 : 1 ≤ N_sc := by dsimp [N_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  by_cases hAct : ∃ p ∈ dyadicIoc P_sc, ∃ n ∈ dyadicIoc N_sc, p * n ∈ Finset.Icc L_k U_k ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊
  · obtain ⟨p₀, hp0, n₀, hn0, hLU0, hp0I⟩ := hAct
    have hp0Gt : P_sc < (p₀ : ℝ) := by
      have h1 : (⌊P_sc⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
      linarith only [h1, Nat.lt_floor_add_one P_sc]
    have hp0Le2 : (p₀ : ℝ) ≤ 2 * P_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
    have hn0Gt : N_sc < (n₀ : ℝ) := by
      have h1 : (⌊N_sc⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
      linarith only [h1, Nat.lt_floor_add_one N_sc]
    have hn0Le2 : (n₀ : ℝ) ≤ 2 * N_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
    have hPz1 : P_sc ≤ z₁ := hp0Gt.le.trans ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0I).2).trans (Nat.floor_le (by linarith only [hz1Ge1])))
    have hYlt2P : y_k < 2 * P_sc := by
      have hyLtP0 : y_k < (p₀ : ℝ) := by
        have h1 : (⌊y_k⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0I).1
        linarith only [h1, Nat.lt_floor_add_one y_k]
      linarith only [hyLtP0, hp0Le2]
    have hPNle : P_sc * N_sc ≤ 2 * P_k := by
      have h1 : (p₀ : ℝ) * (n₀ : ℝ) ≤ 2 * P_k := (by exact_mod_cast (Finset.mem_Icc.mp hLU0).2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ (U_k : ℝ)).trans hUk2Pk
      exact (mul_le_mul hp0Gt.le hn0Gt.le (by linarith only [hN1]) (Nat.cast_nonneg p₀)).trans h1
    have hPNge : P_k / 4 ≤ P_sc * N_sc := by
      have h1 : P_k < (p₀ : ℝ) * (n₀ : ℝ) := hPltLk.trans_le (by exact_mod_cast (Finset.mem_Icc.mp hLU0).1)
      have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ 4 * (P_sc * N_sc) := by
        linarith only [mul_le_mul hp0Le2 hn0Le2 (Nat.cast_nonneg n₀) (by linarith only [hP1]), show (2 * P_sc) * (2 * N_sc) = 4 * (P_sc * N_sc) by ring]
      linarith only [h1, h2]
    have hMax5 : (Real.log x) ^ C_K5 ≤ max P_sc N_sc := hMax2Ge P_sc N_sc (by linarith only [hP1]) (by linarith only [hN1]) hPNge
    have hNlog3 : (Real.log x) ^ C_K3 ≤ max P_sc N_sc := (pow_le_pow_right₀ (by linarith only [hlogGe2]) (hCK34.trans hCK45)).trans hMax5
    have hNlog4 : (Real.log x) ^ C_K4 ≤ max P_sc N_sc := (pow_le_pow_right₀ (by linarith only [hlogGe2]) hCK45).trans hMax5
    have hDEPlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ ((1 : ℝ) / 2) * E_sc * P_sc :=
      hBaseLo.trans (by nlinarith only [hEykLo, hYlt2P, hEhalf])
    have hProdLo : (c₁ / 8) * x ≤ ((1 : ℝ) / 2) * E_sc * P_sc * M_sc * N_sc := by
      have h1 : (1 / 2) * E_sc * M_sc * (P_k / 4) ≤ (1 / 2) * E_sc * M_sc * (P_sc * N_sc) := mul_le_mul_of_nonneg_left hPNge (by positivity)
      linarith only [h1, hEMPkLo, show (1 : ℝ) / 2 * E_sc * M_sc * (P_k / 4) = (E_sc * M_sc * P_k) / 8 by ring,
        show (1 : ℝ) / 2 * E_sc * P_sc * M_sc * N_sc = (1 : ℝ) / 2 * E_sc * M_sc * (P_sc * N_sc) by ring]
    have hProdHi : ((1 : ℝ) / 2) * E_sc * P_sc * M_sc * N_sc ≤ 2 * c₂ * x := by
      have hc2xnn : 0 ≤ c₂ * x := (mul_nonneg (mul_nonneg (by linarith only [hEhalf]) (by linarith only [hM1])) (by nlinarith only [hPNle, hP1, hN1])).trans hEMPkHi
      have h1 : (1 / 2) * E_sc * M_sc * (P_sc * N_sc) ≤ (1 / 2) * E_sc * M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hPNle (by positivity)
      linarith only [h1, hEMPkHi, show (1 : ℝ) / 2 * E_sc * M_sc * (2 * P_k) = E_sc * M_sc * P_k by ring,
        show (1 : ℝ) / 2 * E_sc * P_sc * M_sc * N_sc = (1 : ℝ) / 2 * E_sc * M_sc * (P_sc * N_sc) by ring, hc2xnn]
    have hVbCall : ∀ (E₁ E₂ M₁ M₂ P₁ P₂ N₁ N₂ : ℕ),
        ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ → ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ → ⌊N_sc⌋₊ < N₁ → N₂ ≤ ⌊2 * N_sc⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then β_I e * γ_I m * apWeightC a (q₁ * q₂) (e * p * m * n) else 0‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)) := by
      intro E₁ E₂ M₁ M₂ P₁ P₂ N₁ N₂ hE1' hE2' hM1' hM2' hP1' hP2' hN1' hN2'
      have hVb1 := hVb ((1 : ℝ) / 2) E_sc P_sc M_sc N_sc 1 1 E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂
        one1 β_I π_d1 γ_I ν1 true hx16 hReg hQlo le_rfl hEhalf hP1 (by linarith only [hM1]) (by linarith only [hN1])
        (by linarith only [hz1Ge1]) hEz1 hPz1 hDEPlo hProdLo hProdHi
        (by rw [Nat.floor_eq_zero.mpr (by norm_num)]; omega) (by rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
        hE1' hE2' hP1' hP2' hM1' hM2' hN1' hN2'
        hDivOne1 hDivβI hDivPi hDivγI3 hDivν1 hRoughOne1 hRoughβI hRoughPi hSW1 hSWβI (hSWpi P_sc)
      have hRewriteVb : ∀ q : ℕ,
          (∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0) =
          ∑ d ∈ Finset.Icc 1 1, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if (if true = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then one1 d * β_I e * π_d1 p * γ_I m * ν1 n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
        rw [Finset.Icc_self, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
        simp only [↓reduceIte, hR1, true_and, hOne1Def, hNuDef, hPiDef, one_mul, mul_one]
        dsimp only [z₁]
        by_cases h1 : RoughWindows.IsRoughGe (p : ℝ) n <;> by_cases h2 : p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ <;>
          by_cases h3 : p.Prime ∧ z0Param x < (p : ℝ) <;> simp [h1, h2, h3]
      simp_rw [hRewriteVb]; exact hVb1
    exact h5ThreePrimes_threePrimes_vterm_d1_piece_le (C_vb := C_vb) (C_err3 := C_err3) (C_err4 := C_err4)
      hx16 hEsc hM1 hP1 hN1 hEMPkHi hPNle hNlog3 hNlog4 hDivβI hDivγI
      (fun hEeq M₁ M₂ P₁ P₂ N₁ N₂ hM1' hM2' hP1' hP2' hN1' hN2' => by
        have h1 := (hVbCall 1 1 M₁ M₂ P₁ P₂ N₁ N₂
          (by rw [hEeq, Nat.floor_eq_zero.mpr (by norm_num)]; omega)
          (by rw [hEeq, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
          hM1' hM2' hP1' hP2' hN1' hN2').trans (hMonoExp (3 * C_K3) (by omega))
        simpa only [Finset.Icc_self, Finset.sum_singleton] using h1)
      (fun E₁ E₂ M₁ M₂ P₁ P₂ N₁ N₂ hE1' hE2' hM1' hM2' hP1' hP2' hN1' hN2' =>
        (hVbCall E₁ E₂ M₁ M₂ P₁ P₂ N₁ N₂ hE1' hE2' hM1' hM2' hP1' hP2' hN1' hN2').trans (hMonoExp (4 * C_K4) (by omega)))
      hSep3 hSep4
  · push Not at hAct
    have hZero : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
          if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
             p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then β_I e * γ_I m * apWeightC a q (e * p * m * n) else 0) = 0 := fun q =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
        split_ifs with hc
        · exact absurd hc.2.2.1 (hAct p hp n hn hc.1)
        · rfl
    dsimp only [z₁, P_sc, N_sc] at hZero
    simp_rw [hZero, norm_zero, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg (by positivity) hxPos.le) (Real.rpow_nonneg hlogPos.le A_dyad)

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_part2a_each_le
    {a : ℤ} {ε A_dyad c₁ c₂ C_vb C_err3 C_err4 x Q₁ Q₂ E_sc M_sc P_k y_k : ℝ}
    {C_SW : ℝ → ℝ} {L_k U_k C_K3 C_K4 C_K5 : ℕ}
    {α_d β_I γ_I one1 π_d2 : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hCK34 : C_K3 ≤ C_K4) (hCK45 : C_K4 ≤ C_K5)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hEhalf : (1 : ℝ) / 2 ≤ E_sc) (hEz1 : E_sc ≤ z1Param x ε)
    (hM1 : 1 ≤ M_sc) (hz1Ge1 : 1 ≤ z1Param x ε) (hPkz1 : z1Param x ε ≤ P_k)
    (hyk1 : 1 ≤ y_k) (hykz1 : y_k ≤ z1Param x ε) (_hLk1 : 1 ≤ L_k)
    (hPltLk : P_k < (L_k : ℝ)) (hUk2Pk : (U_k : ℝ) ≤ 2 * P_k)
    (hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k)
    (hBaseLo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y3Param x ε Q₁ Q₂ / 16)
    (hEMPkLo : c₁ * x ≤ E_sc * M_sc * P_k) (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x)
    (hCvbPos : 0 < C_vb) (hCerr3Pos : 0 < C_err3) (_hCerr4Pos : 0 < C_err4)
    (hAlphaOut : ∀ d, d ∉ Finset.Icc 1 ⌊y_k⌋₊ → α_d d = 0)
    (hOne1Def : one1 = fun d => if d = 1 then (1 : ℂ) else 0)
    (hPiDef : π_d2 = fun p => if p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)
    (hαd1 : ∀ d, ‖α_d d‖ ≤ 1) (hDivαd : DivisorBounded 3 α_d) (hDivβI : DivisorBounded 3 β_I)
    (hDivPi : DivisorBounded 3 π_d2) (hDivγI : DivisorBounded 1 γ_I) (hDivγI3 : DivisorBounded 3 γ_I)
    (hDivOne1 : DivisorBounded 3 one1)
    (hRoughαd : RoughSupported (z0Param x) α_d) (hRoughβI : RoughSupported (z0Param x) β_I) (hRoughPi : RoughSupported (z0Param x) π_d2)
    (hSWαd : ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α_d d else 0))
    (hSWβI : x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β_I)
    (hSWpi : ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π_d2)
    (hMax2Ge : ∀ A' B' : ℝ, 0 ≤ A' → 0 ≤ B' → P_k / 4 ≤ A' * B' → (Real.log x) ^ C_K5 ≤ max A' B')
    (hMonoExp : ∀ k : ℕ, k ≤ 5 * C_K5 →
      C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)) ≤ C_vb * x / (Real.log x) ^ (A_dyad + ((k : ℕ) : ℝ)))
    (hVb : ∀ (D E P M N : ℝ) (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ) (α β π γ ν : ℕ → ℂ) (strict : Bool),
      16 ≤ x → MaynardModuliRegion x ε Q₁ Q₂ → x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
      (c₁ / 8) * x ≤ D * E * P * M * N → D * E * P * M * N ≤ (2 * c₂) * x →
      ⌊D⌋₊ < D₁ → D₂ ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < E₁ → E₂ ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < P₁ → P₂ ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
      DivisorBounded 3 α → DivisorBounded 3 β → DivisorBounded 3 π → DivisorBounded 3 γ → DivisorBounded 3 ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π →
      (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
      (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E β) →
      (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if (if strict = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β e * π p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)))
    (hSep3 : ∀ (N : Fin 3 → ℝ) (α : (Fin 3 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 3, N i) ≤ 4 * c₂ * x → (Real.log x) ^ C_K3 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 3 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((3 * C_K3 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 1 * n 2 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i) else 0‖ ≤
        (C_err3 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 2 * c₂ * x → (Real.log x) ^ C_K4 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 2 * n 3 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad)
    (jD jP : ℕ) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
            if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
               p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a (q₁ * q₂) (d * e * p * m * 1) else 0‖ ≤
      (max C_err3 C_err4 + C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  let z₁ : ℝ := z1Param x ε
  let D_sc : ℝ := (2 : ℝ) ^ jD * 1
  let P_sc : ℝ := (2 : ℝ) ^ jP * 1
  have hD1 : 1 ≤ D_sc := by dsimp [D_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P_sc := by dsimp [P_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  by_cases hAct : ∃ d ∈ dyadicIoc D_sc, ∃ p ∈ dyadicIoc P_sc, d ∈ Finset.Icc 1 ⌊y_k⌋₊ ∧ d * p ∈ Finset.Icc L_k U_k ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊
  · obtain ⟨d₀, hd0, p₀, hp0, hd0I, hLU0, hp0I⟩ := hAct
    have hd0Gt : D_sc < (d₀ : ℝ) := by
      have h1 : (⌊D_sc⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
      linarith [Nat.lt_floor_add_one D_sc]
    have hd0Le2 : (d₀ : ℝ) ≤ 2 * D_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
    have hp0Gt : P_sc < (p₀ : ℝ) := by
      have h1 : (⌊P_sc⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
      linarith [Nat.lt_floor_add_one P_sc]
    have hp0Le2 : (p₀ : ℝ) ≤ 2 * P_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
    have hDz1 : D_sc ≤ z₁ := hd0Gt.le.trans (((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0I).2).trans (Nat.floor_le (by linarith only [hyk1]))).trans hykz1)
    have hPz1 : P_sc ≤ z₁ := hp0Gt.le.trans ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0I).2).trans (Nat.floor_le (by linarith only [hz1Ge1])))
    have hDPle : D_sc * P_sc ≤ 2 * P_k := by
      have h1 : (d₀ : ℝ) * (p₀ : ℝ) ≤ 2 * P_k := (by exact_mod_cast (Finset.mem_Icc.mp hLU0).2 : (d₀ : ℝ) * (p₀ : ℝ) ≤ (U_k : ℝ)).trans hUk2Pk
      exact (mul_le_mul hd0Gt.le hp0Gt.le (by linarith only [hP1]) (Nat.cast_nonneg d₀)).trans h1
    have hDPge : P_k / 4 ≤ D_sc * P_sc := by
      have h1 : P_k < (d₀ : ℝ) * (p₀ : ℝ) := hPltLk.trans_le (by exact_mod_cast (Finset.mem_Icc.mp hLU0).1)
      have h2 : (d₀ : ℝ) * (p₀ : ℝ) ≤ 4 * (D_sc * P_sc) := by
        linarith only [mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg p₀) (by linarith only [hD1]), show (2 * D_sc) * (2 * P_sc) = 4 * (D_sc * P_sc) by ring]
      linarith only [h1, h2]
    have hYlt4DP : y_k ≤ 4 * D_sc * P_sc := by linarith only [hykz1, hPkz1, hDPge]
    have hMax5 : (Real.log x) ^ C_K5 ≤ max D_sc P_sc := hMax2Ge D_sc P_sc (by linarith only [hD1]) (by linarith only [hP1]) hDPge
    have hDPlog3 : (Real.log x) ^ C_K3 ≤ max D_sc P_sc := (pow_le_pow_right₀ (by linarith only [hlogGe2]) (hCK34.trans hCK45)).trans hMax5
    have hDPlog4 : (Real.log x) ^ C_K4 ≤ max D_sc P_sc := (pow_le_pow_right₀ (by linarith only [hlogGe2]) hCK45).trans hMax5
    have hDEPlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D_sc * E_sc * P_sc :=
      hBaseLo.trans (by nlinarith only [hEykLo, hYlt4DP, hEhalf])
    have hProdLo : (c₁ / 8) * x ≤ D_sc * E_sc * P_sc * M_sc * ((1 : ℝ) / 2) := by
      have h1 : (1 / 2) * E_sc * M_sc * (P_k / 4) ≤ (1 / 2) * E_sc * M_sc * (D_sc * P_sc) := mul_le_mul_of_nonneg_left hDPge (by positivity)
      linarith only [h1, hEMPkLo, show (1 : ℝ) / 2 * E_sc * M_sc * (P_k / 4) = (E_sc * M_sc * P_k) / 8 by ring,
        show D_sc * E_sc * P_sc * M_sc * ((1 : ℝ) / 2) = (1 : ℝ) / 2 * E_sc * M_sc * (D_sc * P_sc) by ring]
    have hProdHi : D_sc * E_sc * P_sc * M_sc * ((1 : ℝ) / 2) ≤ 2 * c₂ * x := by
      have hc2xnn : 0 ≤ c₂ * x := (mul_nonneg (mul_nonneg (by linarith only [hEhalf]) (by linarith only [hM1])) (by linarith only [hz1Ge1, hPkz1])).trans hEMPkHi
      have h1 : (1 / 2) * E_sc * M_sc * (D_sc * P_sc) ≤ (1 / 2) * E_sc * M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hDPle (by positivity)
      linarith only [h1, hEMPkHi, show (1 : ℝ) / 2 * E_sc * M_sc * (2 * P_k) = E_sc * M_sc * P_k by ring,
        show D_sc * E_sc * P_sc * M_sc * ((1 : ℝ) / 2) = (1 : ℝ) / 2 * E_sc * M_sc * (D_sc * P_sc) by ring, hc2xnn]
    have hVbCall : ∀ (E₁ E₂ M₁ M₂ D₁ D₂ P₁ P₂ : ℕ),
        ⌊E_sc⌋₊ < E₁ → E₂ ≤ ⌊2 * E_sc⌋₊ → ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
        ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ → ⌊P_sc⌋₊ < P₁ → P₂ ≤ ⌊2 * P_sc⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂,
              if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a (q₁ * q₂) (d * e * p * m * 1) else 0‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)) := by
      intro E₁ E₂ M₁ M₂ D₁ D₂ P₁ P₂ hE1' hE2' hM1' hM2' hD1' hD2' hP1' hP2'
      have hVb1 := hVb D_sc E_sc P_sc M_sc ((1 : ℝ) / 2) D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ 1 1
        α_d β_I π_d2 γ_I one1 true hx16 hReg hQlo (by linarith only [hD1]) hEhalf hP1 (by linarith only [hM1]) le_rfl
        hDz1 hEz1 hPz1 hDEPlo hProdLo hProdHi hD1' hD2' hE1' hE2' hP1' hP2' hM1' hM2'
        (by rw [Nat.floor_eq_zero.mpr (by norm_num)]; omega) (by rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
        hDivαd hDivβI hDivPi hDivγI3 hDivOne1 hRoughαd hRoughβI hRoughPi (hSWαd D_sc) hSWβI (hSWpi P_sc)
      have hRewriteVb : ∀ q : ℕ,
          (∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂,
            if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) =
          ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc 1 1,
            if (if true = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α_d d * β_I e * π_d2 p * γ_I m * one1 n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
        have hSw : (∑ e ∈ Finset.Icc E₁ E₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂,
              if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) =
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂,
              if IsRoughGt (p : ℝ) d ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
              then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0 := by
          calc _ = ∑ e ∈ _, ∑ d ∈ _, ∑ m ∈ _, ∑ p ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ d ∈ _, ∑ e ∈ _, ∑ m ∈ _, ∑ p ∈ _, _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hSw]; simp_rw [Finset.Icc_self, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
        have hR1 : RoughWindows.IsRoughGe (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
        simp only [↓reduceIte, hR1, and_true, hOne1Def, hPiDef, mul_one]
        dsimp only [z₁]
        by_cases h1 : IsRoughGt (p : ℝ) d <;> by_cases h2 : p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ <;>
          by_cases h3 : p.Prime ∧ z0Param x < (p : ℝ) <;> simp [h1, h2, h3]
      simp_rw [hRewriteVb]; exact hVb1
    exact h5ThreePrimes_threePrimes_vterm_dge2_n1_piece_le (C_vb := C_vb) (C_err3 := C_err3) (C_err4 := C_err4)
      hx16 hEsc hM1 hD1 hP1 hEMPkHi hDPle hDPlog3 hDPlog4 hαd1 hDivβI hDivγI
      (fun hEeq M₁ M₂ D₁ D₂ P₁ P₂ hM1' hM2' hD1' hD2' hP1' hP2' => by
        have h1 := (hVbCall 1 1 M₁ M₂ D₁ D₂ P₁ P₂
          (by rw [hEeq, Nat.floor_eq_zero.mpr (by norm_num)]; omega)
          (by rw [hEeq, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
          hM1' hM2' hD1' hD2' hP1' hP2').trans (hMonoExp (3 * C_K3) (by omega))
        simpa only [Finset.Icc_self, Finset.sum_singleton] using h1)
      (fun E₁ E₂ M₁ M₂ D₁ D₂ P₁ P₂ hE1' hE2' hM1' hM2' hD1' hD2' hP1' hP2' =>
        (hVbCall E₁ E₂ M₁ M₂ D₁ D₂ P₁ P₂ hE1' hE2' hM1' hM2' hD1' hD2' hP1' hP2').trans (hMonoExp (4 * C_K4) (by omega)))
      hSep3 hSep4
  · push Not at hAct
    have hZero : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc, ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc,
          if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
             p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
          then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * 1) else 0) = 0 := fun q =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun p hp => by
        by_cases hdI : d ∈ Finset.Icc 1 ⌊y_k⌋₊
        · split_ifs with hc
          · exact absurd hc.2.2.1 (hAct d hd p hp hdI hc.1)
          · rfl
        · split_ifs <;> simp only [hAlphaOut d hdI, zero_mul]
    dsimp only [z₁, D_sc, P_sc] at hZero
    simp_rw [hZero, norm_zero, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg (by positivity) hxPos.le) (Real.rpow_nonneg hlogPos.le A_dyad)

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_part2b_each_le
    {a : ℤ} {ε A_dyad c₁ c₂ C_vb C_err4 C_err5 x Q₁ Q₂ E_sc M_sc P_k y_k : ℝ}
    {C_SW : ℝ → ℝ} {L_k U_k C_K4 C_K5 : ℕ}
    {α_d β_I γ_I π_d2 ν1 : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hCK45 : C_K4 ≤ C_K5)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hEhalf : (1 : ℝ) / 2 ≤ E_sc) (hEz1 : E_sc ≤ z1Param x ε)
    (hM1 : 1 ≤ M_sc) (hz1Ge1 : 1 ≤ z1Param x ε)
    (hyk1 : 1 ≤ y_k) (hykz1 : y_k ≤ z1Param x ε) (hLk1 : 1 ≤ L_k)
    (hPltLk : P_k < (L_k : ℝ)) (hUk2Pk : (U_k : ℝ) ≤ 2 * P_k)
    (hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k)
    (hBaseLo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y3Param x ε Q₁ Q₂ / 16)
    (hEMPkLo : c₁ * x ≤ E_sc * M_sc * P_k) (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x)
    (hCvbPos : 0 < C_vb) (hCerr4Pos : 0 < C_err4) (hCerr5Pos : 0 < C_err5)
    (hAlphaOut : ∀ d, d ∉ Finset.Icc 1 ⌊y_k⌋₊ → α_d d = 0)
    (hPiDef : π_d2 = fun p => if p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)
    (hNuDef : ν1 = fun _ => (1 : ℂ))
    (hαd1 : ∀ d, ‖α_d d‖ ≤ 1) (hDivαd : DivisorBounded 3 α_d) (hDivβI : DivisorBounded 3 β_I)
    (hDivPi : DivisorBounded 3 π_d2) (hDivγI : DivisorBounded 1 γ_I) (hDivγI3 : DivisorBounded 3 γ_I)
    (hDivν1 : DivisorBounded 3 ν1)
    (hRoughαd : RoughSupported (z0Param x) α_d) (hRoughβI : RoughSupported (z0Param x) β_I) (hRoughPi : RoughSupported (z0Param x) π_d2)
    (hSWαd : ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α_d d else 0))
    (hSWβI : x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β_I)
    (hSWpi : ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π_d2)
    (hMax3Ge : ∀ A' B' C' : ℝ, 0 ≤ A' → 0 ≤ B' → 0 ≤ C' → P_k / 8 ≤ A' * B' * C' → (Real.log x) ^ C_K5 ≤ max (max A' B') C')
    (hVb : ∀ (D E P M N : ℝ) (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ) (α β π γ ν : ℕ → ℂ) (strict : Bool),
      16 ≤ x → MaynardModuliRegion x ε Q₁ Q₂ → x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
      (c₁ / 8) * x ≤ D * E * P * M * N → D * E * P * M * N ≤ (2 * c₂) * x →
      ⌊D⌋₊ < D₁ → D₂ ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < E₁ → E₂ ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < P₁ → P₂ ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
      DivisorBounded 3 α → DivisorBounded 3 β → DivisorBounded 3 π → DivisorBounded 3 γ → DivisorBounded 3 ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π →
      (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
      (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E β) →
      (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if (if strict = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β e * π p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ)))
    (hSep4 : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (max (N 1) (N 2)) (N 3) → (Real.log x) ^ C_K4 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 1 : ℝ) * (n 2 : ℝ) ∧ n 1 * n 2 * n 3 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ A_dyad)
    (hSep5 : ∀ (N : Fin 5 → ℝ) (α : (Fin 5 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 5, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K5 ≤ max (max (N 2) (N 3)) (N 4) → (Real.log x) ^ C_K5 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 5, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 5 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖ ≤
          C_vb * x / (Real.log x) ^ (A_dyad + ((5 * C_K5 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 2 : ℝ) * (n 3 : ℝ) ∧ n 2 * n 3 * n 4 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i) else 0‖ ≤
        (C_err5 + C_vb) * x / (Real.log x) ^ A_dyad)
    (jD jP jN : ℕ) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (max C_err4 C_err5 + 4 * C_vb) * x / (Real.log x) ^ A_dyad := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  let z₁ : ℝ := z1Param x ε
  let D_sc : ℝ := (2 : ℝ) ^ jD * 1
  let P_sc : ℝ := (2 : ℝ) ^ jP * 1
  let N_sc : ℝ := (2 : ℝ) ^ jN * 1
  have hD1 : 1 ≤ D_sc := by dsimp [D_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P_sc := by dsimp [P_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  have hN1 : 1 ≤ N_sc := by dsimp [N_sc]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
  by_cases hAct : ∃ d ∈ dyadicIoc D_sc, ∃ p ∈ dyadicIoc P_sc, ∃ n ∈ dyadicIoc N_sc,
      d ∈ Finset.Icc 1 ⌊y_k⌋₊ ∧ y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊
  · obtain ⟨d₀, hd0, p₀, hp0, n₀, hn0, hd0I, hyLt0, hLU0, hp0I⟩ := hAct
    have hd0Gt : D_sc < (d₀ : ℝ) := by
      have h1 : (⌊D_sc⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
      linarith [Nat.lt_floor_add_one D_sc]
    have hd0Le2 : (d₀ : ℝ) ≤ 2 * D_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
    have hp0Gt : P_sc < (p₀ : ℝ) := by
      have h1 : (⌊P_sc⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
      linarith [Nat.lt_floor_add_one P_sc]
    have hp0Le2 : (p₀ : ℝ) ≤ 2 * P_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
    have hn0Gt : N_sc < (n₀ : ℝ) := by
      have h1 : (⌊N_sc⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
      linarith [Nat.lt_floor_add_one N_sc]
    have hn0Le2 : (n₀ : ℝ) ≤ 2 * N_sc := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
    have hDz1 : D_sc ≤ z₁ := hd0Gt.le.trans (((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0I).2).trans (Nat.floor_le (by linarith only [hyk1]))).trans hykz1)
    have hPz1 : P_sc ≤ z₁ := hp0Gt.le.trans ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0I).2).trans (Nat.floor_le (by linarith only [hz1Ge1])))
    have hYlt4DP : y_k < 4 * D_sc * P_sc := by
      have h1 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg p₀) (by linarith only [hD1])
      linarith only [hyLt0, h1, show (2 * D_sc) * (2 * P_sc) = 4 * D_sc * P_sc by ring]
    have hDPNle : D_sc * P_sc * N_sc ≤ 2 * P_k := by
      have h1 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ 2 * P_k := (by exact_mod_cast (Finset.mem_Icc.mp hLU0).2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ (U_k : ℝ)).trans hUk2Pk
      exact (mul_le_mul (mul_le_mul hd0Gt.le hp0Gt.le (by linarith only [hP1]) (Nat.cast_nonneg d₀)) hn0Gt.le
        (by linarith only [hN1]) (mul_nonneg (Nat.cast_nonneg d₀) (Nat.cast_nonneg p₀))).trans h1
    have hDPNge : P_k / 8 ≤ D_sc * P_sc * N_sc := by
      have h1 : P_k < (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) := hPltLk.trans_le (by exact_mod_cast (Finset.mem_Icc.mp hLU0).1)
      have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ 8 * (D_sc * P_sc * N_sc) := by
        have := mul_le_mul (mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg p₀) (by linarith only [hD1])) hn0Le2
          (Nat.cast_nonneg n₀) (by positivity)
        linarith only [this, show (2 * D_sc) * (2 * P_sc) * (2 * N_sc) = 8 * (D_sc * P_sc * N_sc) by ring]
      linarith only [h1, h2]
    have hNlog5 : (Real.log x) ^ C_K5 ≤ max (max D_sc P_sc) N_sc :=
      hMax3Ge D_sc P_sc N_sc (by linarith only [hD1]) (by linarith only [hP1]) (by linarith only [hN1]) hDPNge
    have hNlog4 : (Real.log x) ^ C_K4 ≤ max (max D_sc P_sc) N_sc :=
      (pow_le_pow_right₀ (by linarith only [hlogGe2]) hCK45).trans hNlog5
    have hDEPlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D_sc * E_sc * P_sc :=
      hBaseLo.trans (by nlinarith only [hEykLo, hYlt4DP, hEhalf])
    have hProdLo : (c₁ / 8) * x ≤ D_sc * E_sc * P_sc * M_sc * N_sc := by
      have h1 : E_sc * M_sc * (P_k / 8) ≤ E_sc * M_sc * (D_sc * P_sc * N_sc) := mul_le_mul_of_nonneg_left hDPNge (by positivity)
      linarith only [h1, hEMPkLo, show E_sc * M_sc * (P_k / 8) = (E_sc * M_sc * P_k) / 8 by ring,
        show D_sc * E_sc * P_sc * M_sc * N_sc = E_sc * M_sc * (D_sc * P_sc * N_sc) by ring]
    have hProdHi : D_sc * E_sc * P_sc * M_sc * N_sc ≤ 2 * c₂ * x := by
      have h1 : E_sc * M_sc * (D_sc * P_sc * N_sc) ≤ E_sc * M_sc * (2 * P_k) := mul_le_mul_of_nonneg_left hDPNle (by positivity)
      linarith only [h1, hEMPkHi, show E_sc * M_sc * (2 * P_k) = 2 * (E_sc * M_sc * P_k) by ring,
        show D_sc * E_sc * P_sc * M_sc * N_sc = E_sc * M_sc * (D_sc * P_sc * N_sc) by ring]
    exact h5ThreePrimes_threePrimes_vterm_dge2_piece_le (C_vb := C_vb) (C_err4 := C_err4) (C_err5 := C_err5)
      hx16 hCK45 hLk1 hEsc hM1 hD1 hP1 hN1 (by linarith only [hyk1]) hEMPkHi hDPNle hNlog4 hNlog5
      hCvbPos.le hCerr4Pos.le hCerr5Pos.le hαd1 hDivβI hDivγI
      (fun D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ hD1' hD2' hE1' hE2' hP1' hP2' hM1' hM2' hN1' hN2' => by
        have hVb1 := hVb D_sc E_sc P_sc M_sc N_sc D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂
          α_d β_I π_d2 γ_I ν1 true hx16 hReg hQlo (by linarith only [hD1]) hEhalf hP1 (by linarith only [hM1]) (by linarith only [hN1])
          hDz1 hEz1 hPz1 hDEPlo hProdLo hProdHi hD1' hD2' hE1' hE2' hP1' hP2' hM1' hM2' hN1' hN2'
          hDivαd hDivβI hDivPi hDivγI3 hDivν1 hRoughαd hRoughβI hRoughPi (hSWαd D_sc) hSWβI (hSWpi P_sc)
        have hEq : ∀ q : ℕ,
            (∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
                if IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
                then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0) =
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
                then α_d d * β_I e * π_d2 p * γ_I m * ν1 n * apWeightC a q (d * e * p * m * n) else 0 := fun q =>
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
              simp only [↓reduceIte, hPiDef, hNuDef, mul_one]
              dsimp only [z₁]
              by_cases h1 : IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n <;>
                by_cases h2 : p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ <;> by_cases h3 : p.Prime ∧ z0Param x < (p : ℝ) <;>
                simp [h1, h2, h3]
        dsimp only [z₁] at hEq
        simp_rw [hEq]; exact hVb1)
      hSep4 hSep5
  · push Not at hAct
    have hZero : ∀ q : ℕ,
        (∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
          ∑ d ∈ dyadicIoc D_sc, ∑ p ∈ dyadicIoc P_sc, ∑ n ∈ dyadicIoc N_sc,
            if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
               IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z₁⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
            then α_d d * β_I e * γ_I m * apWeightC a q (d * e * p * m * n) else 0) = 0 := fun q =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d hd =>
        Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases hdI : d ∈ Finset.Icc 1 ⌊y_k⌋₊
          · split_ifs with hc
            · exact absurd hc.2.2.2.2.1 (hAct d hd p hp n hn hdI hc.1 hc.2.1)
            · rfl
          · split_ifs <;> simp only [hAlphaOut d hdI, zero_mul]
    dsimp only [z₁, D_sc, P_sc, N_sc] at hZero
    simp_rw [hZero, norm_zero, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg (by positivity) hxPos.le) (Real.rpow_nonneg hlogPos.le A_dyad)

set_option maxHeartbeats 3000000 in
private lemma norm_add_sum2_sum2_sum3_le {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (f : ι₁ → ι₂ → ℂ) (g : ι₃ → ι₁ → ℂ) (h : ι₃ → ι₁ → ι₂ → ℂ) :
    ‖(∑ a ∈ s₁, ∑ b ∈ s₂, f a b) + ((∑ c ∈ s₃, ∑ a ∈ s₁, g c a) + (∑ c ∈ s₃, ∑ a ∈ s₁, ∑ b ∈ s₂, h c a b))‖ ≤
    (∑ a ∈ s₁, ∑ b ∈ s₂, ‖f a b‖) + ((∑ c ∈ s₃, ∑ a ∈ s₁, ‖g c a‖) + (∑ c ∈ s₃, ∑ a ∈ s₁, ∑ b ∈ s₂, ‖h c a b‖)) :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))))))

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_combine {ιQ₁ ιQ₂ : Type*} (SQ₁ : Finset ιQ₁) (SQ₂ : Finset ιQ₂)
    (k_D k_P k_N : ℕ) (x A C₁ C₂ : ℝ) (hx16 : 16 ≤ x) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hkD : (k_D : ℝ) ≤ 4 * Real.log x) (hkP : (k_P : ℝ) ≤ 4 * Real.log x) (hkN : (k_N : ℝ) ≤ 4 * Real.log x)
    (T : ιQ₁ → ιQ₂ → ℂ)
    (F1 : ιQ₁ → ιQ₂ → ℕ → ℕ → ℂ) (F2a : ιQ₁ → ιQ₂ → ℕ → ℕ → ℂ) (F2b : ιQ₁ → ιQ₂ → ℕ → ℕ → ℕ → ℂ)
    (hSplit : ∀ q₁ ∈ SQ₁, ∀ q₂ ∈ SQ₂,
      T q₁ q₂ = (∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, F1 q₁ q₂ jP jN) +
        ((∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, F2a q₁ q₂ jD jP) +
         (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, F2b q₁ q₂ jD jP jN)))
    (h1 : ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N, (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖F1 q₁ q₂ jP jN‖) ≤ C₁ * x / (Real.log x) ^ (A + 3))
    (h2a : ∀ jD ∈ Finset.range k_D, ∀ jP ∈ Finset.range k_P, (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖F2a q₁ q₂ jD jP‖) ≤ C₁ * x / (Real.log x) ^ (A + 3))
    (h2b : ∀ jD ∈ Finset.range k_D, ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N, (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖F2b q₁ q₂ jD jP jN‖) ≤ C₂ * x / (Real.log x) ^ (A + 3)) :
    (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖T q₁ q₂‖) ≤ (32 * C₁ + 64 * C₂) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  have hTot : (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖T q₁ q₂‖) ≤
      (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F1 q₁ q₂ jP jN‖) +
      ((∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ‖F2a q₁ q₂ jD jP‖) +
       (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F2b q₁ q₂ jD jP jN‖)) := by
    have h : (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ‖T q₁ q₂‖) ≤
        ∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂,
          ((∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F1 q₁ q₂ jP jN‖) +
           ((∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ‖F2a q₁ q₂ jD jP‖) +
            (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F2b q₁ q₂ jD jP jN‖))) :=
      Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => by
        rw [hSplit q₁ hq₁ q₂ hq₂]
        exact norm_add_sum2_sum2_sum3_le (Finset.range k_P) (Finset.range k_N) (Finset.range k_D) _ _ _
    simpa only [Finset.sum_add_distrib] using h
  have hSum1 : (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F1 q₁ q₂ jP jN‖) ≤
      16 * C₁ * x / (Real.log x) ^ A := by
    rw [h5ThreePrimes_sum_comm_2_2]
    calc _ ≤ ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, (C₁ * x / (Real.log x) ^ (A + 3)) :=
          Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => h1 jP hjP jN hjN
      _ = (k_P : ℝ) * (k_N : ℝ) * (C₁ * x / (Real.log x) ^ (A + 3)) := by simp [mul_assoc]
      _ ≤ (16 * (Real.log x) ^ 3) * (C₁ * x / (Real.log x) ^ (A + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg hC1 hxPos.le) (Real.rpow_nonneg hlogPos.le _))
          have h1' := mul_le_mul hkP hkN (Nat.cast_nonneg k_N) (by positivity)
          have h2' : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogGe2, sq_nonneg (Real.log x)]
          nlinarith only [h1', h2']
      _ = 16 * C₁ * x / (Real.log x) ^ A := by
          rw [Real.rpow_add hlogPos, show (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos 3).ne']
  have hSum2a : (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ‖F2a q₁ q₂ jD jP‖) ≤
      16 * C₁ * x / (Real.log x) ^ A := by
    rw [h5ThreePrimes_sum_comm_2_2]
    calc _ ≤ ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, (C₁ * x / (Real.log x) ^ (A + 3)) :=
          Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jP hjP => h2a jD hjD jP hjP
      _ = (k_D : ℝ) * (k_P : ℝ) * (C₁ * x / (Real.log x) ^ (A + 3)) := by simp [mul_assoc]
      _ ≤ (16 * (Real.log x) ^ 3) * (C₁ * x / (Real.log x) ^ (A + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg hC1 hxPos.le) (Real.rpow_nonneg hlogPos.le _))
          have h1' := mul_le_mul hkD hkP (Nat.cast_nonneg k_P) (by positivity)
          have h2' : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogGe2, sq_nonneg (Real.log x)]
          nlinarith only [h1', h2']
      _ = 16 * C₁ * x / (Real.log x) ^ A := by
          rw [Real.rpow_add hlogPos, show (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos 3).ne']
  have hSum2b : (∑ q₁ ∈ SQ₁, ∑ q₂ ∈ SQ₂, ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, ‖F2b q₁ q₂ jD jP jN‖) ≤
      64 * C₂ * x / (Real.log x) ^ A := by
    rw [sum_comm_2_3]
    calc _ ≤ ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N, (C₂ * x / (Real.log x) ^ (A + 3)) :=
          Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => h2b jD hjD jP hjP jN hjN
      _ = (k_D : ℝ) * (k_P : ℝ) * (k_N : ℝ) * (C₂ * x / (Real.log x) ^ (A + 3)) := by simp [mul_assoc]
      _ ≤ (64 * (Real.log x) ^ 3) * (C₂ * x / (Real.log x) ^ (A + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg hC2 hxPos.le) (Real.rpow_nonneg hlogPos.le _))
          calc (k_D : ℝ) * (k_P : ℝ) * (k_N : ℝ) ≤ ((4 * Real.log x) * (4 * Real.log x)) * (4 * Real.log x) :=
                mul_le_mul (mul_le_mul hkD hkP (Nat.cast_nonneg k_P) (by positivity)) hkN (Nat.cast_nonneg k_N) (by positivity)
            _ = 64 * (Real.log x) ^ 3 := by ring
      _ = 64 * C₂ * x / (Real.log x) ^ A := by
          rw [Real.rpow_add hlogPos, show (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos 3).ne']
  linarith only [hTot, hSum1, hSum2a, hSum2b,
    show 16 * C₁ * x / (Real.log x) ^ A + (16 * C₁ * x / (Real.log x) ^ A + 64 * C₂ * x / (Real.log x) ^ A) =
      (32 * C₁ + 64 * C₂) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 3000000 in
private lemma threePrimes_vterm_core
    {a : ℤ} {ε A c₁ c₂ C_err3 C_err4 C_err5 C_vb x Q₁ Q₂ E_sc M_sc P_k y_k : ℝ} {C_SW : ℝ → ℝ}
    {L_E U_E L_M U_M L_k U_k C_K3 C_K4 C_K5 : ℕ} {β γ : ℕ → ℂ}
    (hε : 0 < ε) (hx16 : 16 ≤ x) (hCK34 : C_K3 ≤ C_K4) (hCK45 : C_K4 ≤ C_K5)
    (hCerr3Pos : 0 < C_err3) (hCerr4Pos : 0 < C_err4) (hCerr5Pos : 0 < C_err5) (hCvbPos : 0 < C_vb)
    (h16_3e : (16 : ℝ) ≤ x ^ (3 * internalEps ε))
    (h2_16 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 16))
    (h8log3 : 8 * ((Real.log x) ^ C_K5) ^ 3 ≤ x ^ ((1 : ℝ) / 7))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hEsc : E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) (hEle2y3 : E_sc ≤ 2 * y3Param x ε Q₁ Q₂)
    (hM13 : x ^ ((1 : ℝ) / 3) ≤ M_sc)
    (hPkz1 : z1Param x ε ≤ P_k) (hPkhi : P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε))
    (hyk1 : 1 ≤ y_k) (hykle : y_k ≤ y3Param x ε Q₁ Q₂) (hEykLo : y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k)
    (hEMPkLo : c₁ * x ≤ E_sc * M_sc * P_k) (hEMPkHi : E_sc * M_sc * P_k ≤ c₂ * x)
    (hLE : ⌊E_sc⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E_sc⌋₊)
    (hLM : ⌊M_sc⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M_sc⌋₊)
    (hLk : ⌊P_k⌋₊ < L_k) (hUk : U_k ≤ ⌊2 * P_k⌋₊)
    (hDivβ : DivisorBounded 3 β) (hDivγ : DivisorBounded 1 γ)
    (hRoughβ : RoughSupported (z0Param x) β)
    (hSWβ : x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β)
    (hSWα : ∀ z₁ : ℝ, ∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0))
    (hSWp : ∀ L_p U_p : ℕ, ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0))
    (hSW1 : ∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0))
    (hVb : ∀ (D E P M N : ℝ) (D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ : ℕ) (α β' π γ' ν : ℕ → ℂ) (strict : Bool),
      16 ≤ x → MaynardModuliRegion x ε Q₁ Q₂ → x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ z1Param x ε → E ≤ z1Param x ε → P ≤ z1Param x ε →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * E * P →
      (c₁ / 8) * x ≤ D * E * P * M * N → D * E * P * M * N ≤ (2 * c₂) * x →
      ⌊D⌋₊ < D₁ → D₂ ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < E₁ → E₂ ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < P₁ → P₂ ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
      DivisorBounded 3 α → DivisorBounded 3 β' → DivisorBounded 3 π → DivisorBounded 3 γ' → DivisorBounded 3 ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β' → RoughSupported (z0Param x) π →
      (∀ P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α d else 0)) →
      (x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E β') →
      (x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW P π) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc E₁ E₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            if (if strict = true then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d) ∧ RoughWindows.IsRoughGe (p : ℝ) n
            then α d * β' e * π p * γ' m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_vb * x / (Real.log x) ^ ((A + 3) + ((5 * C_K5 : ℕ) : ℝ)))
    (hSep3 : ∀ (N : Fin 3 → ℝ) (α : (Fin 3 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 3, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K3 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 3 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C_vb * x / (Real.log x) ^ ((A + 3) + ((3 * C_K3 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 1 * n 2 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i) else 0‖ ≤
        (C_err3 + C_vb) * x / (Real.log x) ^ (A + 3))
    (hSep4n : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ ((A + 3) + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if n 2 * n 3 ∈ Finset.Icc L_k U_k then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ (A + 3))
    (hSep4s : ∀ (N : Fin 4 → ℝ) (α : (Fin 4 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 4, N i) ≤ 4 * c₂ * x →
      (Real.log x) ^ C_K4 ≤ max (max (N 1) (N 2)) (N 3) → (Real.log x) ^ C_K4 ≤ max (N 1) (N 2) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 4 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖ ≤
          C_vb * x / (Real.log x) ^ ((A + 3) + ((4 * C_K4 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 1 : ℝ) * (n 2 : ℝ) ∧ n 1 * n 2 * n 3 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i) else 0‖ ≤
        (C_err4 + C_vb) * x / (Real.log x) ^ (A + 3))
    (hSep5s : ∀ (N : Fin 5 → ℝ) (α : (Fin 5 → ℕ) → ℂ),
      (∀ i, 1 ≤ N i) → (∏ i : Fin 5, N i) ≤ 2 * c₂ * x →
      (Real.log x) ^ C_K5 ≤ max (max (N 2) (N 3)) (N 4) → (Real.log x) ^ C_K5 ≤ max (N 2) (N 3) →
      (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 5, n i).divisors.card : ℝ) ^ 4) →
      (∀ lo hi : Fin 5 → ℕ, (∀ i, ⌊N i⌋₊ < lo i ∧ hi i ≤ ⌊2 * N i⌋₊) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)), α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i)‖ ≤
          C_vb * x / (Real.log x) ^ ((A + 3) + ((5 * C_K5 : ℕ) : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ dyadicBox N, if y_k < (n 2 : ℝ) * (n 3 : ℝ) ∧ n 2 * n 3 * n 4 ∈ Finset.Icc L_k U_k
            then α n * apWeightC a (q₁ * q₂) (∏ i : Fin 5, n i) else 0‖ ≤
        (C_err5 + C_vb) * x / (Real.log x) ^ (A + 3)) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊,
              ∑ n ∈ Finset.Icc 1 U_k,
                if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
                then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (32 * (max C_err3 C_err4 + C_vb) + 64 * (max C_err4 C_err5 + 4 * C_vb)) * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨_, hy3_16, _, hy3_z1⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  have hz1Ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hPk17 : x ^ ((1 : ℝ) / 7) ≤ P_k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hPkz1
  have hEz1 : E_sc ≤ z1Param x ε := by
    calc E_sc ≤ 2 * y3Param x ε Q₁ Q₂ := hEle2y3
      _ ≤ x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16 - (337 : ℝ) / 16 * internalEps ε) :=
          mul_le_mul h2_16 hy3_16 (by linarith only [hyk1, hykle]) (by positivity)
      _ = x ^ ((1 : ℝ) / 8 - (337 : ℝ) / 16 * internalEps ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ ≤ z1Param x ε := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
  have hEhalf : (1 : ℝ) / 2 ≤ E_sc := by rcases hEsc with rfl | h <;> linarith
  have hM1 : 1 ≤ M_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hM13
  have hPk1 : 1 ≤ P_k := hz1Ge1.trans hPkz1
  have hLk1 : 1 ≤ L_k := by have : 1 ≤ ⌊P_k⌋₊ := Nat.le_floor hPk1; omega
  have hPltLk : P_k < (L_k : ℝ) := by
    have : (⌊P_k⌋₊ : ℝ) + 1 ≤ (L_k : ℝ) := by exact_mod_cast hLk
    linarith [Nat.lt_floor_add_one P_k]
  have hUk2Pk : (U_k : ℝ) ≤ 2 * P_k := (Nat.cast_le.mpr hUk).trans (Nat.floor_le (by linarith only [hPk1]))
  have hUkLeX : (U_k : ℝ) ≤ x := hUk2Pk.trans (by
    calc 2 * P_k ≤ x ^ ((1 : ℝ) / 16) * x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) :=
          mul_le_mul h2_16 hPkhi (by linarith only [hPk1]) (by positivity)
      _ = x ^ ((1 : ℝ) / 16 + 3 / 7 + (4 : ℝ) / 5 * internalEps ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
  let β_I : ℕ → ℂ := fun e => if e ∈ Finset.Icc L_E U_E then β e else 0
  let γ_I : ℕ → ℂ := fun m => if m ∈ Finset.Icc L_M U_M then γ m else 0
  have hDivβI : DivisorBounded 3 β_I := fun e he => by
    dsimp [β_I]; split_ifs
    · exact hDivβ e he
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
  have hDivγI : DivisorBounded 1 γ_I := fun m hm => by
    dsimp [γ_I]; split_ifs
    · exact hDivγ m hm
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 1
  have hDivγI3 : DivisorBounded 3 γ_I := fun m hm => by
    have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    exact (hDivγI m hm).trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hRoughβI : RoughSupported (z0Param x) β_I := fun e hne => by
    dsimp [β_I] at hne; split_ifs at hne
    · exact hRoughβ e hne
    · exact (hne rfl).elim
  have hSWβI : x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β_I :=
    fun h1 h2 h3 => siegelWalfiszSubinterval_restrict_Icc (hSWβ h1 h2 h3) L_E U_E
  let α_d : ℕ → ℂ := fun d =>
    if d ∈ Finset.Icc 1 ⌊y_k⌋₊ then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) else 0) else 0
  have hαd1 : ∀ d, ‖α_d d‖ ≤ 1 := fun d => by
    dsimp [α_d]; split_ifs
    · rw [Complex.norm_real]; exact abs_buchstabAlpha_le_one (z0Param x) (z1Param x ε) d
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_zero]; exact zero_le_one
  have hDivαd : DivisorBounded 3 α_d := fun d hd => by
    have hd1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    exact (hαd1 d).trans (Real.one_le_rpow hd1 (by norm_num))
  have hRoughαd : RoughSupported (z0Param x) α_d := fun d hne => by
    dsimp [α_d] at hne; split_ifs at hne with hI hR
    · exact hR
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  have hSWαd : ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if RoughWindows.IsRoughGe P' d then α_d d else 0) := fun D P' h1 h2 h3 => by
    have hEq : (fun d => if RoughWindows.IsRoughGe P' d then α_d d else 0) =
        (fun d => if d ∈ Finset.Icc 1 ⌊y_k⌋₊ then
          (if RoughWindows.IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) else 0) else 0) else 0) := by
      funext d; dsimp [α_d]; by_cases hI : d ∈ Finset.Icc 1 ⌊y_k⌋₊ <;> by_cases hP : RoughWindows.IsRoughGe P' d <;> simp [hI, hP]
    rw [hEq]
    exact siegelWalfiszSubinterval_restrict_Icc (hSWα (z1Param x ε) D P' h1 h2 h3) 1 ⌊y_k⌋₊
  let k_D : ℕ := Nat.log 2 ⌊y_k⌋₊ + 1
  let k_P : ℕ := Nat.log 2 ⌊z1Param x ε⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U_k + 1
  let one1 : ℕ → ℂ := fun d => if d = 1 then (1 : ℂ) else 0
  let π_d1 : ℕ → ℂ := fun p => if p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  let π_d2 : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  let ν1 : ℕ → ℂ := fun _ => (1 : ℂ)
  have hDivOne1 : DivisorBounded 3 one1 := fun d hd => by
    have hd1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    dsimp [one1]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num)
    · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
  have hRoughOne1 : RoughSupported (z0Param x) one1 := fun d hne => by
    have hd1 : d = 1 := by by_contra h; exact hne (by simp only [one1, h, ↓reduceIte])
    subst hd1; intro q hq hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  have hDivπ : ∀ L_p U_p : ℕ, DivisorBounded 3 (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) :=
    fun L_p U_p p hp => by
      have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
      dsimp only; split_ifs
      · rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num)
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) 3
  have hRoughπ : ∀ L_p U_p : ℕ, RoughSupported (z0Param x) (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) :=
    fun L_p U_p p hne => by
      dsimp only at hne; split_ifs at hne with hI hPr
      · intro q hq hqp; rw [(Nat.prime_dvd_prime_iff_eq hq hPr.1).mp hqp]; exact hPr.2
      · exact (hne rfl).elim
      · exact (hne rfl).elim
  have hDivν1 : DivisorBounded 3 ν1 := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν1]; rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num)
  have hQ12pos : 0 < Q₁ * Q₂ := mul_pos (by linarith only [hReg.1]) (by linarith only [hReg.2.1])
  have hBaseLo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y3Param x ε Q₁ Q₂ / 16 := by
    dsimp [y3Param]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc x ^ (1 - 25 * internalEps ε) * ((Q₁ * Q₂) ^ ((15 : ℝ) / 8) * 16)
        = (16 * x ^ (1 - 25 * internalEps ε)) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by ring
      _ ≤ (x ^ (3 * internalEps ε) * x ^ (1 - 25 * internalEps ε)) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16_3e (by positivity)) (by positivity)
      _ = x ^ (1 - 22 * internalEps ε) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by rw [← Real.rpow_add hxPos]; congr 2; ring
  have hMonoExp : ∀ k : ℕ, k ≤ 5 * C_K5 →
      C_vb * x / (Real.log x) ^ ((A + 3) + ((5 * C_K5 : ℕ) : ℝ)) ≤ C_vb * x / (Real.log x) ^ ((A + 3) + ((k : ℕ) : ℝ)) := fun k hk =>
    div_le_div_of_nonneg_left (mul_nonneg hCvbPos.le hxPos.le) (Real.rpow_pos_of_pos hlogPos _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by
        have hkr : ((k : ℕ) : ℝ) ≤ ((5 * C_K5 : ℕ) : ℝ) := by exact_mod_cast hk
        linarith only [hkr]))
  have hMax2Ge : ∀ A' B' : ℝ, 0 ≤ A' → 0 ≤ B' → P_k / 4 ≤ A' * B' → (Real.log x) ^ C_K5 ≤ max A' B' := fun A' B' hA' hB' hAB => by
    by_contra hlt; push Not at hlt
    have h1 : A' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : B' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hLogGe1 : (1 : ℝ) ≤ (Real.log x) ^ C_K5 := one_le_pow₀ (by linarith only [hlogGe2])
    have hProd : 4 * (A' * B') < 8 * ((Real.log x) ^ C_K5) ^ 3 := by
      have hSq : A' * B' < ((Real.log x) ^ C_K5) ^ 2 := by rw [sq]; exact mul_lt_mul'' h1 h2 hA' hB'
      nlinarith only [hSq, hLogGe1, sq_nonneg ((Real.log x) ^ C_K5)]
    linarith only [hAB, hProd, h8log3, hPk17]
  have hMax3Ge : ∀ A' B' C' : ℝ, 0 ≤ A' → 0 ≤ B' → 0 ≤ C' → P_k / 8 ≤ A' * B' * C' →
      (Real.log x) ^ C_K5 ≤ max (max A' B') C' := fun A' B' C' hA' hB' hC' hABC => by
    by_contra hlt; push Not at hlt
    have hAB : max A' B' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h1 : A' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_left _ _) hAB
    have h2 : B' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_right _ _) hAB
    have h3 : C' < (Real.log x) ^ C_K5 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hProd : 8 * (A' * B' * C') < 8 * ((Real.log x) ^ C_K5) ^ 3 := by
      have h12 : A' * B' < (Real.log x) ^ C_K5 * (Real.log x) ^ C_K5 := mul_lt_mul'' h1 h2 hA' hB'
      have h123 : A' * B' * C' < (Real.log x) ^ C_K5 * (Real.log x) ^ C_K5 * (Real.log x) ^ C_K5 :=
        mul_lt_mul'' h12 h3 (mul_nonneg hA' hB') hC'
      linarith only [h123, show ((Real.log x) ^ C_K5) ^ 3 = (Real.log x) ^ C_K5 * (Real.log x) ^ C_K5 * (Real.log x) ^ C_K5 by ring]
    linarith only [hABC, hProd, h8log3, hPk17]
  have hkDle : (k_D : ℝ) ≤ 4 * Real.log x :=
    three_rough_log hx16 (((Nat.floor_le (by linarith only [hyk1])).trans
      ((hykle.trans hy3_16).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))).trans (by linarith only [hx16]))
  have hkPle : (k_P : ℝ) ≤ 4 * Real.log x :=
    three_rough_log hx16 (((Nat.floor_le (Real.rpow_nonneg hxPos.le _)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))).trans (by linarith only [hx16]))
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := three_rough_log hx16 (hUkLeX.trans (by linarith only [hx16]))
  let T : ℕ → ℕ → ℂ := fun q₁ q₂ =>
    ∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Icc 1 U_k,
          if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
          then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0
  let F1 : ℕ → ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ jP jN =>
    ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
      ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if p * n ∈ Finset.Icc L_k U_k ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧
           p ∈ Finset.Icc (⌊y_k⌋₊ + 1) ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
        then β_I e * γ_I m * apWeightC a (q₁ * q₂) (e * p * m * n) else 0
  let F2a : ℕ → ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ jD jP =>
    ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
      ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
        if d * p ∈ Finset.Icc L_k U_k ∧ IsRoughGt (p : ℝ) d ∧
           p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
        then α_d d * β_I e * γ_I m * apWeightC a (q₁ * q₂) (d * e * p * m * 1) else 0
  let F2b : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ jD jP jN =>
    ∑ e ∈ dyadicIoc E_sc, ∑ m ∈ dyadicIoc M_sc,
      ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if y_k < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L_k U_k ∧
           IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ p ∈ Finset.Icc 1 ⌊z1Param x ε⌋₊ ∧ p.Prime ∧ z0Param x < (p : ℝ)
        then α_d d * β_I e * γ_I m * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0
  exact threePrimes_vterm_combine
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    k_D k_P k_N x A (max C_err3 C_err4 + C_vb) (max C_err4 C_err5 + 4 * C_vb)
    hx16 (by positivity) (by positivity) hkDle hkPle hkNle
    T F1 F2a F2b
    (fun q₁ _ q₂ _ => threePrimes_vterm_splitD hyk1 (hykle.trans hy3_z1) hz1Ge1 hPkz1 hLE hUE hLM hUM hLk hLk1 (q₁ * q₂))
    (fun jP _ jN _ =>
      threePrimes_vterm_part1_each_le hx16 hCK34 hCK45 hReg hQlo hEsc hEhalf hEz1 hM1 hz1Ge1 hLk1
        hPltLk hUk2Pk hEykLo hBaseLo hEMPkLo hEMPkHi hCvbPos hCerr3Pos hCerr4Pos rfl rfl rfl
        hDivOne1 hDivβI (hDivπ _ _) hDivγI hDivγI3 hDivν1 hRoughOne1 hRoughβI (hRoughπ _ _)
        (fun P' h1 h2 h3 => hSW1 ((1 : ℝ) / 2) P' h1 h2 h3) hSWβI (hSWp _ _) hMax2Ge hMonoExp
        hVb hSep3 hSep4n jP jN)
    (fun jD _ jP _ =>
      threePrimes_vterm_part2a_each_le hx16 hCK34 hCK45 hReg hQlo hEsc hEhalf hEz1 hM1 hz1Ge1 hPkz1
        hyk1 (hykle.trans hy3_z1) hLk1 hPltLk hUk2Pk hEykLo hBaseLo hEMPkLo hEMPkHi hCvbPos hCerr3Pos hCerr4Pos
        (fun d hd => by simp only [α_d, hd, ↓reduceIte]) rfl rfl
        hαd1 hDivαd hDivβI (hDivπ _ _) hDivγI hDivγI3 hDivOne1 hRoughαd hRoughβI (hRoughπ _ _)
        hSWαd hSWβI (hSWp _ _) hMax2Ge hMonoExp
        hVb hSep3 hSep4n jD jP)
    (fun jD _ jP _ jN _ =>
      threePrimes_vterm_part2b_each_le hx16 hCK45 hReg hQlo hEsc hEhalf hEz1 hM1 hz1Ge1
        hyk1 (hykle.trans hy3_z1) hLk1 hPltLk hUk2Pk hEykLo hBaseLo hEMPkLo hEMPkHi hCvbPos hCerr4Pos hCerr5Pos
        (fun d hd => by simp only [α_d, hd, ↓reduceIte]) rfl rfl
        hαd1 hDivαd hDivβI (hDivπ _ _) hDivγI hDivγI3 hDivν1 hRoughαd hRoughβI (hRoughπ _ _)
        hSWαd hSWβI (hSWp _ _) hMax3Ge
        hVb hSep4s hSep5s jD jP jN)

set_option maxHeartbeats 3000000 in
private lemma ite_dec_eq {α : Type*} {p : Prop} {d₁ d₂ : Decidable p} (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  cases d₁ <;> cases d₂ <;> first | rfl | contradiction

set_option maxHeartbeats 3000000 in
lemma h5ThreePrimes_threePrimes_vterm_le (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 0 < C_SW A') :
    ∃ C_v : ℝ, 0 < C_v ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ E_sc M_sc P_k y_k : ℝ) (L_E U_E L_M U_M L_k U_k : ℕ) (β γ : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 3) ≤ M_sc →
        z1Param x ε ≤ P_k → P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        1 ≤ y_k → y_k ≤ y3Param x ε Q₁ Q₂ → y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k →
        c₁ * x ≤ E_sc * M_sc * P_k → E_sc * M_sc * P_k ≤ c₂ * x →
        ⌊E_sc⌋₊ < L_E → U_E ≤ ⌊2 * E_sc⌋₊ →
        ⌊M_sc⌋₊ < L_M → U_M ≤ ⌊2 * M_sc⌋₊ →
        ⌊P_k⌋₊ < L_k → U_k ≤ ⌊2 * P_k⌋₊ →
        DivisorBounded 3 β → DivisorBounded 1 γ →
        RoughSupported (z0Param x) β →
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
                ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊,
                  ∑ n ∈ Finset.Icc 1 U_k,
                    if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
                    then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
          C_v * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  have hAdyadPos : 0 < A + 3 := by positivity
  have hc2Pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  obtain ⟨C_err3, hCerr3Pos, x_s3, hxs3_16, hSep3⟩ := h5ThreePrimes_sep_vterm_box_le (r := 3) 4 a (A + 3) (4 * c₂) hAdyadPos (by positivity)
  obtain ⟨C_err4, hCerr4Pos, x_s4, hxs4_16, hSep4⟩ := h5ThreePrimes_sep_vterm_box_le (r := 4) 4 a (A + 3) (4 * c₂) hAdyadPos (by positivity)
  obtain ⟨C_err5, hCerr5Pos, x_s5, hxs5_16, hSep5⟩ := h5ThreePrimes_sep_vterm_box_le (r := 5) 4 a (A + 3) (2 * c₂) hAdyadPos (by positivity)
  have hCK34 : h5ThreePrimes_sepCK 4 3 (A + 3) ≤ h5ThreePrimes_sepCK 4 4 (A + 3) := h5ThreePrimes_sepCK_mono (by omega)
  have hCK45 : h5ThreePrimes_sepCK 4 4 (A + 3) ≤ h5ThreePrimes_sepCK 4 5 (A + 3) := h5ThreePrimes_sepCK_mono (by omega)
  generalize h5ThreePrimes_sepCK 4 3 (A + 3) = C_K3 at hCK34 hSep3
  generalize h5ThreePrimes_sepCK 4 4 (A + 3) = C_K4 at hCK34 hCK45 hSep4
  generalize h5ThreePrimes_sepCK 4 5 (A + 3) = C_K5 at hCK45 hSep5
  obtain ⟨C_vb, hCvbPos, hVb⟩ := vBounds_of_smallTypeII hFouvry hSmallDiv ha hε
    (A := (A + 3) + ((5 * C_K5 : ℕ) : ℝ)) (B₀ := 3) (c₁ := c₁ / 8) (c₂ := 2 * c₂) (C_SW := C_SW)
    (by positivity) (by norm_num) (by positivity) (by linarith only [hc1, hc12]) (fun A' _ => hCSW A')
  have hEv : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ^ (3 * ε₁) ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 16) ∧
      8 * ((Real.log x) ^ C_K5) ^ 3 ≤ x ^ ((1 : ℝ) / 7) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 3 * ε₁ by positivity)).eventually_ge_atTop (16 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop (2 : ℝ)
    have h3 := (isLittleO_log_rpow_rpow_atTop ((3 * C_K5 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx3 hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16]) _), Real.rpow_natCast,
        show 3 * C_K5 = C_K5 * 3 by omega, pow_mul] at hx3
    exact ⟨hx1, hx2, by linarith only [hx3]⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_s3 x_s4) (max x_s5 x_ev)
  let C_v : ℝ := 32 * (max C_err3 C_err4 + C_vb) + 64 * (max C_err4 C_err5 + 4 * C_vb)
  refine ⟨C_v, by positivity, x₀, ((hxs3_16.trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ hx0 hReg hQlo hEsc hEle2y3 hM13 hPkz1 hPkhi
    hyk1 hykle hEykLo hEMPkLo hEMPkHi hLE hUE hLM hUM hLk hUk hDivβ hDivγ hRoughβ hSWβ hSWα hSWp hSW1
  have hxs3 : x_s3 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx0
  have hxs4 : x_s4 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx0
  have hxs5 : x_s5 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx0
  have hx16 : 16 ≤ x := hxs3_16.trans hxs3
  obtain ⟨h16_3e, h2_16, h8log3⟩ := hxEv x (((le_max_right _ _).trans (le_max_right _ _)).trans hx0)
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hLk1 : 1 ≤ L_k := by
    have hPk1 : 1 ≤ P_k := (Real.one_le_rpow (by linarith only [hx16]) (by positivity)).trans hPkz1
    have : 1 ≤ ⌊P_k⌋₊ := Nat.le_floor hPk1; omega
  exact threePrimes_vterm_core hε hx16 hCK34 hCK45 hCerr3Pos hCerr4Pos hCerr5Pos hCvbPos
    h16_3e h2_16 h8log3 hReg hQlo hEsc hEle2y3 hM13 hPkz1 hPkhi hyk1 hykle hEykLo hEMPkLo hEMPkHi
    hLE hUE hLM hUM hLk hUk hDivβ hDivγ hRoughβ hSWβ hSWα hSWp hSW1
    (fun D E P M N D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ α β' π γ' ν st =>
      hVb x D E P M N Q₁ Q₂ D₁ D₂ E₁ E₂ P₁ P₂ M₁ M₂ N₁ N₂ α β' π γ' ν st)
    (fun N α h1 h2 h3 h4 h5 =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg norm (Finset.sum_congr rfl fun _ _ => ite_dec_eq _ _)).trans_le
        (hSep3 x Q₁ Q₂ 1 C_vb L_k U_k N none 1 2 α hxs3 hQ1 hQ2 hQ34 h1 h2 hLk1 hCvbPos.le (by decide) (fun _ => h3) (by intro _ h; cases h) h4 h5))
    (fun N α h1 h2 h3 h4 h5 =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg norm (Finset.sum_congr rfl fun _ _ => ite_dec_eq _ _)).trans_le
        (hSep4 x Q₁ Q₂ 1 C_vb L_k U_k N none 2 3 α hxs4 hQ1 hQ2 hQ34 h1 (h2.trans (by nlinarith only [hc2Pos, hx16])) hLk1 hCvbPos.le (by decide) (fun _ => h3) (by intro _ h; cases h) h4 h5))
    (fun N α h1 h2 h3 h4 h5 h6 =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg norm (Finset.sum_congr rfl fun _ _ => ite_dec_eq _ _)).trans_le
        (hSep4 x Q₁ Q₂ y_k C_vb L_k U_k N (some 1) 2 3 α hxs4 hQ1 hQ2 hQ34 h1 h2 hLk1 hCvbPos.le (by decide)
          (by intro h; cases h) (by intro iD hi; cases hi; exact ⟨by decide, by decide, by linarith only [hyk1], h4, h3⟩) h5 h6))
    (fun N α h1 h2 h3 h4 h5 h6 =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        congrArg norm (Finset.sum_congr rfl fun _ _ => ite_dec_eq _ _)).trans_le
        (hSep5 x Q₁ Q₂ y_k C_vb L_k U_k N (some 2) 3 4 α hxs5 hQ1 hQ2 hQ34 h1 h2 hLk1 hCvbPos.le (by decide)
          (by intro h; cases h) (by intro iD hi; cases hi; exact ⟨by decide, by decide, by linarith only [hyk1], h4, h3⟩) h5 h6))

end
end MaynardReduction.ThreePrimes
