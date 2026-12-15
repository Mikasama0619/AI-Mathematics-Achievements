import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- The hypotheses permit a nonzero first row with a divergent harmonic sum. -/
theorem Conjectures.Cuts.Refute941b2b7f3604b513b488c663 : ¬ (∀ (M : ℕ) (L CS : ℝ) (H H0 : Fin M → Fin M → ℂ) (ρ : Fin M → ℝ),
  2 ≤ L → 0 ≤ CS →
  let γ : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.1 : ℝ) / L
  (∀ i : Fin M, 0 ≤ ρ i ∧ ρ i ≤ 1) →
  (∀ i j : Fin M,
    ‖H i j - H0 i j‖ ≤
      CS * Real.rpow (γ i * γ j) (-(1 / 2 : ℝ)) *
        Real.rpow (γ i + γ j) (-(1 / 2 : ℝ)) * (1 / γ i + 1 / γ j)) →
  ‖∑ i : Fin M, ∑ j : Fin M, (H i j - H0 i j) * ((ρ i * ρ j : ℝ) : ℂ)‖
    ≤ 10 * CS * L ^ 2) := by
  classical
  intro hbnd
  obtain ⟨M, _, hMsum⟩ := Filter.exists_lt_of_tendsto_atTop
    Real.tendsto_sum_range_one_div_nat_succ_atTop 0 (40000 : ℝ)
  have hM : 0 < M := by
    by_contra hn
    have hm : M = 0 := by omega
    subst M
    norm_num at hMsum
  let i0 : Fin M := ⟨0, hM⟩
  let w : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 1000
  let H : Fin M → Fin M → ℂ := fun i j => if i = i0 then (w j.val : ℂ) else 0
  let γ : Fin M → ℝ := fun j => 10 + 2 * Real.pi * (j.val : ℝ) / 2
  have hγ (j : Fin M) : 0 < γ j := by dsimp only [γ]; positivity
  have hγ0 : γ i0 = 10 := by simp [γ, i0]
  have hw (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have half (x : ℝ) (hx : 0 ≤ x) :
      Real.rpow x (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
    change x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x
    rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]
  have hpoint (i j : Fin M) :
      ‖H i j - 0‖ ≤ Real.rpow (γ i * γ j) (-(1 / 2 : ℝ)) *
        Real.rpow (γ i + γ j) (-(1 / 2 : ℝ)) * (1 / γ i + 1 / γ j) := by
    by_cases hi : i = i0
    · subst i
      have hHi : H i0 j = (w j.val : ℂ) := by simp [H]
      rw [hHi, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _), hγ0]
      let t : ℝ := (j.val : ℝ) + 1
      have ht1 : 1 ≤ t := by
        dsimp only [t]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      have ht : 0 < t := zero_lt_one.trans_le ht1
      have hUpper : γ j ≤ 10 * t := by
        have hp10 : Real.pi ≤ 10 := by linarith only [Real.pi_lt_four]
        have hp := mul_le_mul_of_nonneg_right hp10 (Nat.cast_nonneg j.val)
        dsimp only [γ, t]
        linarith only [hp]
      have ha0 : 0 < 10 * γ j := by positivity
      have hb0 : 0 < 10 + γ j := by positivity
      let a : ℝ := Real.sqrt (10 * γ j)
      let b : ℝ := Real.sqrt (10 + γ j)
      have ha : 0 < a := Real.sqrt_pos.2 ha0
      have hb : 0 < b := Real.sqrt_pos.2 hb0
      have hA : a ≤ 10 * Real.sqrt t := by
        calc
          a ≤ Real.sqrt (100 * t) := Real.sqrt_le_sqrt (by linarith only [hUpper])
          _ = 10 * Real.sqrt t := by
            have h100 : Real.sqrt 100 = 10 := by
              rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100), h100]
      have hB : b ≤ 5 * Real.sqrt t := by
        calc
          b ≤ Real.sqrt (25 * t) := Real.sqrt_le_sqrt (by linarith only [hUpper, ht1])
          _ = 5 * Real.sqrt t := by
            have h25 : Real.sqrt 25 = 5 := by
              rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25), h25]
      have hAB : a * b ≤ 50 * t := by
        calc
          a * b ≤ (10 * Real.sqrt t) * (5 * Real.sqrt t) :=
            mul_le_mul hA hB hb.le (by positivity)
          _ = 50 * (Real.sqrt t * Real.sqrt t) := by ring
          _ = 50 * t := by rw [Real.mul_self_sqrt ht.le]
      rw [half (10 * γ j) ha0.le, half (10 + γ j) hb0.le]
      change w j.val ≤ 1 / a * (1 / b) * (1 / 10 + 1 / γ j)
      have hwrepr : w j.val = 1 / (1000 * t) := by
        change 1 / t / 1000 = 1 / (1000 * t)
        rw [div_div, mul_comm t]
      rw [hwrepr]
      calc
        1 / (1000 * t) ≤ (1 / 10 + 1 / γ j) / (a * b) := by
          apply (le_div_iff₀ (mul_pos ha hb)).2
          calc
            1 / (1000 * t) * (a * b) ≤ 1 / (1000 * t) * (50 * t) :=
              mul_le_mul_of_nonneg_left hAB (by positivity)
            _ = 1 / 20 := by
              field_simp [ht.ne']
              norm_num
            _ ≤ 1 / 10 + 1 / γ j := by
              have hg : 0 ≤ 1 / γ j := by positivity
              linarith only [hg]
        _ = _ := by
          field_simp [ha.ne', hb.ne', (hγ j).ne']
    · simp only [H, ite_eq_right hi, sub_zero, norm_zero]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg (hγ i).le (hγ j).le) _)
          (Real.rpow_nonneg (add_nonneg (hγ i).le (hγ j).le) _))
        (add_nonneg (div_nonneg zero_le_one (hγ i).le) (div_nonneg zero_le_one (hγ j).le))
  have hmain := hbnd M 2 1 H (fun _ _ => 0) (fun _ => 1)
    (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun i j => by simpa only [one_mul] using hpoint i j)
  have h40 : ‖∑ i : Fin M, ∑ j : Fin M, H i j‖ ≤ 40 := by
    norm_num only [sub_zero, one_mul, Complex.ofReal_one, mul_one] at hmain
    exact hmain
  have hsum : (∑ i : Fin M, ∑ j : Fin M, H i j) = ((∑ j : Fin M, w j.val : ℝ) : ℂ) := by
    calc
      (∑ i : Fin M, ∑ j : Fin M, H i j) =
          ∑ i : Fin M, if i = i0 then ∑ j : Fin M, (w j.val : ℂ) else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i = i0 <;> simp [H, hi]
      _ = _ := by simp [Complex.ofReal_sum]
  have hsum0 : 0 ≤ ∑ j : Fin M, w j.val := Finset.sum_nonneg (fun j _ => hw j.val)
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum0] at h40
  rw [Fin.sum_univ_eq_sum_range (fun j => w j)] at h40
  have hdivide : ((∑ j ∈ Finset.range M, 1 / ((j : ℝ) + 1)) / 1000) =
      ∑ j ∈ Finset.range M, w j := by simp only [w, div_eq_mul_inv, Finset.sum_mul]
  rw [← hdivide] at h40
  have hle := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)).1 h40
  norm_num at hle
  exact (not_lt_of_ge hle) (by simpa only [one_div] using hMsum)
