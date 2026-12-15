import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- One admissible window starts below the block endpoint but crosses the height threshold.

theorem Conjectures.Cuts.Refutedd552d31165cb31627e3a8f6 : ¬ (∀ (c C2 : ℝ), 1 ≤ c → c ≤ 4 → 0 < C2 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (Y T1 T2 : ℝ) (M : ℕ) (t l E : Fin M → ℝ),
      Real.exp 6 ≤ Y → 0 ≤ T1 → T1 < T2 → T2 ≤ Y →
      let DY : ℝ := Y / (Real.log Y) ^ 2
      (∀ j : Fin M, 10 ≤ t j ∧ l j = c * Real.sqrt (t j) ∧ 0 ≤ E j ∧ E j ≤ C2 * (l j) ^ 2 * (Real.log Y) ^ 2) →
      (∀ j k : Fin M, j < k → t j + l j / 2 ≤ t k) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => t j < T2 ∧ T1 < t j + l j ∧ DY ≤ t j + l j), E j)
        ≤ (if DY / 2 ≤ T2 then C * T2 * (Real.log Y) ^ 2 else 0)) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 4 1 (by norm_num) (by norm_num) (by norm_num)
  have he7 : Real.exp 7 = Real.exp 1 ^ (7 : ℕ) := by
    simp [← Real.exp_nat_mul]
  have hlo : (1078 : ℝ) < Real.exp 7 := by
    rw [he7]
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
      exact (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    calc
      (1078 : ℝ) < (2718 / 1000 : ℝ) ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by decide)
  have hhi : Real.exp 7 < (45 / 2 : ℝ) * 49 := by
    rw [he7]
    have he : Real.exp 1 < (272 / 100 : ℝ) := by
      exact Real.exp_one_lt_d9.trans (by norm_num)
    calc
      Real.exp 1 ^ 7 < (272 / 100 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide)
      _ < (45 / 2 : ℝ) * 49 := by norm_num
  have hroot : (25 / 8 : ℝ) < Real.sqrt 10 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hpos : 0 < (10 : ℝ) + 4 * Real.sqrt 10 := by linarith
  have hselect : Real.exp 7 / (7 : ℝ) ^ 2 ≤ (10 : ℝ) + 4 * Real.sqrt 10 := by
    norm_num at *
    linarith
  have hoff : ¬ ((Real.exp 7 / (7 : ℝ) ^ 2) / 2 ≤ (11 : ℝ)) := by
    norm_num at *
    linarith
  have hE (j : Fin 1) : (10 : ℝ) ≤ 10 ∧ 4 * Real.sqrt 10 = 4 * Real.sqrt 10 ∧
      0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 * (4 * Real.sqrt 10) ^ 2 * (Real.log (Real.exp 7)) ^ 2 := by
    rw [Real.log_exp, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfin (j k : Fin 1) (hjk : j < k) : (10 : ℝ) + (4 * Real.sqrt 10) / 2 ≤ 10 := by
    exact (hjk.ne (Subsingleton.elim j k)).elim
  have hbad := hC (Real.exp 7) 0 11 1 (fun _ => 10) (fun _ => 4 * Real.sqrt 10)
    (fun _ => 1) (Real.exp_le_exp.mpr (by norm_num)) (by norm_num) (by norm_num)
    (by linarith) hE hfin
  norm_num [Real.log_exp, hpos] at hbad hselect hoff
  rw [ite_eq_left hselect, ite_eq_right (not_le_of_gt hoff)] at hbad
  norm_num at hbad

