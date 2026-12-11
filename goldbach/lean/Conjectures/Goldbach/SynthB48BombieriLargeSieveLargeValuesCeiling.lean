import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB48BombieriLargeSieveLargeValuesCeiling : (letI := Classical.propDecidable;
∀ (Q N : ℕ) (S_sq : ℕ → ℝ) (R_cnt : ℕ → ℕ) (E2 V : ℝ),
  1 ≤ Q → 1 ≤ N → 0 ≤ E2 → 0 < V →
  (∀ q ∈ Finset.Icc 1 Q, 0 ≤ S_sq q) →
  (∀ q ∈ Finset.Icc 1 Q, (R_cnt q : ℝ) * V ^ 2 ≤ S_sq q) →
  (Finset.sum (Finset.Icc 1 Q) (fun q => ((q : ℝ) / (Nat.totient q : ℝ)) * S_sq q) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * E2) →
  (Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * E2) ∧
  ((Finset.sum (Finset.Icc 1 Q) (fun q => (R_cnt q : ℝ))) ≤ (((N : ℝ) + (Q : ℝ) ^ 2) * E2) / V ^ 2) ∧
  (((Q : ℝ) ^ 2 ≤ (N : ℝ)) →
    (Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤ 2 * (N : ℝ) * E2) ∧
    ((Finset.sum (Finset.Icc 1 Q) (fun q => (R_cnt q : ℝ))) ≤ (2 * (N : ℝ) * E2) / V ^ 2))) := by
  intro Q N S_sq R_cnt E2 V hQ hN hE2 hV hSnn hmarkov hls
  have hV2 : 0 < V ^ 2 := by positivity
  have h1 : Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * E2 := by
    have hle : Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤
        Finset.sum (Finset.Icc 1 Q) (fun q => ((q : ℝ) / (Nat.totient q : ℝ)) * S_sq q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
      have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hq_pos
      have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.totient_le q
      have hratio : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := (one_le_div htot_pos).mpr htot_le
      have hS := hSnn q hq
      nlinarith
    exact le_trans hle hls
  have h2 : Finset.sum (Finset.Icc 1 Q) (fun q => (R_cnt q : ℝ)) ≤
      (((N : ℝ) + (Q : ℝ) ^ 2) * E2) / V ^ 2 := by
    rw [le_div_iff₀ hV2, Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum fun q hq => hmarkov q hq) h1
  refine ⟨h1, h2, ?_⟩
  intro hQN
  have hbound : ((N : ℝ) + (Q : ℝ) ^ 2) * E2 ≤ 2 * (N : ℝ) * E2 := by nlinarith
  refine ⟨le_trans h1 hbound, ?_⟩
  exact le_trans h2 (div_le_div_of_nonneg_right hbound (le_of_lt hV2))
