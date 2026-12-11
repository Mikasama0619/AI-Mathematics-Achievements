import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.ExploreErdosFuchsRepresentationVarianceDoubling : (letI := Classical.propDecidable;
∀ (N : ℕ) (A : Finset ℕ), A.Nonempty → (∀ a ∈ A, a ≤ N) → let mu : ℝ := (Finset.sum A (fun a => (a : ℝ))) / (A.card : ℝ); Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) = 2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ∧ Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) ≤ (1 / 2) * (A.card : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
  intro N A hAne hAle mu
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast hAne.card_pos
  have hcard_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_zero : Finset.sum A (fun a => ((a : ℝ) - mu)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [mu]
    field_simp
    try ring
  have hdouble : Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) =
      2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) := by
    have hinner : ∀ a : ℕ, Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2) =
        (A.card : ℝ) * ((a : ℝ) - mu) ^ 2 + Finset.sum A (fun b => ((b : ℝ) - mu) ^ 2) := by
      intro a
      have hexp : ∀ b : ℕ, ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2 =
          ((a : ℝ) - mu) ^ 2 + (2 * ((a : ℝ) - mu)) * ((b : ℝ) - mu) + ((b : ℝ) - mu) ^ 2 :=
        fun b => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hsum_zero, mul_zero, add_zero]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hdouble, ?_⟩
  rw [hdouble]
  have hmid : Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) =
      Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) + (A.card : ℝ) * (mu - (N : ℝ) / 2) ^ 2 := by
    have hsq : ∀ a : ℕ, ((a : ℝ) - (N : ℝ) / 2) ^ 2 =
        ((a : ℝ) - mu) ^ 2 + (2 * (mu - (N : ℝ) / 2)) * ((a : ℝ) - mu) + (mu - (N : ℝ) / 2) ^ 2 :=
      fun a => by ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  have hvar_le : Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ≤
      Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) := by
    have hnn : 0 ≤ (A.card : ℝ) * (mu - (N : ℝ) / 2) ^ 2 := by positivity
    linarith
  have hpop : Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) ≤ (A.card : ℝ) * ((N : ℝ) ^ 2 / 4) := by
    calc Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2)
        ≤ Finset.sum A (fun _ => (N : ℝ) ^ 2 / 4) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have haN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAle a ha
          nlinarith
      _ = (A.card : ℝ) * ((N : ℝ) ^ 2 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  nlinarith
