import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreBrunTitchmarshSumOverModuliReciprocalTotient : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (f : ℕ → ℝ) (C x δ : ℝ), 0 < C → 1 < x → 0 < δ → (∀ q ∈ Q, 1 ≤ q) → (∀ q ∈ Q, f q ≤ C * x / ((Nat.totient q : ℝ) * Real.log x)) → Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ Finset.sum Q (fun q => 1 / (q : ℝ)) ≤ Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ ((∀ q ∈ Q, δ * (q : ℝ) ≤ (Nat.totient q : ℝ)) → Finset.sum Q f ≤ (C * x / (δ * Real.log x)) * Finset.sum Q (fun q => 1 / (q : ℝ)))) := by
  intro Q f C x δ hC hx hδ hQ hf
  have h1 : Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    calc
      f q ≤ C * x / ((Nat.totient q : ℝ) * Real.log x) := hf q hq
      _ = C * x / Real.log x * (1 / (Nat.totient q : ℝ)) := by ring
  have h2 : Finset.sum Q (fun q => 1 / (q : ℝ)) ≤ Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (hQ q hq)
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqpos)
    have hle : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
    exact one_div_le_one_div_of_le hφpos hle
  refine ⟨h1, h2, ?_⟩
  intro hδφ
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hcx_nonneg : 0 ≤ C * x / Real.log x := by positivity
  have hsum_le :
      Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ≤
        (1 / δ) * Finset.sum Q (fun q => 1 / (q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hQ q hq))
    have hδqpos : 0 < δ * (q : ℝ) := mul_pos hδ hqpos
    calc
      1 / (Nat.totient q : ℝ) ≤ 1 / (δ * (q : ℝ)) := one_div_le_one_div_of_le hδqpos (hδφ q hq)
      _ = 1 / δ * (1 / (q : ℝ)) := by ring
  calc
    Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) := h1
    _ ≤ (C * x / Real.log x) * ((1 / δ) * Finset.sum Q (fun q => 1 / (q : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_le hcx_nonneg
    _ = (C * x / (δ * Real.log x)) * Finset.sum Q (fun q => 1 / (q : ℝ)) := by ring
