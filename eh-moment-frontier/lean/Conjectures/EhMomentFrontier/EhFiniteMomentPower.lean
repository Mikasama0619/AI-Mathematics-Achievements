import Mathlib

theorem Conjectures.EhMomentFrontier.EhFiniteMomentPower : (by
  classical
  exact ∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ),
  1 ≤ p → (∀ i ∈ s, 0 ≤ f i) →
  (∑ i ∈ s, f i)^p ≤ (s.card:ℝ)^(p-1) * ∑ i ∈ s, f i^p) := by
  intro ι s f p hp hf
  exact Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp hf
