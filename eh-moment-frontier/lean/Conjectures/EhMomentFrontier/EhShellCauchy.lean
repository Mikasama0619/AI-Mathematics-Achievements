import Mathlib

theorem Conjectures.EhMomentFrontier.EhShellCauchy : (by
  classical
  exact ∀ {ι : Type*} (s : Finset ι) (z : ι → ℝ) (Q M : ℝ),
  (s.card:ℝ) ≤ Q → 0 ≤ Q → (∑ i ∈ s, z i^2) ≤ M →
  (∑ i ∈ s, z i)^2 ≤ Q*M) := by
  intro ι s z Q M hQ hQ0 hM
  have h0 : 0 ≤ ∑ i ∈ s, z i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  calc
    (∑ i ∈ s, z i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, z i ^ 2 :=
      sq_sum_le_card_mul_sum_sq (s := s) (f := z)
    _ ≤ Q * ∑ i ∈ s, z i ^ 2 := mul_le_mul_of_nonneg_right hQ h0
    _ ≤ Q * M := mul_le_mul_of_nonneg_left hM hQ0
