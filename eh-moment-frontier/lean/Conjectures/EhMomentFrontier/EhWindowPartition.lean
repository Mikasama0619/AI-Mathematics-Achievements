import Mathlib

theorem Conjectures.EhMomentFrontier.EhWindowPartition : (by
  classical
  exact ∀ (S : Finset ℕ) {L K R : ℕ}, L ≤ K → K ≤ R → ∀ F : ℕ → ℕ → ℝ,
      let window := fun (S : Finset ℕ) (L R : ℕ) (F : ℕ → ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S, if i+L < j ∧ j ≤ i+R then F i j else 0
      window S L R F = window S L K F + window S K R F) := by
  intro S L K R hLK hKR F
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases h : j ≤ i + K
  · have hu : j ≤ i + R := by omega
    have hn : ¬ i + K < j := by omega
    simp [h, hu, hn]
  · have hl : i + L < j := by omega
    have hm : i + K < j := by omega
    simp [h, hl, hm]
