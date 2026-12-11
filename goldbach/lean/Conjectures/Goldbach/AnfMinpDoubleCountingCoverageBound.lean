import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.AnfMinpDoubleCountingCoverageBound : (by
  classical
  exact
    ∀ L X : ℕ, 2 ≤ L → 2 ≤ X →
      ((Finset.Icc 2 X).filter (fun m =>
        ∃ p ∈ (Finset.Icc 2 L).filter Nat.Prime, p ≤ 2 * m ∧ (2 * m - p).Prime)).card ≤
      ((Finset.Icc 2 L).filter Nat.Prime).card *
      ((Finset.Icc 2 (2 * X)).filter Nat.Prime).card) := by
  intro L X _ _
  set A := (Finset.Icc 2 L).filter Nat.Prime
  set B := (Finset.Icc 2 (2 * X)).filter Nat.Prime
  set S := (Finset.Icc 2 X).filter (fun m =>
    ∃ p ∈ A, p ≤ 2 * m ∧ (2 * m - p).Prime)
  have hsub : S ⊆ (A ×ˢ B).image (fun x => (x.1 + x.2) / 2) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨_, hmX⟩, p, hpA, hple, hqprime⟩
    rw [Finset.mem_image]
    refine ⟨(p, 2 * m - p), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨hpA, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hqprime.two_le, by omega⟩, hqprime⟩
    · dsimp only
      omega
  calc S.card ≤ ((A ×ˢ B).image (fun x => (x.1 + x.2) / 2)).card := Finset.card_le_card hsub
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B
