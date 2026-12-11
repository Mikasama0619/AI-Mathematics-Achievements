import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreAdditiveEnergyRepresentationL2CauchyLower : (letI := Classical.propDecidable;
∀ (A : Finset ℕ), let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; Finset.sum S r = A.card ^ 2 ∧ (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * Finset.sum S (fun s => (r s : ℝ) ^ 2)) := by
  letI := Classical.propDecidable
  intro A P S r
  have hfiber : P.card = Finset.sum S r := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    exact Finset.mem_image_of_mem (fun x : ℕ × ℕ => x.1 + x.2) hp
  have hsum : Finset.sum S r = A.card ^ 2 := by
    rw [← hfiber]
    simp [P, Finset.card_product, sq]
  refine ⟨hsum, ?_⟩
  have hcs : (Finset.sum S (fun s => (r s : ℝ))) ^ 2 ≤
      (S.card : ℝ) * Finset.sum S (fun s => (r s : ℝ) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hcast : Finset.sum S (fun s => (r s : ℝ)) = (A.card : ℝ) ^ 2 := by
    have hnat : ((Finset.sum S r : ℕ) : ℝ) = ((A.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsum
    simpa [Nat.cast_sum, Nat.cast_pow] using hnat
  calc
    (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
    _ = (Finset.sum S (fun s => (r s : ℝ))) ^ 2 := by rw [hcast]
    _ ≤ (S.card : ℝ) * Finset.sum S (fun s => (r s : ℝ) ^ 2) := hcs
