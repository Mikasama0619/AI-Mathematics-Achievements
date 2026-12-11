import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.ExploreSmoothRoughDickmanComplementConservation : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (y : ℕ), 2 ≤ y → (∀ n ∈ A, 2 ≤ n) → let S := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y); let R := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → y < p); let M := A \ (S ∪ R); Disjoint S R ∧ A.card = S.card + R.card + M.card) := by
  classical
  intro A y _hy hA
  dsimp only
  set S := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)
  set R := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → y < p)
  set M := A \ (S ∪ R)
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro n hnS hnR
    have hnA : n ∈ A := (Finset.mem_filter.mp hnS).1
    have hS : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y := (Finset.mem_filter.mp hnS).2
    have hR : ∀ p : ℕ, Nat.Prime p → p ∣ n → y < p := (Finset.mem_filter.mp hnR).2
    have hne1 : n ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.le_refl 2) (hA n hnA))
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
    exact Nat.not_le_of_gt (hR p hp hpn) (hS p hp hpn)
  refine ⟨hdisj, ?_⟩
  have hsub : S ∪ R ⊆ A := by
    intro n hn
    rcases Finset.mem_union.mp hn with hnS | hnR
    · exact (Finset.mem_filter.mp hnS).1
    · exact (Finset.mem_filter.mp hnR).1
  have hcard_union : (S ∪ R).card = S.card + R.card := Finset.card_union_of_disjoint hdisj
  have hcard_add : M.card + (S ∪ R).card = A.card := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hcard_add, hcard_union, Nat.add_comm]
  congr 2
  ext x
  simp [M]
