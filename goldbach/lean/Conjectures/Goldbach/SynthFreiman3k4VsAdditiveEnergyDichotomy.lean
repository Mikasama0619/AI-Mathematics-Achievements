import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthFreiman3k4VsAdditiveEnergyDichotomy : (letI := Classical.propDecidable;
∀ (A : Finset ℤ), 2 ≤ A.card → let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b)); let r : ℤ → ℕ := fun s => (A.filter (fun a => s - a ∈ A)).card; let E : ℕ := Finset.sum S (fun s => r s ^ 2); (Finset.sum S r = A.card ^ 2 ∧ A.card ^ 4 ≤ S.card * E) ∧ (3 * A.card - 3 ≤ S.card ∨ A.card ^ 4 ≤ (3 * A.card - 4) * E)) := by
  intro A hA S r E
  have hsum_r : Finset.sum S r = A.card ^ 2 := by
    have hrewrite : ∀ s : ℤ, r s = Finset.sum A (fun a => if s - a ∈ A then 1 else 0) := by
      intro s
      simp only [r, Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : s - a ∈ A <;> simp [h]
    calc Finset.sum S r = Finset.sum S (fun s => Finset.sum A (fun a => if s - a ∈ A then 1 else 0)) := by
          refine Finset.sum_congr rfl fun s _ => hrewrite s
      _ = Finset.sum A (fun a => Finset.sum S (fun s => if s - a ∈ A then 1 else 0)) := Finset.sum_comm
      _ = Finset.sum A (fun _ => A.card) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.sum_filter]
          have heq : S.filter (fun s => s - a ∈ A) = A.image (fun b => a + b) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_image, S, Finset.mem_biUnion]
            constructor
            · rintro ⟨_, hs⟩
              exact ⟨s - a, hs, by ring⟩
            · rintro ⟨b, hb, rfl⟩
              exact ⟨⟨a, ha, b, hb, rfl⟩, by simpa using hb⟩
          rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : (A.image (fun b => a + b)).card = A.card :=
            Finset.card_image_of_injective A (fun x y hxy => by linarith)
          simpa using h1
      _ = A.card ^ 2 := by
          simp [Finset.sum_const, sq]
  have hcs : (Finset.sum S r) ^ 2 ≤ S.card * E := by
    have hnonneg : (0 : ℤ) ≤ Finset.sum S (fun s => Finset.sum S (fun t => ((r s : ℤ) - (r t : ℤ)) ^ 2)) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => sq_nonneg _
    have hexpand : Finset.sum S (fun s => Finset.sum S (fun t => ((r s : ℤ) - (r t : ℤ)) ^ 2)) =
        2 * (S.card : ℤ) * (E : ℤ) - 2 * ((Finset.sum S r : ℕ) : ℤ) ^ 2 := by
      have h1 : ∀ s : ℤ, Finset.sum S (fun t => ((r s : ℤ) - (r t : ℤ)) ^ 2) =
          (S.card : ℤ) * (r s : ℤ) ^ 2 - (2 * (r s : ℤ)) * Finset.sum S (fun t => (r t : ℤ)) +
          Finset.sum S (fun t => (r t : ℤ) ^ 2) := by
        intro s
        have hsq : ∀ t : ℤ, ((r s : ℤ) - (r t : ℤ)) ^ 2 =
            (r s : ℤ) ^ 2 - (2 * (r s : ℤ)) * (r t : ℤ) + (r t : ℤ) ^ 2 := fun t => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      have hE : (E : ℤ) = Finset.sum S (fun s => (r s : ℤ) ^ 2) := by
        dsimp only [E]; push_cast; rfl
      have hSR : ((Finset.sum S r : ℕ) : ℤ) = Finset.sum S (fun s => (r s : ℤ)) := by
        push_cast; rfl
      rw [hE, hSR, ← Finset.mul_sum]
      ring
    have hle : ((Finset.sum S r : ℕ) : ℤ) ^ 2 ≤ (S.card : ℤ) * (E : ℤ) := by linarith
    exact_mod_cast hle
  have h4 : A.card ^ 4 ≤ S.card * E := by
    have hpow : (A.card ^ 2) ^ 2 = A.card ^ 4 := by ring
    rw [← hpow, ← hsum_r]
    exact hcs
  refine ⟨⟨hsum_r, h4⟩, ?_⟩
  by_cases hS : 3 * A.card - 3 ≤ S.card
  · exact Or.inl hS
  · right
    have hSlt : S.card ≤ 3 * A.card - 4 := by omega
    exact le_trans h4 (Nat.mul_le_mul_right E hSlt)
