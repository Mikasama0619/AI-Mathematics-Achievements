import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Boxes
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace MaynardReduction
open Finset Filter Real ArithmeticFunction
noncomputable section

def psiError (a : ℤ) (x : ℝ) (q : ℕ) :=
  |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
    vonMangoldt n) - (1 / (q.totient : ℝ)) *
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), vonMangoldt n)|

def firstPart : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ δ η A : ℝ, 0 < δ → δ < 1/42 → 0 < η →
    lower δ η < upper δ η → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∑ q ∈ region x δ η a, psiError a x q ≤ C*x/(log x)^A

def secondPart : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ δ A : ℝ, 0 < δ → δ < 1/55 → 0 < A →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x Q : ℝ, x₀ ≤ x → 1 ≤ Q → Q ≤ x ^ (1/2+δ) →
      GoodWindow a δ A x Q

theorem from_boxes
    (hs : SmallInput)
    (hf : ∀ δ : ℝ, 0 < δ → δ < 1/55 → Few δ)
    (hp : ∀ a : ℤ, a ≠ 0 → BoxEstimate a (error a))
    (hw : ∀ a : ℤ, a ≠ 0 → BoxEstimate a (psiError a)) :
    firstPart ∧ secondPart := by
  constructor
  · intro a ha δ η A hd _ he _ hA
    exact convenient_estimate (fun _ _ => abs_nonneg _) (hw a ha) hd he hA
  · apply second hs hf
    intro a ha δ A hd hu hA
    apply large_of_prime hd hu hA
    intro B hB
    have h := admissible hd hu
    obtain ⟨C,hC,hx⟩ := convenient_estimate (fun _ _ => abs_nonneg _) (hp a ha)
      (hd.trans h.1) h.2.2.1 hB
    exact ⟨C,hC,eventually_atTop.mpr ⟨3,hx⟩⟩

end
end MaynardReduction
