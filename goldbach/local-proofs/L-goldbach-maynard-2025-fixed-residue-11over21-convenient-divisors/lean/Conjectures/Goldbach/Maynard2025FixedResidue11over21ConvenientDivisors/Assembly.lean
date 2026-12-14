import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Small
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Aggregate

namespace MaynardReduction
open Finset Filter Real

def Few (δ : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, x ^ (499/1000 : ℝ) ≤ Q → Q ≤ x ^ (1/2+δ) →
    ((exceptional Q (x ^ lo δ) (x ^ hi δ)).card : ℝ) ≤ (88/5)*δ*Q

def LargeMean (a : ℤ) (δ A : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, x ^ (499/1000 : ℝ) ≤ Q → Q ≤ x ^ (1/2+δ) →
    ∑ q ∈ window Q \ exceptional Q (x ^ lo δ) (x ^ hi δ), price a x q ≤
      2/5*δ*Q*(x/(log x)^A)

def SmallInput : Prop :=
  ∃ (L : ℝ → ℝ) (E : ℝ → ℕ → ℝ),
    (∀ x, 0 ≤ x → Controls x (L x) (E x)) ∧
    (∀ x q, 0 ≤ E x q) ∧ MeanInput E

theorem second (hs : SmallInput)
    (hf : ∀ δ : ℝ, 0 < δ → δ < 1/55 → Few δ)
    (hl : ∀ a : ℤ, a ≠ 0 → ∀ δ A : ℝ, 0 < δ → δ < 1/55 → 0 < A → LargeMean a δ A) :
    ∀ a : ℤ, a ≠ 0 → ∀ δ A : ℝ, 0 < δ → δ < 1/55 → 0 < A →
      ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x Q : ℝ, x₀ ≤ x → 1 ≤ Q → Q ≤ x ^ (1/2+δ) →
        GoodWindow a δ A x Q := by
  obtain ⟨L,E,hc,he,hbv⟩ := hs
  intro a ha δ A hd hu hA
  obtain ⟨X,hX⟩ := eventually_atTop.1
    (((small_window a hd hA hc he hbv).and (hf δ hd hu)).and (hl a ha δ A hd hu hA))
  refine ⟨max 3 X, le_max_left _ _,?_⟩
  intro x Q hx hq hQ
  obtain ⟨hx3,hxx⟩ := max_le_iff.mp hx
  obtain ⟨⟨hsmall,hfew⟩,hlarge⟩ := hX x hxx
  rcases le_total Q (x ^ (499/1000 : ℝ)) with h|h
  · exact hsmall Q hq h
  · exact good_of_sum (by linarith) hq (hfew Q h hQ) (hlarge Q h hQ)

end MaynardReduction
