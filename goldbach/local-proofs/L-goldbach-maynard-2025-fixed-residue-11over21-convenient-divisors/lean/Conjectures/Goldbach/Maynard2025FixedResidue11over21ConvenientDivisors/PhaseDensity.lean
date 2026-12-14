import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhasePopulation

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem phase_density {X D : ℕ} {S : Finset FactorRow} {L H U K V : Finset ℤ}
    {a : ℤ} (hx : 2 ≤ X) (ha : a ≠ 0) (ha' : a.natAbs ≤ X)
    (hg : ∀ b ∈ S, b.Good) (hr : ∀ b ∈ S, b.Ranges U K V)
    (hs : ∀ b ∈ S, Height X b) (hz : (0:ℤ) ∉ H) (hh : ∀ z ∈ H, z.natAbs ≤ X)
    (hl : ∀ l ∈ frequencies S H a, l.natAbs ≤ X^6)
    (hd : ∀ n ≤ (X^2)^4, n.divisors.card ≤ D) :
    (phasePoints L H a S).card ≤ (L.card*V.card*H.card*K.card^2 +
      L.card*V.card*H.card*K.card*U.card*(D*2))*D := by
  have h₁ {p : Point} (hp : p ∈ phasePoints L H a S) : p.1 ∈ S ∧ p.2.1 ∈ H ∧ p.2.2 ∈ H := by
    obtain ⟨hb,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨hb,mem_product.mp hy⟩
  have h₂ {p : Point} (hp : p ∈ phasePoints L H a S) :
      (defect a p).natAbs ≤ (X^2)^4 ∧ (residueTail a p).natAbs ≤ (X^2)^4 := by
    apply phase_height hx ha' (hs _ (h₁ hp).1) (hh _ (h₁ hp).2.1)
    by_cases he : label a p = 0
    · simp [he]
    exact hl _ (mem_erase.mpr ⟨he,mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩⟩)
  apply phase_population ha (fun p hp => hg p.1 (h₁ hp).1)
  · intro p hp
    exact ⟨fun he => hz (he ▸ (h₁ hp).2.1),fun he => hz (he ▸ (h₁ hp).2.2)⟩
  · exact fun p hp => ⟨(mem_filter.mp hp).2,(h₁ hp).2.1,hr _ (h₁ hp).1⟩
  · exact fun p hp => hd _ (h₂ hp).1
  · exact fun p hp => hd _ (h₂ hp).2

theorem density_cost {x N Q R B D : ℝ} {H U K V : Finset ℤ}
    (hn : 0 < N) (hq : 1 ≤ Q) (hd : 1 ≤ D) (hc : CardRanges H U K V x N Q R B)
    (L : Finset ℤ) :
    ((L.card:ℝ)*V.card*H.card*K.card^2 +
      (L.card:ℝ)*V.card*H.card*K.card*U.card*(D*2))*D ≤
        192*L.card*H.card*N^2*D^2 := by
  have hq' : 0 < Q := by linarith
  have hd' : 0 < D := by linarith
  obtain ⟨_,h₁,h₂,h₃⟩ := hc
  apply le_trans (b := ((L.card:ℝ)*(4*Q)*H.card*(4*(N/Q))^2 +
    (L.card:ℝ)*(4*Q)*H.card*(4*(N/Q))*(4*N)*(D*2))*D)
  · gcongr
  have h₀ : 1 ≤ Q*D := one_le_mul_of_one_le_of_one_le hq hd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ (L.card:ℝ)*H.card)]

end FactorRow
end MaynardReduction
