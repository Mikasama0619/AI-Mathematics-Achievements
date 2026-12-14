import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketPhase

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem point_count {S : Finset FactorRow} {U K V : Finset ℤ}
    (hr : ∀ b ∈ S, b.Ranges U K V) (L H : Finset ℤ) (a : ℤ) :
    (phasePoints L H a S).card ≤ mainCount H U K V := by
  have hc : S.card ≤ (U ×ˢ U ×ˢ K ×ˢ K ×ˢ V).card := by
    apply card_le_card_of_injOn fun b => (b.n,b.m,b.k,b.j,b.q)
    · intro b hb
      obtain ⟨hn,hm,hk,hj,hq⟩ := hr b hb
      exact mem_product.mpr ⟨hn,mem_product.mpr ⟨hm,mem_product.mpr ⟨hk,mem_product.mpr ⟨hj,hq⟩⟩⟩⟩
    rintro ⟨n,k,m,j,q⟩ _ ⟨n',k',m',j',q'⟩ _ h
    simp only [Prod.mk.injEq,FactorRow.mk.injEq] at h ⊢
    tauto
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_product]
  apply (Nat.mul_le_mul_right _ hc).trans
  simp only [mainCount,card_product]
  exact le_of_eq (by ring)

theorem packet_cost {x N Q R B A : ℝ} {H U K V : Finset ℤ} {S : Finset FactorRow}
    (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R) (hb : 0 < B) (ha : 0 < A)
    (hc : CardRanges H U K V x N Q R B) (hs : ∀ b ∈ S, b.Ranges U K V)
    (hf : (H.card:ℝ)^2*N*B^5 ≤ 16*√R)
    (L : Finset ℤ) (a : ℤ) :
    ((phasePoints L H a S).card:ℝ)*(A*B*(R*√R*N)) ≤
      4^7*A*target N Q R B := by
  have hm : (mainCount H U K V:ℝ) ≤ (H.card:ℝ)^2*(4*N)^2*(4*(N/Q))^2*(4*Q) := by
    obtain ⟨_,h₁,h₂,h₃⟩ := hc
    unfold mainCount
    push_cast
    gcongr
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (point_count hs L H a)).trans hm)
    (by positivity : 0 ≤ A*B*(R*√R*N))).trans
  have h₀ := mul_le_mul_of_nonneg_right hf (sqrt_nonneg R)
  rw [mul_assoc 16,← sq,Real.sq_sqrt hr.le] at h₀
  unfold target
  field_simp
  linarith only [h₀]

theorem packet_exponents {x n q r t : ℝ} {H U K V : Finset ℤ}
    (hx : 1 ≤ x) (hc : CardRanges H U K V x (x^n) (x^q) (x^r) (x^t))
    (hs : 6*n+4*q+7*r+14*t ≤ 4) :
    (H.card:ℝ)^2*x^n*(x^t)^5 ≤ 16*√(x^r) := by
  have hx' : 0 < x := by linarith
  have h : (x^n)^3*(x^q)^2*(x^r)^4*(x^t)^7 ≤ x^2*√(x^r) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx'.le,
      ← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_natCast x 2,← Real.rpow_add hx',← Real.rpow_add hx',← Real.rpow_add hx',
      ← Real.rpow_add hx']
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [hs]
  apply le_trans (b := (4*(x^q*(x^r)^2*x^n*x^t/x))^2*x^n*(x^t)^5)
  · have := hc.freq
    gcongr
  field_simp
  linarith only [h]

end FactorRow
end MaynardReduction
