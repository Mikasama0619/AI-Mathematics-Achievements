import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallD4

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem diagonal_budget {N Q R H K E x : ℝ} (hn : 0 ≤ N) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (he : 0 < E) (hx : 0 < x) (hh : K*H*x ≤ Q^2*R^2*N*E)
    (hlim : Q^2*R*E^6 ≤ x*N) :
    K*(Q^2*R^2*N^2*H) ≤ N^4*Q^2*R^3/E^5 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Q^2*R^2*N^2*E^5),
    mul_le_mul_of_nonneg_right hlim (by positivity : 0 ≤ Q^2*R^3*N^3)]

theorem d4_budget {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a d : ℤ} {S Q N R H X : ℝ} {P : Finset SmallRow}
      {U : Finset (SmallRow × SmallRow)} {I : SmallRow → SmallRow → Finset ℤ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → a ≠ 0 →
      64*(a.natAbs:ℝ)*H*N^3*R ≤ X → (6*N*R*√Q)^2 ≤ X →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      U ⊆ P ×ˢ P → (∀ w ∈ U, I w.1 w.2 ⊆ smoothBox Q) →
      ∀ {E x : ℝ}, 0 < E → 0 < x →
      X^e*H*x ≤ Q^2*R^2*N*E → X^e*H^2*x^2 ≤ Q^4*R^4*N^2*E →
      Q^2*R*E^6 ≤ x*N → N^6*Q^7*R^8*E^12 ≤ x^4 →
      ∑ w ∈ U, pairMass S a d (I w.1 w.2) w.1 w.2 ≤
        C*(N^4*Q^2*R^3/E^5) := by
  obtain ⟨C,hC,h⟩ := d4_estimate he
  refine ⟨2*C,by positivity,?_⟩
  intro a d S Q N R H X P U I hq hn hr hh hs hu ha hx hz hp hl hsub hi E x hE hX h₁ h₂ h₃ h₄
  have hn' : 0 ≤ N := by linarith
  have hr' : 0 ≤ R := by linarith
  have hq' : 0 ≤ Q := by linarith
  have hlim : N^3*Q^3*√Q*R^4*E^6 ≤ x^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    simp only [mul_pow,Real.sq_sqrt hq']
    linarith only [h₄]
  apply (h hq hn hr hh hs hu ha hx hz hp hl hsub hi).trans
  have hd := diagonal_budget hn' hq' hr' hE hX h₁ h₃
  have ho := off_budget hn' hq' hr' hE hX h₂ hlim
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hd ho) hC.le]

end SmallRow

end FactorRow
end MaynardReduction
