import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallFactorCost

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem normalize_d2 {Z : ℂ} {N R Q E B C : ℝ} (hq : 0 < Q) (hr : 0 < R)
    (he : 0 < E) (hb : 0 < B) (hc : 0 < C)
    (hz : ‖Z‖^2 ≤ (B*Q^2*R*E)*(C*(N^4*Q^2*R^3/E^5))) :
    ‖Z / (((Q*R)^2:ℝ):ℂ)‖ ≤ √(B*C)*N^2/E^2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,mul_pow (√(B*C)),Real.sq_sqrt (by positivity)]
  apply (div_le_div_of_nonneg_right hz (sq_nonneg _)).trans
  exact le_of_eq (by field_simp <;> ring)

theorem d2_budget {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a d : ℤ} {S Q N R H X : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → a ≠ 0 →
      64*(a.natAbs:ℝ)*H*N^3*R ≤ X → (6*N*R*√Q)^2 ≤ X →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      I ⊆ smoothBox Q → (∀ q ∈ I, ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2 ∧ central S (z.1*z.2)) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ∀ z ∈ P, w q p ≠ 0 → w q z ≠ 0 → IsCoprime (u p) (base z)) →
      ∀ {E x : ℝ}, 0 < E → 0 < x → 2*S ≤ X → X^e ≤ E →
      X^e*H*x ≤ Q^2*R^2*N*E → X^e*H^2*x^2 ≤ Q^4*R^4*N^2*E →
      Q^2*R*E^6 ≤ x*N → N^6*Q^7*R^8*E^12 ≤ x^4 →
      ‖factoredForm a d P I L w v / (((Q*R)^2:ℝ):ℂ)‖ ≤ A*N^2/E^2 := by
  obtain ⟨C,hC,h⟩ := d3_budget he
  obtain ⟨B,hB,hb⟩ := factor_cost he
  refine ⟨√(B*C),by positivity,?_⟩
  intro a d S Q N R H X P I L v w hq hn hr hh hs hu ha hx hz hp hl hi hL hv hw hc E x
    hE hX hS hxe h₁ h₂ h₃ h₄
  have hq' : 0 < Q := by linarith
  have hr' : 0 < R := by linarith
  have h₅ := h (d := d) hq hn hr hh hs hu ha hx hz hp hl hi (product_support hL) hw hc
    hE hX h₁ h₂ h₃ h₄
  have h₆ := hb hq hs hu hS hxe hi hL hv
  rw [product_expansion]
  apply normalize_d2 hq' hr' hE hB hC
  apply (outer_cauchy _ _ _ _ _ _ _).trans
  exact mul_le_mul h₆ h₅
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end SmallRow

end FactorRow
end MaynardReduction
