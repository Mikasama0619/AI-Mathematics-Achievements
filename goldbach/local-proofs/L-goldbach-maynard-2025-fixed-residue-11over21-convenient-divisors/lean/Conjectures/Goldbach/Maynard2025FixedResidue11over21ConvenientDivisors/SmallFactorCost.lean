import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallProducts

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem product_support {L : Factors} {I : Finset ℤ} {S : ℝ}
    (hl : (∀ q ∈ I, ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2 ∧ central S (z.1*z.2))) :
    ∀ q ∈ I, ∀ y ∈ products L q, central S y := by
  intro q hq y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact (hl q hq z hz).2.2

theorem factor_cost {e : ℝ} (he : 0 < e) :
    ∃ B : ℝ, 0 < B ∧ ∀ {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ}
      {Q R S X E : ℝ}, 1 ≤ Q → 1 ≤ S → S ≤ 4*Q*R → 2*S ≤ X → X^e ≤ E →
      I ⊆ smoothBox Q → (∀ q ∈ I, ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2 ∧ central S (z.1*z.2)) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      ∑ q ∈ I, ∑ y ∈ products L q, ‖grouped L v q y‖^2 ≤ B*Q^2*R*E := by
  obtain ⟨C,hC,h⟩ := divisor_bound (e/2) (by positivity)
  refine ⟨64*C^2,by positivity,?_⟩
  intro I L v Q R S X E hq hs hu hx he' hi hl hv
  have hx' : 0 < X := by linarith
  have hq' : 0 < Q := by linarith
  have hr : 0 < R := pos_of_mul_pos_right (by linarith : 0 < 4*Q*R) (by positivity)
  have hb : ∀ q ∈ I, ∀ y ∈ products L q, ‖grouped L v q y‖ ≤ C*X^(e/2) := by
    intro q h₀ y h₁
    have hy := product_support hl q h₀ y h₁
    have hy' : 0 < y := box_pos (by linarith : 0 < S) (central_mem (by linarith) hy)
    have hm : (y.natAbs:ℝ) ≤ X := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hy'.le]
      exact hy.2.trans hx
    apply (grouped_bound (fun z hz => ⟨(hl q h₀ z hz).1,(hl q h₀ z hz).2.1⟩) (hv q h₀)).trans
    exact (h _ (Int.natAbs_pos.mpr hy'.ne')).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by positivity)) hC.le)
  apply (outer_mass hq hs hu hi (product_support hl) hb).trans
  rw [mul_pow C,← Real.rpow_mul_natCast hx'.le]
  push_cast
  rw [show e/2*2 = e by ring]
  linarith only [mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ C^2*Q^2*R)]

end SmallRow

end FactorRow
end MaynardReduction
