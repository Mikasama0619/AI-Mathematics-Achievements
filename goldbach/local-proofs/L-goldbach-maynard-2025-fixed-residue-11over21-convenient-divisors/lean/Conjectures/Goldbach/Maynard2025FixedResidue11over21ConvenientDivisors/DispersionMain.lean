import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.UnitAbel

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def sampleMass (M : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (bump (((j:ℝ)+1)/M):ℂ)

noncomputable def unitSample (m : ℕ) (M : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, unitFlag m (j+1)*(bump (((j:ℝ)+1)/M):ℂ)

theorem first_dispersion {ι : Type*} :
    ∃ B : ℝ, 0 < B ∧ ∀ (I : Finset ι) (q : ι → ℕ) (w : ι → ℂ) {M : ℝ} {n : ℕ},
      (∀ i ∈ I, q i ≠ 0) → 0 < M → 9*M/4 ≤ (n:ℝ) → (n:ℝ) ≤ 4*M →
      ‖(∑ i ∈ I, w i*unitSample (q i) M n) -
        (∑ i ∈ I, w i*((q i).totient:ℂ)/q i)*sampleMass M n‖ ≤
          B * ∑ i ∈ I, ‖w i‖*((q i).divisors.card:ℝ) := by
  obtain ⟨B,hB,h⟩ := unit_smooth_error
  refine ⟨B,hB,?_⟩
  intro I q w M n hq hm hn hu
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  let _ : NeZero (q i) := ⟨hq i hi⟩
  have he := h (m := q i) hm hn hu
  simp only [centeredUnit,sub_mul,sum_sub_distrib,← mul_sum] at he
  rw [mul_div_assoc,mul_assoc,← mul_sub,norm_mul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem log_absorption {M N Q D L B C : ℝ} (hq : 0 < Q) (hd : 0 < D)
    (hl : 0 < L) (hb : 0 ≤ B) (hc : 0 ≤ C) (hm : B*C*L ≤ M) :
    B*(C*N^2/(Q*D)) ≤ M*N^2/(Q*D*L) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ N^2*Q*D)]

end FactorRow
end MaynardReduction
