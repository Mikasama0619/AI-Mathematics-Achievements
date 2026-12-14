import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.UnitDiscrepancy
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BumpDifference

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem prefix_abel (n : ℕ) (f g : ℕ → ℂ) (hg : g n = 0) :
    ∑ j ∈ range n, f j*g j =
      ∑ j ∈ range n, (∑ i ∈ range (j+1), f i)*(g j - g (j+1)) := by
  let F := fun j => (∑ i ∈ range j, f i)*g j
  have h : F n - F 0 = 0 := by simp [F,hg]
  rw [← sum_range_sub] at h
  rw [← sub_eq_zero,← h,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold F
  rw [sum_range_succ]
  ring

theorem unit_smooth_error :
    ∃ B : ℝ, 0 < B ∧ ∀ {m : ℕ} [NeZero m] {M : ℝ} {n : ℕ}, 0 < M →
      9*M/4 ≤ (n:ℝ) → (n:ℝ) ≤ 4*M →
      ‖∑ j ∈ range n, centeredUnit m j*(bump (((j:ℝ)+1)/M):ℂ)‖ ≤ B*m.divisors.card := by
  obtain ⟨C,hC,h⟩ := step_bound 1 bump_smooth bump_compact
  refine ⟨4*C,by positivity,?_⟩
  intro m inst M n hm hn hu
  let g (j : ℕ) : ℂ := bump (((j:ℝ)+1)/M)
  have hg : g n = 0 := by
    have hz : bump (((n:ℝ)+1)/M) = 0 := by
      by_contra h'
      linarith [(div_lt_iff₀ hm).mp (bump_support h').2]
    simp [g,hz]
  rw [prefix_abel n (centeredUnit m) g hg]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range n, (m.divisors.card:ℝ)*(C*(1/M)))
  · apply sum_le_sum
    intro j _
    rw [norm_mul]
    apply mul_le_mul (unit_discrepancy _) _ (norm_nonneg _) (by positivity)
    have hd := h (1/M) (by positivity) (((j:ℝ)+1)/M)
    simp only [diffStep,pow_one] at hd
    rw [norm_sub_rev]
    unfold g
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,
      add_div ((j:ℝ)+1) 1]
    exact hd
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  exact le_of_eq (by field_simp)

end FactorRow
end MaynardReduction
