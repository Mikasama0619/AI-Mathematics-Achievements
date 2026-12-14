import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarThreshold
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallProduct

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem packet_kernel {R : ℝ} (hr : 0 < R) {b : ℤ} (hb : 0 < b) (l s : ℤ) :
    smoothKernel R l (s,b) = ∑ c ∈ smoothBox R, (bump (c/R):ℂ) *
      packet R l s (b.natAbs*c.natAbs) := by
  classical
  unfold smoothKernel kloosterman
  apply sum_congr rfl
  intro c hc
  rw [← Int.natAbs_mul,SmallRow.packet_terms (mul_pos hb (box_pos hr hc)),mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [SmallRow.unitTerm,smoothG,smoothPair,Complex.ofReal_mul]
  by_cases h : IsCoprime (s*d) (b*c) <;> simp [h,mul_assoc]

theorem packet_kernel_bound {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {R N X : ℝ} {b l : ℤ} (s : ℤ), 1 ≤ R → 1 ≤ N →
      0 < b → (b.natAbs:ℝ) ≤ (2*N)^2 → l ≠ 0 → (l.natAbs:ℝ) ≤ X →
      (6*N*√R)^2 ≤ X →
      ‖smoothKernel R l (s,b)‖ ≤ A*X^e*(R*√R*N) := by
  obtain ⟨A,hA,h⟩ := packet_scale he
  refine ⟨A,hA,?_⟩
  intro R N X b l s hr hn hb hB hl hL hx
  have hr' : 0 < R := by linarith
  have hu : (b.natAbs:ℝ) ≤ 16*N^2*(1:ℝ)^2 := by nlinarith [sq_nonneg N]
  have hx' : (6*N*1*√R)^2 ≤ X := by simpa using hx
  have ha := h (s := s) hr hn le_rfl hr' (by linarith) (Int.natAbs_pos.mpr hb.ne')
    hu hl hL hx' (Subset.refl (smoothBox R))
  rw [mul_one (R*√R*N)] at ha
  rw [packet_kernel hr' hb]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ha
  apply sum_le_sum
  intro c _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump_bounds _).2

end FactorRow
end MaynardReduction
