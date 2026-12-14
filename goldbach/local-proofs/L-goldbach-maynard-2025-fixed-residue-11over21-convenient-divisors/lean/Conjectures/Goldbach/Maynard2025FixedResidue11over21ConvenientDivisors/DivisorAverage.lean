import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseBump

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def gcdRatio (l m : ℕ) := (l.gcd m:ℝ)/m

theorem ratio_cancel {l b q : ℕ} (hl : 0 < l) (hb : 0 < b) (hq : 0 < q) :
    gcdRatio l (b*q) ≤ gcdRatio l q := by
  unfold gcdRatio
  rw [Nat.cast_mul]
  have h : ((l.gcd (b*q)):ℝ) ≤ (b:ℝ)*(l.gcd q:ℝ) := by
    exact_mod_cast gcd_scale l b q hb hl
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ b*q)).trans
  exact le_of_eq (by field_simp)

theorem ratio_average {Q : ℝ} {l b : ℕ} {I : Finset ℤ}
    (hQ : 0 < Q) (hl : 0 < l) (hb : 0 < b) (hi : I ⊆ smoothBox Q) :
    ∑ q ∈ I, gcdRatio l (b*q.natAbs) ≤ 3*(l.divisors.card:ℝ) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*Q/4)
  rw [mul_sum]
  apply le_trans (b := ∑ q ∈ I, (l.gcd q.natAbs:ℝ))
  · apply sum_le_sum
    intro q hq
    have hp := box_pos hQ (hi hq)
    have hp' := Int.natAbs_pos.mpr hp.ne'
    have hx : 3*Q/4 ≤ (q.natAbs:ℝ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le]
      exact (box_mem.mp (hi hq)).1
    apply (mul_le_mul_of_nonneg_left (ratio_cancel hl hb hp') (by positivity : 0 ≤ 3*Q/4)).trans
    unfold gcdRatio
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < q.natAbs)]
    linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (l.gcd q.natAbs:ℝ))]
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => Nat.cast_nonneg _)).trans
  exact (box_gcd_sum hQ hl).trans (le_of_eq (by ring))

end FactorRow
end MaynardReduction
