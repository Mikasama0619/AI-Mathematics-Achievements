import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallProduct

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

noncomputable def energyAt (S : ℝ) (a d q : ℤ) (P : Finset SmallRow) (w : SmallRow → ℂ) :=
  ∑ y ∈ smoothBox S, bump (y/S)*‖∑ p ∈ P, w p*rowTerm a d q y p‖^2

noncomputable def correlation (S : ℝ) (a d q : ℤ) (w : SmallRow → ℂ) (p z : SmallRow) :=
  ∑ y ∈ smoothBox S, (bump (y/S):ℂ)*((w p*rowTerm a d q y p)*star (w z*rowTerm a d q y z))

theorem energy_expand (S : ℝ) (a d q : ℤ) (P : Finset SmallRow) (w : SmallRow → ℂ) :
    energyAt S a d q P w = ‖∑ v ∈ P ×ˢ P, correlation S a d q w v.1 v.2‖ := by
  have he : (energyAt S a d q P w:ℂ) = ∑ v ∈ P ×ˢ P, correlation S a d q w v.1 v.2 := by
    unfold energyAt correlation
    rw [Complex.ofReal_sum,sum_comm]
    apply sum_congr rfl
    intro y _
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,
      star_sum,sum_mul,sum_product]
    simp only [mul_sum]
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun y _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _)

theorem correlation_le {N R H : ℝ} {p z : SmallRow} (hp : Valid p N R H) (hz : Valid z N R H)
    {q : ℤ} (hq : 0 < q) {w : SmallRow → ℂ} (hw : ‖w p‖ ≤ 1) (hv : ‖w z‖ ≤ 1)
    (hc : w p ≠ 0 → w z ≠ 0 → IsCoprime (u p) (base z) ∧ IsCoprime (u z) (base p))
    (S : ℝ) (a d : ℤ) :
    ‖correlation S a d q w p z‖ ≤
      ‖packet S (a*cross p z) (u p*u z*d) ((base p*base z).natAbs*q.natAbs)‖ := by
  by_cases h₁ : w p = 0
  · simp [correlation,h₁]
  by_cases h₂ : w z = 0
  · simp [correlation,h₂]
  have hm : 0 < base p*base z*q :=
    mul_pos (mul_pos (mul_pos hp.np hp.rp) (mul_pos hz.np hz.rp)) hq
  have ht : correlation S a d q w p z = w p*star (w z)*
      packet S (a*cross p z) (u p*u z*d) ((base p*base z).natAbs*q.natAbs) := by
    rw [← Int.natAbs_mul,packet_terms hm,mul_sum,correlation]
    apply sum_congr rfl
    intro y _
    rw [star_mul,← row_product hp hz (hc h₁ h₂).1 (hc h₁ h₂).2 hq a d y]
    ring
  rw [ht,norm_mul,norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hv)

end SmallRow

end FactorRow
end MaynardReduction
