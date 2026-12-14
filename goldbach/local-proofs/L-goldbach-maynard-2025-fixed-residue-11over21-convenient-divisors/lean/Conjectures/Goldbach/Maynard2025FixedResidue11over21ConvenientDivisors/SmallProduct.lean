import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallBudget

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

noncomputable def unitTerm (l b m : ℤ) : ℂ := by
  classical
  exact if IsCoprime b m then exponential l b m.natAbs else 0

noncomputable def rowTerm (a d q y : ℤ) (p : SmallRow) :=
  unitTerm (a*num p) (u p*(d*y)) (base p*q)

theorem packet_terms {m : ℤ} (hm : 0 < m) (l b : ℤ) (S : ℝ) :
    packet S l b m.natAbs =
      ∑ y ∈ smoothBox S, (bump (y/S):ℂ)*unitTerm l (b*y) m := by
  classical
  let _ : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm.ne'⟩
  rw [packet,dite_eq_right (Int.natAbs_ne_zero.mpr hm.ne')]
  apply sum_congr rfl
  intro y _
  rw [inverseWave,unitTerm,char_exponential,← Int.cast_mul]
  simp only [coe_unit]

theorem row_product {N R H : ℝ} {p z : SmallRow} (hp : Valid p N R H) (hz : Valid z N R H)
    (hx : IsCoprime (u p) (base z)) (hy : IsCoprime (u z) (base p))
    {q : ℤ} (hq : 0 < q) (a d y : ℤ) :
    rowTerm a d q y p * star (rowTerm a d q y z) =
      unitTerm (a*cross p z) (u p*u z*d*y) (base p*base z*q) := by
  classical
  have he : IsCoprime (u p*u z*(d*y)) (base p*base z*q) ↔
      IsCoprime (u p*(d*y)) (base p*q) ∧ IsCoprime (u z*(d*y)) (base z*q) := by
    simp only [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff]
    grind
  rw [mul_assoc (u p*u z) d y]
  by_cases h : IsCoprime (u p*u z*(d*y)) (base p*base z*q)
  · simp only [rowTerm,unitTerm,h,(he.mp h).1,(he.mp h).2,ite_true]
    rw [← cross_phase hp hz hq a d y h,div_eq_mul_inv,
      Complex.inv_eq_conj (exponential_norm _ _ _),Complex.star_def]
  rw [unitTerm,ite_eq_right h]
  rcases not_and_or.mp (mt he.mpr h) with h₁ | h₂
  · simp [rowTerm,unitTerm,h₁]
  · simp [rowTerm,unitTerm,h₂]

end SmallRow

end FactorRow
end MaynardReduction
