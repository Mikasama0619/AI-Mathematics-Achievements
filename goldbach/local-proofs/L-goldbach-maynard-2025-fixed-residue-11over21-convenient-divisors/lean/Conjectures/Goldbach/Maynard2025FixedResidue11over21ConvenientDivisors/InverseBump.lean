import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseScale

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem inverse_bump_small {m : ℕ} [NeZero m] {R : ℝ} (hr : 0 < R) (hu : R ≤ 2)
    (l s : ℤ) :
    ‖∑ d ∈ smoothBox R, (bump (d/R):ℂ)*inverseWave l s (d:ZMod m)‖ ≤ 4 := by
  classical
  have hs : smoothBox R ⊆ Icc (1:ℤ) 4 := by
    intro d hd
    have hd' := box_pos hr hd
    have hd'' : (d:ℝ) < 5 := by linarith [(box_mem.mp hd).2]
    have : d < 5 := by exact_mod_cast hd''
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ smoothBox R, (1:ℝ))
  · apply sum_le_sum
    intro d _
    have hb := bump_bounds (d/R)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
    apply (mul_le_of_le_one_right hb.1 _).trans hb.2
    unfold inverseWave
    split <;> simp [ZMod.stdAddChar_apply]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card hs).trans (by decide : (Icc (1:ℤ) 4).card ≤ 4)

theorem inverse_bump {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} [NeZero m] {R : ℝ}, 0 < R → ∀ l s : ℤ,
      IsUnit (s:ZMod m) →
      ‖∑ d ∈ smoothBox R, (bump (d/R):ℂ)*inverseWave l s (d:ZMod m)‖ ≤
        A*(m:ℝ)^e*(√(m:ℝ)+R*(l.natAbs.gcd m:ℝ)/m) := by
  obtain ⟨A,hA,h⟩ := inverse_bump_large he
  refine ⟨max 4 A,by positivity,?_⟩
  intro m inst R hr l s hs
  rcases le_total 2 R with hu | hu
  · apply (h hu l s hs).trans
    gcongr
    exact le_max_right _ _
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  apply (inverse_bump_small hr hu l s).trans
  have h₁ := Real.one_le_rpow hm he.le
  have h₂ : 1 ≤ √(m:ℝ)+R*(l.natAbs.gcd m:ℝ)/m :=
    (Real.one_le_sqrt.mpr hm).trans (le_add_of_nonneg_right (by positivity))
  exact (le_max_left (4:ℝ) A).trans (le_mul_of_one_le_right (by positivity) h₁ |>.trans
    (le_mul_of_one_le_right (by positivity) h₂))

end FactorRow
end MaynardReduction
