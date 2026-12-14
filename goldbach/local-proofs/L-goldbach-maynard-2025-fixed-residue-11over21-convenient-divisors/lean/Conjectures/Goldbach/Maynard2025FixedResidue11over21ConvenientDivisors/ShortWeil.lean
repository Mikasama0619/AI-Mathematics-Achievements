import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.WeilDual

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

variable {m : ℕ} [NeZero m]

theorem erased_count {R H : ℝ} (hr : 0 < R) (hh : 0 ≤ H) :
    (((lowModes R H m).erase 0).card:ℝ) ≤ m*H/(2*R) := by
  classical
  have hz : (0:ZMod m) ∈ lowModes R H m := by
    rw [low_mem]
    simp
    positivity
  have he : (((lowModes R H m).erase 0).card:ℝ)+1 = (lowModes R H m).card := by
    exact_mod_cast card_erase_add_one hz
  linarith only [low_count (m := m) hr hh,he]

theorem short_weil {R H : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (c : ℤ) (v : ZMod m) :
    ‖(m:ℂ)⁻¹*∑ k ∈ (lowModes R H m).erase 0, dualTerm R c v k‖ ≤
      2*√(m:ℝ)*(m.divisors.card:ℝ)^2*H := by
  classical
  have hr' : 0 < R := by linarith
  let K := (lowModes R H m).erase 0
  let f := fun k : ZMod m => (m:ℂ)⁻¹*dualTerm R c v k
  have he := sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℝ)) (fun k => ‖f k‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  rw [mul_sum]
  apply le_of_sq_le_sq _ (by positivity)
  apply ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K f) 2).trans he).trans
  apply (mul_le_mul (erased_count hr' hh) (dual_square hr hh c v)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  have hd : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩⟩
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  calc
    _ = 2*(m:ℝ)*(m.divisors.card:ℝ)^3*H^2 := by field_simp; ring
    _ ≤ _ := by
      rw [← pow_mul]
      gcongr
      · norm_num
      · norm_num

end FactorRow
end MaynardReduction
