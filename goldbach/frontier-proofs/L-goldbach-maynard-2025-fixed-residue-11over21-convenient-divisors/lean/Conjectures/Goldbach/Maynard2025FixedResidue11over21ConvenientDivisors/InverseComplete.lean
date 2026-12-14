import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseShort

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem inverse_complete (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} [NeZero m] {R H : ℝ}, 2 ≤ R → 0 ≤ H →
      (m:ℝ)^2 ≤ H^n → ∀ c l s : ℤ, IsUnit (s:ZMod m) →
      ‖∑ d ∈ smoothBox R, (smoothG R c d:ℂ)*inverseWave l s (d:ZMod m)‖ ≤
        (C+2*(m.divisors.card:ℝ))*(R*(l.natAbs.gcd m:ℝ)/m) +
          2*√(m:ℝ)*(m.divisors.card:ℝ)^2*H := by
  obtain ⟨C,hC,h⟩ := smooth_decay n
  refine ⟨C,hC,?_⟩
  intro m inst R H hr hh hn c l s hs
  have hr' : 0 < R := by linarith
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let v := (l:ZMod m)*(s:ZMod m)⁻¹
  let F := (m:ℂ)⁻¹ * ∑ k : ZMod m, dualTerm R c v k
  let G := (m:ℂ)⁻¹ * ∑ k ∈ lowModes R H m, dualTerm R c v k
  have he : (m:ℝ)^2*‖F-G‖ ≤ C*R*m :=
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
      (mode_tail hr hh hC v (h R hr c))
  have hu : ‖F-G‖ ≤ C*(R*(l.natAbs.gcd m:ℝ)/m) := by
    have hg : (1:ℝ) ≤ l.natAbs.gcd m := by
      exact_mod_cast Nat.gcd_pos_of_pos_right l.natAbs (NeZero.pos m)
    apply le_trans (b := C*(R/m))
    · rw [← mul_div_assoc,le_div_iff₀ hm]
      apply le_of_mul_le_mul_right _ hm
      linarith only [he]
    gcongr
    exact le_mul_of_one_le_right hr'.le hg
  rw [complete_wave _ _ _ _ hs,add_mul,add_assoc]
  change ‖F‖ ≤ _
  exact (norm_le_norm_sub_add F G).trans (add_le_add hu (inverse_short hr hh c l hs))

theorem inverse_cutoff {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, ∀ m : ℕ, 0 < m → (m:ℝ)^2 ≤ ((m:ℝ)^e)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/e)
  refine ⟨n,?_⟩
  intro m hm
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ m),← Real.rpow_natCast m 2]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
  push_cast
  linarith only [(div_lt_iff₀ he).mp hn]

end FactorRow
end MaynardReduction
