import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseComplete

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem inverse_scale {m : ℕ} {e B D C L : ℝ} (hm : 0 < m) (he : 0 < e)
    (hb : 0 < B) (hd : 0 ≤ D) (hc : 0 < C) (hl : 0 ≤ L)
    (hd' : D ≤ B*(m:ℝ)^(e/3)) :
    (C+2*D)*L + 2*√(m:ℝ)*D^2*(m:ℝ)^(e/3) ≤
      (C+2*B+2*B^2)*(m:ℝ)^e*(√(m:ℝ)+L) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := Real.one_le_rpow hm' he.le
  have h₂ := hd'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm' (by linarith : e/3 ≤ e)) hb.le)
  have h₃ : ((m:ℝ)^(e/3))^3 = (m:ℝ)^e := by
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ m)]
    push_cast
    ring_nf
  have h₄ : 2*√(m:ℝ)*D^2*(m:ℝ)^(e/3) ≤ 2*B^2*(m:ℝ)^e*√(m:ℝ) := by
    apply le_trans (b := 2*√(m:ℝ)*(B*(m:ℝ)^(e/3))^2*(m:ℝ)^(e/3))
    · gcongr
    rw [← h₃]
    exact le_of_eq (by ring)
  have h₅ : C+2*D ≤ (C+2*B)*(m:ℝ)^e := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hc.le]
  linarith only [mul_le_mul_of_nonneg_right h₅ hl,h₄,
    show 0 ≤ (C+2*B)*(m:ℝ)^e*√(m:ℝ) by positivity,
    show 0 ≤ 2*B^2*(m:ℝ)^e*L by positivity]

theorem inverse_bump_large {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} [NeZero m] {R : ℝ}, 2 ≤ R → ∀ l s : ℤ,
      IsUnit (s:ZMod m) →
      ‖∑ d ∈ smoothBox R, (bump (d/R):ℂ)*inverseWave l s (d:ZMod m)‖ ≤
        A*(m:ℝ)^e*(√(m:ℝ)+R*(l.natAbs.gcd m:ℝ)/m) := by
  obtain ⟨n,hn⟩ := inverse_cutoff (by positivity : 0 < e/3)
  obtain ⟨C,hC,h⟩ := inverse_complete n
  obtain ⟨B,hB,hb⟩ := divisor_bound (e/3) (by positivity)
  refine ⟨C+2*B+2*B^2,by positivity,?_⟩
  intro m inst R hr l s hs
  have hm := NeZero.pos m
  have hr' : 0 < R := by linarith
  have hc : bump ((⌈R⌉:ℤ)/R) = 1 := bump_unit ((one_le_div hr').mpr (Int.le_ceil _))
    ((div_le_iff₀ hr').mpr (by linarith [Int.ceil_lt_add_one R]))
  have hs' := h hr (by positivity : 0 ≤ (m:ℝ)^(e/3)) (hn m hm) ⌈R⌉ l s hs
  simp only [smoothG,smoothPair,hc,one_mul] at hs'
  exact hs'.trans (inverse_scale hm he hB (by positivity) hC (by positivity) (hb m hm))

end FactorRow
end MaynardReduction
