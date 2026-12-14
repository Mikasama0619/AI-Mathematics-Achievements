import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorAverage

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def packet (S : ℝ) (l s : ℤ) (m : ℕ) : ℂ := by
  classical
  by_cases h : m = 0
  · exact 0
  let _ : NeZero m := ⟨h⟩
  exact ∑ d ∈ smoothBox S, (bump (d/S):ℂ)*inverseWave l s (d:ZMod m)

theorem packet_bound {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ} {S : ℝ}, 0 < m → 0 < S → ∀ l s : ℤ,
      ‖packet S l s m‖ ≤ A*(m:ℝ)^e*(√(m:ℝ)+S*gcdRatio l.natAbs m) := by
  obtain ⟨A,hA,h⟩ := inverse_bump he
  refine ⟨A,hA,?_⟩
  intro m S hm hS l s
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [packet,dite_eq_right hm.ne',gcdRatio,← mul_div_assoc]
  by_cases hs : IsUnit (s:ZMod m)
  · exact h hS l s hs
  have hz : ∀ d : ℤ, inverseWave l s (d:ZMod m) = 0 := by
    intro d
    simp [inverseWave,hs]
  simp only [hz,mul_zero,sum_const_zero,norm_zero]
  positivity

theorem packet_average {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : ℕ} {l s : ℤ} {S Q Z : ℝ} {I : Finset ℤ},
      0 < b → l ≠ 0 → 0 < S → 0 < Q → 0 < Z → I ⊆ smoothBox Q →
      (∀ q ∈ I, ((b*q.natAbs:ℕ):ℝ) ≤ Z) →
      ∑ q ∈ I, ‖packet S l s (b*q.natAbs)‖ ≤
        A*Z^e*((I.card:ℝ)*√Z+3*S*(l.natAbs.divisors.card:ℝ)) := by
  obtain ⟨A,hA,h⟩ := packet_bound he
  refine ⟨A,hA,?_⟩
  intro b l s S Q Z I hb hl hS hQ hZ hi hu
  apply le_trans (b := ∑ q ∈ I, A*Z^e*(√Z+S*gcdRatio l.natAbs (b*q.natAbs)))
  · apply sum_le_sum
    intro q hq
    have hm := Nat.mul_pos hb (Int.natAbs_pos.mpr (box_pos hQ (hi hq)).ne')
    apply (h hm hS l s).trans
    have hx := hu q hq
    have hg : 0 ≤ gcdRatio l.natAbs (b*q.natAbs) := by unfold gcdRatio; positivity
    gcongr
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  linarith only [mul_le_mul_of_nonneg_left (ratio_average hQ (Int.natAbs_pos.mpr hl) hb hi) hS.le]

end FactorRow
end MaynardReduction
