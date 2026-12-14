import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SparseBand
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BalancedPhase

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def shortPart (L : Finset ℤ) (J : ℝ) :=
  L.filter fun l => (l.natAbs:ℝ) ≤ J/2

noncomputable def highPart (L : Finset ℤ) (J : ℝ) := L \ shortPart L J

theorem short_count {L : Finset ℤ} {J : ℝ} (hL : (0:ℤ) ∉ L) (hj : 0 ≤ J) :
    ((shortPart L J).card:ℝ) ≤ J := by
  have h := signed_upper (H := shortPart L J) (by positivity : 0 ≤ J/2)
    (fun h => hL (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  linarith

theorem phase_parts (S : Finset FactorRow) (H L : Finset ℤ) (a : ℤ)
    (w : Weight) (g : Kernel) (J : ℝ) :
    phaseSum S H L a w g = phaseSum S H (highPart L J) a w g +
      phaseSum S H (shortPart L J) a w g := by
  rw [group_phase,group_phase,group_phase,highPart,
    sum_sdiff (show shortPart L J ⊆ L from filter_subset _ _)]

theorem high_focus {L : Finset ℤ} {J : ℝ} {S : Finset FactorRow} {i : Block}
    (hL : (0:ℤ) ∉ L) (hi : i ∈ (support (highPart L J) S).image indexOf) :
    i ∈ (support L S).image indexOf ∧ J < 4*scale i.2.1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hf,hp⟩ := mem_product.mp hz
  obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
  refine ⟨mem_image.mpr ⟨z,mem_product.mpr ⟨hf,hp⟩,rfl⟩,?_⟩
  have h₁ : J/2 < (z.1.natAbs:ℝ) := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hf,h⟩)
  have he := (belongs_log (show z.1 ≠ 0 from fun h => hL (h ▸ hf))).2
  rw [pow_succ] at he
  change J < 4*scale (Nat.log 2 z.1.natAbs)
  unfold scale
  have h₂ : (z.1.natAbs:ℝ) < (2:ℝ)^Nat.log 2 z.1.natAbs*2 := by exact_mod_cast he
  linarith

end FactorRow
end MaynardReduction
