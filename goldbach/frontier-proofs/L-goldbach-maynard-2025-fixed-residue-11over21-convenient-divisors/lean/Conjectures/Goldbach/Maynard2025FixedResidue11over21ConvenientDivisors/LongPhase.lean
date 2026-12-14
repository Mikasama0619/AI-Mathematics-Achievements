import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.LongMass

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem high_phase {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →

      ¬ LongPeak x n q r t →
      let S := rows V T
      let L := highPart (frequencies S H a) (freeLength x q r t)
      ‖phaseSum S H L a w (smoothKernel (x^r))‖ ≤
        C*target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨C,hC,h⟩ := physical_charge ht ha
  refine ⟨√(C*3*(7*4^7)),by positivity,?_⟩
  filter_upwards [high_mass ht a,h,physical_ranges ht,eventually_gt_atTop (1:ℝ)]
    with x hlo hhi hrange hx
  intro n q r H V T w hq hqr hf hr hl hlo' hv hz hcut hreg hw hnone S L
  have hx₀ : 0 < x := by linarith
  let W := chargeCap x (x^n) (x^r) (x^t)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have h₁ := hhi (L := L) hq hf hr hl hv hz hcut hreg hw
  have h₂ := hlo hq hqr hf hr hl hlo' hv hz hcut hreg hnone
  have he := weighted_phase_square hW L H a S w (smoothKernel (x^r))
  rw [← rescaled_mass hW] at he
  have hu := he.trans (mul_le_mul h₁ h₂
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  obtain ⟨_,hc,_,_⟩ := hrange hq hf hr hl hv hz hcut
  have hb := full_budget hx hf hc
  have htgt : 0 ≤ target (x^n) (x^q) (x^r) (x^t) := by unfold target; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply hu.trans
  linarith only [mul_le_mul_of_nonneg_left hb hC.le]

theorem trimmed_phase {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →

      ¬ LongPeak x n q r t →
      let S := rows V T
      ‖phaseSum S H (frequencies S H a) a w (smoothKernel (x^r))‖ ≤
        C*target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨A,hA,h⟩ := high_phase ht ha
  obtain ⟨B,hB,h'⟩ := sparse_band ht ha
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,h',eventually_gt_atTop (0:ℝ)] with x hhi hlow hx
  intro n q r H V T w hq hqr hf hr hl hlo hv hz hcut hreg hw hnone S
  let L := frequencies S H a
  let J := freeLength x q r t
  have hj : 0 ≤ J := by unfold J freeLength; positivity
  have hnz : (0:ℤ) ∉ L := notMem_erase _ _
  rw [phase_parts S H L a w _ J,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (hhi hq hqr hf hr hl hlo hv hz hcut hreg hw hnone)
  exact hlow hq hqr hf hr hl hv hz hcut hreg hw (shortPart L J)
    (fun hm => hnz (mem_filter.mp hm).1) (short_count hnz hj)

end FactorRow
end MaynardReduction
