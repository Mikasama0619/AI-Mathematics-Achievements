import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.LongOuter

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem main_alternative {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →

      ‖weighted P u (innerSum T H a w)‖ ≤ C*(x^n)^2/(x^q*x^t) ∨
        (4 < 6*n+4*q+7*r+14*t ∧ 16*√(x^r) < (H.card:ℝ)^2*x^n*(x^t)^5 ∧
          LongPeak x n q r t) := by
  obtain ⟨A,hA,h⟩ := packet_weighted ht ha
  obtain ⟨B,hB,h'⟩ := trimmed_weighted ht ha
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,h',eventually_gt_atTop (0:ℝ)] with x hpack htrim hx
  intro n q r H V T w P u hq hqr hf hr hl hlo hv hz hcut hw hp hu
  by_cases hcap : ((H.card:ℝ)^2*x^n*(x^t)^5 ≤ 16*√(x^r) ∨ 6*n+4*q+7*r+14*t ≤ 4)
  · left
    apply (hpack hq hqr hf hr hl hv hz hcut hw hp hu hcap).trans
    gcongr
    linarith
  by_cases hpeak : LongPeak x n q r t
  · exact Or.inr ⟨lt_of_not_ge (fun he => hcap (Or.inr he)),
      lt_of_not_ge (fun he => hcap (Or.inl he)),hpeak⟩
  left
  apply (htrim hq hqr hf hr hl hlo hv hz hcut hw hp hu hpeak).trans
  gcongr
  linarith

end FactorRow
end MaynardReduction
