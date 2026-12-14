import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseUniform

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def freeLength (x q r t : ℝ) := x^(1-2*q-3*r/2-7*t)/4

theorem free_budget {x n q r t : ℝ} {H U K V : Finset ℤ}
    (hx : 0 < x) (hc : CardRanges H U K V x (x^n) (x^q) (x^r) (x^t)) :
    freeLength x q r t * H.card * x^q * (x^t)^6 ≤ x^n*√(x^r) := by
  have hj : 0 ≤ freeLength x q r t := by unfold freeLength; positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc.freq hj) (by positivity : 0 ≤ x^q))
    (by positivity : 0 ≤ (x^t)^6)).trans
  have he : x^(1-2*q-3*r/2-7*t)*(x^q)^2*(x^r)^2*(x^t)^7 = x*√(x^r) := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,← Real.rpow_add hx,
      ← Real.rpow_add hx,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
    push_cast
    rw [show 1-2*q-3*r/2-7*t+q*2+r*2+t*7 = 1+r*(1/2) by ring,Real.rpow_add hx,
      Real.rpow_one]
  unfold freeLength
  field_simp
  convert he.le using 1
  ring_nf

theorem free_length_lower {x n q r t : ℝ} (hx : 1 ≤ x) (hf : FouvryRange n q r t) :
    x^(n+t/2)/4 ≤ freeLength x q r t := by
  unfold freeLength
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith only [hf.c,hf.short])) (by norm_num)

theorem sparse_band {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      ∀ L : Finset ℤ, (0:ℤ) ∉ L → (L.card:ℝ) ≤ freeLength x q r t →
      ‖phaseSum (rows V T) H L a w (smoothKernel (x^r))‖ ≤
        C*target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨A,hA,h⟩ := packet_phase ht a
  obtain ⟨C,hC,h'⟩ := density_uniform ht ha
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [physical_ranges ht,h,h',eventually_gt_atTop (0:ℝ)] with x hp h₁ h₂ hx
  intro n q r H V T w hq hqr hf hr hl hv hz hcut hreg hw L hnz hs
  obtain ⟨_,hc,_,_⟩ := hp hq hf hr hl hv hz hcut
  apply (h₁ hq hqr hf hr hl hv hz hcut hreg hw L hnz).trans
  apply (mul_le_mul_of_nonneg_right (h₂ hq hf hr hl hv hz hcut hreg L) (by positivity)).trans
  apply sparse_cost (by positivity) (by positivity) (by positivity) (by positivity) hA hC
  apply le_trans _ (free_budget hx hc)
  gcongr

end FactorRow
end MaynardReduction
