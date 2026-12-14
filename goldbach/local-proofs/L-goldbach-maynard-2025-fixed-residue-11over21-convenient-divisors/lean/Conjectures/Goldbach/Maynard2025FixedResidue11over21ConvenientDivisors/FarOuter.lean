import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarSquare

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem majorant_fourth {T : Family} {H V : Finset ℤ} {a : ℤ} {w : InputWeight}
    {P : Finset Triple} {u : Coef} {Q R : ℝ} (hq : 0 < Q) (hr : 2 ≤ R)
    (hv : (V.card:ℝ) ≤ 4*Q)
    (hp : ∀ p ∈ P, central R p.1 ∧ central R p.2.1 ∧ p.2.2 ∈ V)
    (hu : ∀ p ∈ P, ‖u p‖ ≤ 1/(Q*R^2)) :
    ‖weighted P u (innerSum T H a w)‖^4 ≤
      (16/(Q*R^2))^2 * ‖squareSum T V H (smoothBox R) (smoothBox R) a w
        (fun c d => smoothG R c d)‖^2 := by
  have hr' : 0 < R := by linarith
  have hs : P ⊆ smoothBox R ×ˢ smoothBox R ×ˢ V := by
    intro p h
    obtain ⟨hc,hd,hm⟩ := hp p h
    exact mem_product.mpr ⟨central_mem hr' hc,mem_product.mpr ⟨central_mem hr' hd,hm⟩⟩
  have he := smooth_majorant (T := T) (H := H) (a := a) (w := w) hs
    (fun c _ d _ => (smoothG_bounds R c d).1)
    (fun p h => (smoothG_one hr' (hp p h).1 (hp p h).2.1).ge)
  have hm := (weighted_cs P u (innerSum T H a w)).trans
    (mul_le_mul (outer_norm hq hr' hs (box_card hr) (box_card hr) hv hu) he
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [show 4 = 2*2 by decide,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hm 2

theorem far_outer {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ‖weighted P u (innerSum T H a w)‖^4 ≤
        (16/(x^q*(x^r)^2))^2 *
          (B*(target (x^n) (x^q) (x^r) (x^t))^2 + C*farCharge x n q r t a H V T) := by
  obtain ⟨B,C,hB,hC,h⟩ := far_square ht ha
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x he hx h₂
  intro n q r H V T w P u hq hqr hf hr hl hlo hv hz hcut hreg hw hp hu
  have hx' : 0 < x := by linarith
  have hR := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (critical_exponents hf hq hqr).1.le)
  apply (majorant_fourth (by positivity : 0 < x^q) hR hv hp hu).trans
  exact mul_le_mul_of_nonneg_left (he hq hqr hf hr hl hlo hv hz hcut hreg hw) (sq_nonneg _)

end FactorRow
end MaynardReduction
