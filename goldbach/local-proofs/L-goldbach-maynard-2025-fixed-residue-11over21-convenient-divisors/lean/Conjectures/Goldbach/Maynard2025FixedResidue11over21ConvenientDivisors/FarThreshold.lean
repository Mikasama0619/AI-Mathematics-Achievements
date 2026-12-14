import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarColors

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem fourth_threshold {N Q R E J A B C F Y : ℝ}
    (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R) (he : 1 ≤ E)
    (hj : 0 ≤ J) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hj' : J ≤ A*√E)
    (hy : Y^4 ≤ J^3*(16/(Q*R^2))^2*(J*(B*(target N Q R E)^2)+C*F))
    (hf : F ≤ J*E^2*(target N Q R E)^2) :
    Y ≤ 4*A*√(√(B+C))*N^2/(Q*E) := by
  have he' : 0 < E := by linarith
  have h₀ : J*(B*(target N Q R E)^2)+C*F ≤ J*E^2*(B+C)*(target N Q R E)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hf hc.le,
      mul_le_mul_of_nonneg_left (one_le_pow₀ he (n := 2))
        (by positivity : 0 ≤ J*B*(target N Q R E)^2)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul,← pow_mul,show 2*2 = 4 by decide]
  apply hy.trans
  apply (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans
  apply le_trans (b := (A*√E)^3*(16/(Q*R^2))^2*((A*√E)*E^2*(B+C)*(target N Q R E)^2))
  · gcongr
  apply le_of_eq
  have h₁ : (√E)^4 = E^2 := by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt he'.le]
  have h₂ : (√(√(B+C)))^4 = B+C := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  unfold target
  field_simp
  ring_nf
  rw [h₁,h₂]
  ring

theorem far_alternative {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ D*(x^n)^2/(x^q*x^t) ∨
      ∃ (J : ℕ) (f : Coloring), (J:ℝ) ≤ A*x^(t/2) ∧
        (∀ q ∈ V, ∀ p ∈ T q, f q p < J) ∧
        (∀ i, Regular (piece T f i) V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊) ∧
        (J:ℝ)*(x^t)^2*(target (x^n) (x^q) (x^r) (x^t))^2 <
          ∑ i ∈ range J, farCharge x n q r t a H V (piece T f i) := by
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := far_colors ht ha
  refine ⟨A,4*A*√(√(B+C)),hA,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x he hx
  intro n q r H V T w P u hq hqr hf hr hl hlo hv hz hcut hw hp hu
  obtain ⟨J,f,hj,hf',hreg,hy⟩ := he hq hqr hf hr hl hlo hv hz hcut hw hp hu
  have hx' : 0 < x := by linarith
  have hj' : (J:ℝ) ≤ A*√(x^t) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx'.le,show t*(1/2) = t/2 by ring]
    exact hj
  by_cases hF : (J:ℝ)*(x^t)^2*(target (x^n) (x^q) (x^r) (x^t))^2 <
      ∑ i ∈ range J, farCharge x n q r t a H V (piece T f i)
  · exact Or.inr ⟨J,f,hj,hf',hreg,hF⟩
  exact Or.inl (fourth_threshold (by positivity : 0 < x^n) (by positivity : 0 < x^q)
    (by positivity : 0 < x^r) (Real.one_le_rpow hx ht.le) (Nat.cast_nonneg J)
    hA hB hC hj' hy (le_of_not_gt hF))

end FactorRow
end MaynardReduction
