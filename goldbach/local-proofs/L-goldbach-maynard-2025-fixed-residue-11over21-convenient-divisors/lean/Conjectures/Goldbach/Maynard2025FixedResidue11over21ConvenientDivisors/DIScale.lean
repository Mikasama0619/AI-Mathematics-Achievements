import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CriticalRange

namespace MaynardReduction.FactorRow

open Real Filter

/-- Uniform lower bound for the DI source height. The upper limit for W
is the physical phase cutoff, not the stronger restriction W ≤ U V. -/
theorem di_height {x R N U V W P B E : ℝ}
    (hx : 0 < x) (hR : 0 < R) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (hP : 0 < P) (hB : 0 < B) (hE : 0 < E)
    (hu : N^2 ≤ 2*U) (hv : N^2 ≤ 2*V)
    (hw : W ≤ 8*R^2*N^4*B/x) (hp : P ≤ 15*E*V)
    (hroom : 480*(100*Real.exp 6*(2*Real.pi))^2*(E*B) ≤ x) :
    100*Real.exp 6 ≤ V*R*Real.sqrt U/(2*Real.pi*Real.sqrt (P*W)) := by
  let A := 100*Real.exp 6*(2*Real.pi)
  have hpow : N^4 ≤ 4*U*V := by
    calc
      N^4 = N^2*N^2 := by ring
      _ ≤ 2*U*(2*V) := mul_le_mul hu hv (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hpw : A^2 * (P*W) ≤ (V*R)^2*U := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hp hw hW.le (by positivity)) (sq_nonneg A)).trans
    calc
      _ ≤ A^2*(15*E*V*(8*R^2*(4*U*V)*B/x)) := by gcongr
      _ = (V*R)^2*U*(480*A^2*(E*B))/x := by ring
      _ ≤ (V*R)^2*U := (div_le_iff₀ hx).mpr
        (mul_le_mul_of_nonneg_left hroom (by positivity))
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi*Real.sqrt (P*W))).mpr
  rw [← mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow (V*R),Real.sq_sqrt hU.le]
  exact hpw

/-- All scales of every occupied rectangle are admissible simultaneously,
even when the frequency window exceeds the product of the row scales. -/
theorem di_physical_scales {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r U V W : ℝ},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      1 ≤ W → W ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*U → U ≤ (2*x^n)^2 → (x^n)^2 ≤ 2*V → V ≤ (2*x^n)^2 →
      2 ≤ U ∧ 1 ≤ V ∧ 1 ≤ x^r ∧ x^r ≤ x^3 ∧ U ≤ x^3 ∧ V ≤ x^3 ∧ W ≤ x^3 ∧
      ∀ P : ℝ, P ≤ 15*x^(1/1000000000000000:ℝ)*V → 1 ≤ P →
        100*Real.exp 6 ≤ V*x^r*Real.sqrt U/(2*Real.pi*Real.sqrt (P*W)) := by
  let A := 480*(100*Real.exp 6*(2*Real.pi))^2
  filter_upwards [eventually_ge_atTop (8:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop A)]
    with x hx hxt hxa
  intro n q r U V W hf hq hqr hW hw hu hu' hv hv'
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn : t ≤ n := by linarith [hf.short]
  have hr : 0 < r := by linarith [(critical_exponents hf hq hqr).1]
  have hr1 : r ≤ 1 := by linarith [hf.empty]
  have hR := Real.one_le_rpow hx1 hr.le
  have hn2 := hxt.trans (Real.rpow_le_rpow_of_exponent_le hx1 hn)
  have hn4 : 4 ≤ (x^n)^2 := by nlinarith only [hn2]
  have hu2 : 2 ≤ U := by linarith only [hn4,hu]
  have hv1 : 1 ≤ V := by linarith only [hn4,hv]
  have hb : (2*x^n)^2 ≤ x^3 := by
    rw [mul_pow, pow_succ x 2, mul_comm (x^2)]
    have hn1 : x^n ≤ x := by
      apply le_trans _ (Real.rpow_one x).le
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hf.small])
    exact mul_le_mul (by linarith) (by gcongr) (sq_nonneg _) hx0.le
  refine ⟨hu2,hv1,hR,?_,hu'.trans hb,hv'.trans hb,hw.trans ?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  · have he : (x^r)^2*(x^n)^4*x^t ≤ x^2 := by
      rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_mul_natCast hx0.le,
        ← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      push_cast
      linarith [hf.a]
    rw [mul_assoc 8, mul_assoc 8]
    apply (div_le_iff₀ hx0).mpr
    calc
      _ ≤ x*x^2 := mul_le_mul hx he (by positivity) hx0.le
      _ = x^3 := by ring
      _ ≤ x^3*x := le_mul_of_one_le_right (by positivity) hx1
  · intro P hp hp1
    apply di_height hx0 (by positivity) (by linarith) (by linarith) (by linarith)
      (by linarith) (by positivity) (by positivity) hu hv hw hp
    calc
      _ ≤ x^(1/2:ℝ)*(x^(1/1000000000000000:ℝ)*x^t) := by
        exact mul_le_mul_of_nonneg_right hxa (by positivity)
      _ ≤ x := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        apply le_trans _ (Real.rpow_one x).le
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hf.small])

end MaynardReduction.FactorRow
