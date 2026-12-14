import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BalancedRows

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem adjusted_tail {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, ∀ R W : ℝ, 2 ≤ R → R ≤ x → 0 ≤ W →
      ∀ i : Block, scale i.2.2.2 ≤ 4*x^2 →
      adjustedMass i W (smoothKernel R) ≤ 12*tileCost R R i +
        2*rectMass i (mainKernel R) + 2*adjustedMass i W (oscKernel R (x^e)) := by
  filter_upwards [kernel_small (A := 0) he,eventually_ge_atTop (1:ℝ)] with x h hx
  intro R W hr hu hw i hi
  have hx' : 0 < x := by linarith
  have hc : ∑ _z ∈ rectangle i, 3*(2*R)^2 ≤ 12*tileCost R R i := by
    rw [sum_const,nsmul_eq_mul]
    linarith only [diagonal_cost (by linarith : 0 ≤ R) i]
  apply le_trans _ (add_le_add_left (add_le_add_left hc _) _)
  unfold adjustedMass rectMass
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨l,s,b⟩ hz
  obtain ⟨hb,hb'⟩ := band_range (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  change (b:ℝ) ≤ 2*scale i.2.2.2 at hb'
  have hd := h R hr hu l s b hb (by linarith)
  rw [Real.rpow_zero] at hd
  have h₁ := square_error hr le_rfl (kernel_size hr l (s,b)) hd
  rw [one_mul,short_decomp R (by positivity : 0 ≤ x^e)] at h₁
  let v := mainKernel R l (s,b)
  let w := oscKernel R (x^e) l (s,b)
  have h₂ : ‖v+w‖^2 ≤ 2*‖v‖^2+2*‖w‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖v‖-‖w‖)]
  let P := penalty W (l,s,b)
  have hp : 1 ≤ P := penalty_one hw _
  have hp' : 0 < P := by linarith
  change ‖smoothKernel R l (s,b)‖^2/P ≤ 3*(2*R)^2 + 2*‖v‖^2 + 2*(‖w‖^2/P)
  rw [← mul_div_assoc,div_le_iff₀ hp',add_mul _ _ P,div_mul_cancel₀ _ hp'.ne']
  have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ 3*(2*R)^2+2*‖v‖^2) hp
  change |‖smoothKernel R l (s,b)‖^2 - ‖v+w‖^2| ≤ _ at h₁
  linarith only [(abs_le.mp h₁).2,h₂,h₃]

theorem critical_adjusted {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      let W := chargeCap x (x^n) (x^r) (x^t)
      adjustedMass i W (smoothKernel (x^r)) ≤ C*x^(t/2)*tileCost (x^r) (x^r) i +
        2*adjustedFar i (x^r) (x^(t/32)) W (proximity x t) := by
  obtain ⟨B,hB,h⟩ := main_mass ht
  obtain ⟨D,hD,hd⟩ := adjusted_nonzero ht
  refine ⟨12+2*B+2*D,by positivity,?_⟩
  filter_upwards [adjusted_tail (by positivity : 0 < t/32),cap_content ht,
    eventually_ge_atTop (20:ℝ),(tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x hu hcap hx h₄ h₂
  intro n q r i hf hq hqr hL hs hs' hb hb'
  let W := chargeCap x (x^n) (x^r) (x^t)
  have hw : 0 ≤ W := Real.sqrt_nonneg _
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hr := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (critical_exponents hf hq hqr).1.le)
  have hr' : x^r ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show r ≤ 1 by linarith [hf.empty,hf.short])).trans (Real.rpow_one x).le
  have hn : x^n ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show n ≤ 1 by linarith [hf.small])).trans (Real.rpow_one x).le
  have hn₀ : 4 ≤ x^n := h₄.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (by linarith [hf.short]))
  have hN : (2*x^n)^2 ≤ 4*x^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  have hlen := cap_length hx₀ (by positivity) (by positivity) (by positivity) hL
  have he := hd x hx _ W hr hr' hw i (hs'.trans hN) (hb'.trans hN)
    (by nlinarith) (by nlinarith) hlen (hcap hf hq hb)
  have hl : 2*scale i.2.1 ≤ x^8 := by
    have ht' := (Real.rpow_le_rpow_of_exponent_le hx'
      (show t ≤ 1 by linarith [hf.small,hf.short])).trans (Real.rpow_one x).le
    calc
      _ ≤ 2*(8*x^2*x^4*x/x) := by gcongr; exact hL.trans (by gcongr)
      _ = 16*x^6 := by field_simp; ring
      _ ≤ x^8 := by
        linarith only [mul_le_mul_of_nonneg_right (by nlinarith : 16 ≤ x^2)
          (by positivity : 0 ≤ x^6)]
  have hmain := h x hx _ hr hr' i hl (hb'.trans hN)
  have h₁ := mul_le_mul_of_nonneg_right (Real.one_le_rpow hx' (by positivity : 0 ≤ t/2))
    (cost_nonneg (by positivity : 0 ≤ x^r) (by positivity : 0 ≤ x^r) i)
  dsimp only
  unfold W at *
  linarith only [hu _ _ hr hr' hw i (hb'.trans hN),hmain,h₁,he]

noncomputable def priced (i : Block) (W : ℝ) (f : Kernel) :=
  ∑ z ∈ rectangle i, penalty W z * ‖f z.1 z.2‖^2

theorem balanced_pairing (i : Block) {W : ℝ} (hw : 0 ≤ W) (f g : Kernel) :
    ‖∑ z ∈ rectangle i, f z.1 z.2 * g z.1 z.2‖^2 ≤
      priced i W f * adjustedMass i W g := by
  let u := fun z : Triple => √(penalty W z) * ‖f z.1 z.2‖
  let v := fun z : Triple => ‖g z.1 z.2‖ / √(penalty W z)
  have hp (z : Triple) : 0 < penalty W z := lt_of_lt_of_le zero_lt_one (penalty_one hw z)
  have hu (z : Triple) : (u z)^2 = penalty W z * ‖f z.1 z.2‖^2 := by
    unfold u
    rw [mul_pow,Real.sq_sqrt (hp z).le]
  have hv (z : Triple) : (v z)^2 = ‖g z.1 z.2‖^2 / penalty W z := by
    unfold v
    rw [div_pow,Real.sq_sqrt (hp z).le]
  have he (z : Triple) : ‖f z.1 z.2 * g z.1 z.2‖ = u z*v z := by
    have ht := Real.sqrt_pos.mpr (hp z)
    unfold u v
    rw [norm_mul]
    field_simp
  have h := sum_mul_sq_le_sq_mul_sq (rectangle i) u v
  simp_rw [hu,hv,← he] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

end FactorRow
end MaynardReduction
