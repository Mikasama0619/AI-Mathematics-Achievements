import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ScaledRows

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def penalty (W : ℝ) (z : Triple) := 1+tax W z.1 z.2

noncomputable def adjustedRows (i : Block) (R H W : ℝ) :=
  ∑ z ∈ rectangle i, (∑ c ∈ smoothBox R, ‖modVector R H z c‖^2)/penalty W z

noncomputable def adjustedFar (i : Block) (R H W : ℝ) (Q : ℕ) :=
  ∑ z ∈ rectangle i, (apartSum (smoothBox R) Q (modVector R H z)).re/penalty W z

noncomputable def adjustedMass (i : Block) (W : ℝ) (g : Kernel) :=
  ∑ z ∈ rectangle i, ‖g z.1 z.2‖^2/penalty W z

theorem penalty_one {W : ℝ} (hw : 0 ≤ W) (z : Triple) : 1 ≤ penalty W z :=
  le_add_of_nonneg_right (tax_nonneg hw _ _)

theorem reserve_rows {i : Block} {R H W : ℝ} (hw : 0 ≤ W)
    (hf : ∀ z ∈ rareSet R i, W^2 ≤ (content (z.1,z.2.1):ℝ)) :
    adjustedRows i R H W ≤ keptMass i R H + sameMass i R H/(1+W) := by
  classical
  unfold adjustedRows keptMass sameMass
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have h₁ := penalty_one hw z
  by_cases h : GoodRatio R (scale i.2.1) (scale i.2.2.1) (scale i.2.2.2) (z.1,z.2.1)
  · simp only [keepRatio,h,ite_true,modVector]
    exact (div_le_self (sum_nonneg fun _ _ => sq_nonneg _) h₁).trans
      (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have ht := hf z (mem_filter.mpr ⟨hz,h⟩)
  have he : penalty W z = 1+W := by
    rw [penalty,tax,min_eq_left (le_sqrt_of_sq_le ht)]
  simp only [keepRatio,h,ite_false,modVector,he,sum_const_zero,zero_add,le_refl]

theorem adjusted_split {W : ℝ} (hw : 0 ≤ W) (i : Block) (R H : ℝ) (Q : ℕ) :
    adjustedMass i W (oscKernel R H) ≤
      ((Q:ℝ)*Q*(2*Q+1))*adjustedRows i R H W + adjustedFar i R H W Q := by
  unfold adjustedMass adjustedRows adjustedFar
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ ((by norm_num : (0:ℝ) ≤ 1).trans (penalty_one hw z))
  change ‖∑ c ∈ smoothBox R, modVector R H z c‖^2 ≤ _
  rw [neighbour_split _ Q]
  exact add_le_add_left ((Complex.re_le_norm _).trans (adjacent_energy _ _ _)) _

theorem adjusted_uniform {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R W : ℝ, 2 ≤ R → R ≤ x → 0 ≤ W →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      4 ≤ scale i.2.2.2 → scale i.2.2.2 ≤ 8*scale i.2.2.1 →
      scale i.2.1 ≤ W^2*R → (∀ z ∈ rareSet R i, W^2 ≤ (content (z.1,z.2.1):ℝ)) →
      adjustedRows i R (x^(t/8)) W ≤ C*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := kept_uniform ht
  obtain ⟨D,hD,hd⟩ := scaled_uniform ht
  refine ⟨B+D,by positivity,?_⟩
  intro x hx R W hr hu hw i hs hb hj hc hl hf
  have hr' : 0 ≤ R := by linarith
  have h₁ := h x hx R hr hu i hs hb hj hc
  have h₂ := hd x hx R hr hu i hs hb hj hc (1+W) (by linarith)
    (hl.trans (mul_le_mul_of_nonneg_right (by nlinarith) hr'))
  apply (reserve_rows hw hf).trans
  rw [add_mul,add_mul]
  apply add_le_add h₁
  rw [div_le_iff₀ (by positivity : 0 < 1+W)]
  linarith only [h₂]

theorem adjusted_nonzero {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R W : ℝ, 2 ≤ R → R ≤ x → 0 ≤ W →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      4 ≤ scale i.2.2.2 → scale i.2.2.2 ≤ 8*scale i.2.2.1 →
      scale i.2.1 ≤ W^2*R → (∀ z ∈ rareSet R i, W^2 ≤ (content (z.1,z.2.1):ℝ)) →
      adjustedMass i W (oscKernel R (x^(t/32))) ≤ C*x^(t/2)*tileCost R R i +
        adjustedFar i R (x^(t/32)) W (proximity x t) := by
  obtain ⟨B,hB,h⟩ := adjusted_uniform (by positivity : 0 < t/4)
  refine ⟨3*B,by positivity,?_⟩
  intro x hx R W hr hu hw i hs hb hj hc hl hf
  have hx' : 0 < x := by linarith
  have he := h x hx R W hr hu hw i hs hb hj hc hl hf
  rw [show t/4/8 = t/32 by ring,show t/4/2 = t/8 by ring] at he
  have hn : 0 ≤ adjustedRows i R (x^(t/32)) W :=
    sum_nonneg fun z _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (zero_le_one.trans (penalty_one hw z))
  apply (adjusted_split hw i R _ (proximity x t)).trans
  apply add_le_add_left
  apply (mul_le_mul (proximity_size (by linarith : 1 ≤ x) ht).2 he hn (by positivity)).trans
  rw [show t/2 = 3*t/8+t/8 by ring,Real.rpow_add hx']
  exact le_of_eq (by ring)

end FactorRow
end MaynardReduction
