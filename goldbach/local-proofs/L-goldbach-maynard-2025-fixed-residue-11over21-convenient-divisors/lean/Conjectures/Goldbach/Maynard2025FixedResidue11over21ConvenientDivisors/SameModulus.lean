import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RowBudget

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem divisor_box {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      (∀ s ∈ band i.2.2.1, (s.natAbs.divisors.card:ℝ) ≤ B*x^(t/16)) ∧
      (∀ b ∈ band i.2.2.2, ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ B*x^(t/16)) := by
  obtain ⟨B,hB,h⟩ := uniform_small_divisors (by positivity : 0 < t/2)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x hx R hr hu i hs ht'
  have hx' : 0 < x := by linarith
  have hr' : 0 < R := by linarith
  have hd (m : ℤ) (hm : 0 < m) (hm' : (m:ℝ) ≤ x^4) :
      (m.natAbs.divisors.card:ℝ) ≤ max 1 B*x^(t/16) := by
    rw [show t/16 = t/2/8 by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 B) (by positivity))
    apply h x (by linarith) _ (Int.natAbs_pos.mpr hm.ne')
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le]
    exact hm'.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  constructor
  · intro s h₁
    obtain ⟨h₂,h₃⟩ := band_range h₁
    apply hd s h₂
    linarith only [h₃,hs,mul_le_mul_of_nonneg_right (by nlinarith : 8 ≤ x^2) (sq_nonneg x)]
  intro b hb c hc
  obtain ⟨hb₀,hb'⟩ := band_range hb
  have hc₀ := box_pos hr' hc
  apply hd _ (mul_pos hb₀ hc₀)
  rw [Int.cast_mul]
  have hc' : (c:ℝ) ≤ 9*x/4 := by linarith [(box_mem.mp hc).2]
  have hb'' : (b:ℝ) ≤ 8*x^2 := by linarith
  have hp : (0:ℝ) < c := by exact_mod_cast hc₀
  linarith only [mul_le_mul hb'' hc' hp.le (by positivity),
    mul_le_mul_of_nonneg_right (by linarith : 18 ≤ x) (by positivity : 0 ≤ x^3)]

theorem kept_uniform {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      4 ≤ scale i.2.2.2 → scale i.2.2.2 ≤ 8*scale i.2.2.1 →
      keptMass i R (x^(t/8)) ≤ C*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := divisor_box ht
  have hB' : 0 < B := by linarith
  refine ⟨272*B^4,by positivity,?_⟩
  intro x hx R hr hu i hs ht' hj hcomp
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  obtain ⟨h₁,h₂⟩ := h x hx R hr hu i hs ht'
  have hh := Real.one_le_rpow hx' (by positivity : 0 ≤ t/8)
  have hd := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hx' (by positivity : 0 ≤ t/16))
  apply (kept_bound hr hh hd hj hcomp h₁ h₂).trans
  have he : x^(t/2) = (x^(t/16))^4*(x^(t/8))^2 := by
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    congr 1
    push_cast
    ring
  rw [he]
  exact le_of_eq (by ring)

theorem same_cross_upper (i : Block) (R H : ℝ) :
    mixedModes i R H ≤ sameMass i R H + remoteMass i R H := by
  rw [← modulus_identity,dual_identity]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)

theorem pair_sparse {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      (∑ p ∈ productPairs i, (pairCorrelation (x^r) p.1 p.2 i.2.1).re) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*(rareMass i (x^r) (x^(t/8)) + remoteMass i (x^r) (x^(t/8))) := by
  obtain ⟨B,hB,h⟩ := pair_mixed ht
  obtain ⟨D,hD,hd⟩ := kept_uniform ht
  refine ⟨B+2*D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (20:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x hu hx h₄ h₂
  intro n q r i hf hq hqr hL hs hs' hb hb'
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
  have hsame := hd x hx _ hr hr' i (hs'.trans hN) (hb'.trans hN)
    (by nlinarith) (by nlinarith)
  unfold rareMass
  linarith only [hu hf hq hqr hL hb hb',same_cross_upper i (x^r) (x^(t/8)),hsame]

theorem pair_remote {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      Room (x^r) i →
      (∑ p ∈ productPairs i, (pairCorrelation (x^r) p.1 p.2 i.2.1).re) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*remoteMass i (x^r) (x^(t/8)) := by
  obtain ⟨C,hC,h⟩ := pair_sparse ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hu hx
  intro n q r i hf hq hqr hL hs hs' hb hb' hroom
  have hh := hu hf hq hqr hL hs hs' hb hb'
  rwa [rareMass,same_eq_kept (by positivity : 0 < x^r) hroom,sub_self,zero_add] at hh

theorem rare_saving {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q →
      scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      ((rareSet (x^r) i).card:ℝ)*x^(15*t/16) ≤
        C*(scale i.2.1*scale i.2.2.1*scale i.2.2.2) := by
  obtain ⟨B,hB,h⟩ := divisor_box ht
  refine ⟨6*B,by linarith,?_⟩
  intro x hx n q r i hf hq hs hb hb'
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hn : x^n ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show n ≤ 1 by linarith [hf.small])).trans (Real.rpow_one x).le
  have hN : (2*x^n)^2 ≤ 4*x^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  have hd := (h x hx 2 le_rfl (by linarith) i (hs.trans hN) (hb'.trans hN)).1
  have ha := rare_card (i := i) (by positivity : 0 < x^r) hd
  have h₁ : x^t ≤ x^n := Real.rpow_le_rpow_of_exponent_le hx' (by linarith [hf.short])
  have h₂ : x^n/2 ≤ √(scale i.2.2.2) := by
    apply le_sqrt_of_sq_le
    nlinarith
  have he : x^(15*t/16)*x^(t/16) ≤ 2*√(scale i.2.2.2) := by
    rw [← Real.rpow_add hx₀,show 15*t/16+t/16 = t by ring]
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^(t/16))
  linarith only [ha,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (rareSet (x^r) i).card)]

end FactorRow
end MaynardReduction
