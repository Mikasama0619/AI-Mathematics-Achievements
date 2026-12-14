import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZeroRow

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def oscRow (R H : ℝ) (c l s b : ℤ) : ℂ := by
  classical
  exact if hb : b ≠ 0 then
    let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
    if IsCoprime s b then
      (b.natAbs : ℂ)⁻¹ * ∑ k ∈ (lowModes R H b.natAbs).erase 0,
        dualTerm R c ((l : ZMod b.natAbs)*(s : ZMod b.natAbs)⁻¹) k
    else 0
  else 0

noncomputable def oscKernel (R H : ℝ) : Kernel :=
  fun l p => ∑ c ∈ smoothBox R, oscRow R H c l p.1 (p.2*c)

theorem short_decomp (R : ℝ) {H : ℝ} (hh : 0 ≤ H) (l : ℤ) (p : ℤ × ℤ) :
    shortKernel R H l p = mainKernel R l p + oscKernel R H l p := by
  classical
  unfold shortKernel mainKernel oscKernel
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases hb : p.2*c = 0
  · simp [dualRow,mainRow,oscRow,hb]
  let _ : NeZero (p.2*c).natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
  have hz : (0:ZMod (p.2*c).natAbs) ∈ lowModes R H (p.2*c).natAbs := by
    rw [low_mem]
    simp
    positivity
  simp only [dualRow,mainRow,oscRow,dite_eq_left hb]
  by_cases hs : IsCoprime p.1 (p.2*c)
  · simp only [hs,ite_true,← mul_add,add_sum_erase _ _ hz]
  simp [hs]

theorem uniform_small_divisors {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ x^8 →
      (m.divisors.card:ℝ) ≤ B*x^(t/8) := by
  obtain ⟨B,hB,h⟩ := divisor_bound (t/64) (by positivity)
  refine ⟨B,hB,?_⟩
  intro x hx m hm hu
  apply (h m hm).trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply (Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ t/64)).trans
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ x)]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem main_unif {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ l s b : ℤ, 0 < l → (l:ℝ) ≤ x^8 → 0 < b → (b:ℝ) ≤ 8*x^2 →
        ‖mainKernel R l (s,b)‖^2 ≤ C*x^(t/2)*(2*R)^2 := by
  obtain ⟨B,hB,h⟩ := uniform_small_divisors ht
  refine ⟨49*B^4,by positivity,?_⟩
  intro x hx R hr hu l s b hl hl' hb hb'
  have hx' : 0 < x := by linarith
  have hr' : 0 < R := by linarith
  have hd := h x (by linarith)
  have h₁ := hd l.natAbs (Int.natAbs_pos.mpr hl.ne')
    (by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hl.le]; exact hl')
  have h₂ : ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ B*x^(t/8) := by
    intro c hc
    have hm := mul_pos hb (box_pos hr' hc)
    apply hd _ (Int.natAbs_pos.mpr hm.ne')
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le,Int.cast_mul]
    have hb₀ : (0:ℝ) < b := by exact_mod_cast hb
    have hc₀ : (0:ℝ) < c := by exact_mod_cast box_pos hr' hc
    have hc' : (c:ℝ) ≤ 9*x/4 := by linarith [(box_mem.mp hc).2]
    calc
      _ ≤ 8*x^2*(9*x/4) := by gcongr
      _ ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3)]
      _ ≤ x^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ := main_kernel_bound hr hl hb s (by positivity) h₂
  apply (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
  have hp : x^(t/2) = (x^(t/8))^4 := by
    rw [← Real.rpow_mul_natCast hx'.le]
    congr 1
    push_cast
    ring
  rw [hp]
  apply le_trans (b := (7*(B*x^(t/8))*(B*x^(t/8))*R)^2)
  · gcongr
  nlinarith only [show 0 ≤ B^4*(x^(t/8))^4*R^2 by positivity]

theorem main_mass {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, 2*scale i.2.1 ≤ x^8 → scale i.2.2.2 ≤ 4*x^2 →
        rectMass i (mainKernel R) ≤ C*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := main_unif ht
  refine ⟨4*B,by positivity,?_⟩
  intro x hx R hr hu i hl hb
  have hx' : 0 < x := by linarith
  unfold rectMass
  apply le_trans (b := ∑ _z ∈ rectangle i, B*x^(t/2)*(2*R)^2)
  · apply sum_le_sum
    rintro ⟨l,s,b⟩ hz
    obtain ⟨hl',hp⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hb₀,hb'⟩ := band_range (mem_product.mp hp).2
    obtain ⟨hl₀,hl₁⟩ := band_range hl'
    exact h x hx R hr hu l s b hl₀ (hl₁.trans hl) hb₀
      (hb'.trans (by linarith only [hb]))
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (diagonal_cost (by linarith : 0 ≤ R) i)
    (by positivity : 0 ≤ B*x^(t/2))]

theorem short_mass_le (R : ℝ) {H : ℝ} (hh : 0 ≤ H) (i : Block) :
    rectMass i (shortKernel R H) ≤
      2*rectMass i (mainKernel R)+2*rectMass i (oscKernel R H) := by
  unfold rectMass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [short_decomp R hh]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖mainKernel R z.1 z.2‖-‖oscKernel R H z.1 z.2‖)]

theorem critical_nonzero {e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      scale i.2.2.2 ≤ (2*x^n)^2 →
      rectMass i (smoothKernel (x^r)) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*rectMass i (oscKernel (x^r) (x^e)) := by
  obtain ⟨B,hB,h⟩ := main_mass ht
  refine ⟨12+2*B,by positivity,?_⟩
  filter_upwards [critical_short_error he (le_refl (0:ℝ)),eventually_ge_atTop (20:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x h₁ hx h₂
  intro n q r i hf hq hqr hL hT
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have sub {a : ℝ} (ha : a ≤ 1) : x^a ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx' ha).trans (Real.rpow_one x).le
  have hr := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (critical_exponents hf hq hqr).1.le)
  have hu := sub (show r ≤ 1 by linarith [hf.empty,hf.short])
  have hn := sub (show n ≤ 1 by linarith [hf.small])
  have ht' := sub (show t ≤ 1 by linarith [hf.small,hf.short])
  have hl : 2*scale i.2.1 ≤ x^8 := by
    calc
      _ ≤ 2*(8*x^2*x^4*x/x) := by gcongr; exact hL.trans (by gcongr)
      _ = 16*x^6 := by field_simp; ring
      _ ≤ x^8 := by
        linarith only [mul_le_mul_of_nonneg_right (by nlinarith : 16 ≤ x^2)
          (by positivity : 0 ≤ x^6)]
  have hb := h x hx _ hr hu i hl
    (hT.trans (by nlinarith [pow_le_pow_left₀ (by positivity) hn 2]))
  have ha := h₁ hf hq hqr hT
  rw [Real.rpow_zero,one_mul] at ha
  have hd := mul_le_mul_of_nonneg_right (Real.one_le_rpow hx' (by positivity : 0 ≤ t/2))
    (cost_nonneg (by positivity : 0 ≤ x^r) (by positivity : 0 ≤ x^r) i)
  linarith only [(abs_le.mp ha).2,hb,hd,short_mass_le (x^r) (by positivity : 0 ≤ x^e) i]

end FactorRow
end MaynardReduction
