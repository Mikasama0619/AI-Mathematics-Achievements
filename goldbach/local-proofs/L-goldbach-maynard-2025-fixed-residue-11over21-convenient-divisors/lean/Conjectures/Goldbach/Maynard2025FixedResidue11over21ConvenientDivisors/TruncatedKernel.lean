import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ShortModes
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ProductStrip

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def dualRow (R H : ℝ) (c l s b : ℤ) : ℂ := by
  classical
  exact if hb : b ≠ 0 then
    let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
    if IsCoprime s b then
      (b.natAbs : ℂ)⁻¹ * ∑ k ∈ lowModes R H b.natAbs,
        dualTerm R c ((l : ZMod b.natAbs)*(s : ZMod b.natAbs)⁻¹) k
    else 0
  else 0

noncomputable def shortKernel (R H : ℝ) : Kernel :=
  fun l p => ∑ c ∈ smoothBox R, dualRow R H c l p.1 (p.2*c)

theorem kernel_tail (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ H : ℝ, 0 ≤ H →
      ∀ l s b : ℤ, 0 < b →
        H^n*‖smoothKernel R l (s,b) - shortKernel R H l (s,b)‖ ≤ C*R^3*b := by
  obtain ⟨B,hB,h⟩ := smooth_decay n
  refine ⟨5*B,by positivity,?_⟩
  intro R hr H hh l s b hb
  have hr' : 0 < R := by linarith
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [smoothKernel,complete_kernel (fun _ => box_pos hr') _ _ _ hb,
    shortKernel,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ H^n)).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _c ∈ smoothBox R, B*R*((b:ℝ)*(9*R/4)))
  · apply sum_le_sum
    intro c hc
    have hm := mul_pos hb (box_pos hr' hc)
    let _ : NeZero (b*c).natAbs := ⟨Int.natAbs_ne_zero.mpr hm.ne'⟩
    change H^n*‖completedRow (smoothBox R) (fun d => smoothG R c d) l s (b*c) -
      dualRow R H c l s (b*c)‖ ≤ _
    rw [completedRow,dualRow,dite_eq_left hm.ne',dite_eq_left hm.ne']
    by_cases hs : IsCoprime s (b*c)
    · simp only [hs,ite_true]
      apply (mode_tail hr hh hB _ (h R hr c)).trans
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le,Int.cast_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (box_mem.mp hc).2 hb'.le)
        (by positivity)
    simp only [hs,ite_false,sub_self,norm_zero,mul_zero]
    positivity
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (box_card hr) (by positivity)).trans
  nlinarith only [show 0 ≤ B*R^3*b by positivity]

theorem band_range {k : ℕ} {b : ℤ} (hb : b ∈ band k) :
    0 < b ∧ (b:ℝ) ≤ 2*scale k := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hb
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_⟩
  rw [pow_succ,mul_comm] at hu
  unfold scale
  exact_mod_cast hu.le

theorem kernel_small {e A : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ l s b : ℤ, 0 < b → (b:ℝ) ≤ 8*x^2 →
        x^A*‖smoothKernel R l (s,b) - shortKernel R (x^e) l (s,b)‖ ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((A+6)/e)
  obtain ⟨C,hC,h⟩ := kernel_tail n
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (8*C)] with x hx hcx
  intro R hr hu l s b hb hb'
  have hr' : 0 < R := by linarith
  have hx' : 0 < x := by linarith
  have h₁ := h R hr (x^e) (by positivity) l s b hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x^6)
  rw [← mul_assoc,mul_one]
  have h₂ : x^6*x^A ≤ (x^e)^n := by
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_natCast x 6,← Real.rpow_add hx']
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith only [(div_lt_iff₀ he).mp hn]
  apply (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans
  apply h₁.trans
  have hb₀ : (0:ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ C*x^3*(8*x^2) := by gcongr
    _ ≤ x^6 := by linarith only [mul_le_mul_of_nonneg_right hcx (by positivity : 0 ≤ x^5)]

theorem kernel_size {R : ℝ} (hr : 2 ≤ R) (l : ℤ) (p : ℤ × ℤ) :
    ‖smoothKernel R l p‖ ≤ (2*R)^2 := by
  obtain ⟨s,b⟩ := p
  rw [smooth_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _q ∈ atoms R s b, (1:ℝ))
  · exact sum_le_sum (fun _ _ => summand_unit _ _ _ _ _)
  simpa using atom_count hr s b

theorem square_error {z w : ℂ} {R Y : ℝ} (hr : 2 ≤ R) (hy : 1 ≤ Y)
    (hz : ‖z‖ ≤ (2*R)^2) (hd : Y*‖z-w‖ ≤ 1) :
    Y*|‖z‖^2-‖w‖^2| ≤ 3*(2*R)^2 := by
  have h₁ : ‖z-w‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _) hy).trans hd
  have h₂ := abs_norm_sub_norm_le z w
  have h₃ : ‖z‖+‖w‖ ≤ 3*(2*R)^2 := by nlinarith [(abs_le.mp h₂).1]
  have hy' : 0 ≤ Y := by linarith
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖z‖+‖w‖),← mul_assoc,mul_right_comm]
  exact (mul_le_of_le_one_left (by positivity)
    ((mul_le_mul_of_nonneg_left h₂ hy').trans hd)).trans h₃

theorem short_mass_error {e A : ℝ} (he : 0 < e) (ha : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.2 ≤ 4*x^2 →
        x^A * |rectMass i (smoothKernel R) - rectMass i (shortKernel R (x^e))| ≤
          12*tileCost R R i := by
  filter_upwards [kernel_small (A := A) he,eventually_ge_atTop (1:ℝ)] with x h hx
  intro R hr hu i hi
  have hy := Real.one_le_rpow hx ha
  unfold rectMass
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ x^A)).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _z ∈ rectangle i, 3*(2*R)^2)
  · apply sum_le_sum
    rintro ⟨l,s,b⟩ hz
    obtain ⟨hb,hb'⟩ := band_range
      (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
    exact square_error hr hy (kernel_size hr _ _) (h R hr hu l s b hb (by
      change (b:ℝ) ≤ 2*scale i.2.2.2 at hb'
      linarith))
  rw [sum_const,nsmul_eq_mul]
  linarith only [diagonal_cost (by linarith : 0 ≤ R) i]

theorem block_mode_count {R H : ℝ} (hr : 0 < R) (hh : 0 ≤ H) {c b : ℤ}
    (hc : c ∈ smoothBox R) {k : ℕ} (hb : b ∈ band k) :
    ((lowModes R H (b*c).natAbs).card : ℝ) ≤ 9/4*scale k*H+1 := by
  obtain ⟨hb₀,hb'⟩ := band_range hb
  have hm := mul_pos hb₀ (box_pos hr hc)
  let _ : NeZero (b*c).natAbs := ⟨Int.natAbs_ne_zero.mpr hm.ne'⟩
  apply (low_count hr hh).trans
  apply add_le_add_left
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le,Int.cast_mul,
    div_le_iff₀ (by positivity : 0 < 2*R)]
  have hb'' : (0:ℝ) < b := by exact_mod_cast hb₀
  have hc' : (0:ℝ) < c := by exact_mod_cast box_pos hr hc
  have he := mul_le_mul hb' (box_mem.mp hc).2 hc'.le (by linarith : 0 ≤ 2*scale k)
  linarith only [mul_le_mul_of_nonneg_right he hh]

theorem critical_short_error {e A : ℝ} (he : 0 < e) (ha : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r t : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.2.2 ≤ (2*x^n)^2 →
      x^A * |rectMass i (smoothKernel (x^r)) - rectMass i (shortKernel (x^r) (x^e))| ≤
        12*tileCost (x^r) (x^r) i := by
  filter_upwards [short_mass_error he ha,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x h hx h₂
  intro n q r t i hf hq hqr hT
  have hr := (critical_exponents hf hq hqr).1
  have hR := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx hr.le)
  have hu : x^r ≤ x := by
    apply le_trans _ (Real.rpow_one x).le
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hf.short,hf.pos,hf.empty])
  have hN : x^n ≤ x := by
    apply le_trans _ (Real.rpow_one x).le
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hf.small])
  have hx' : 0 < x := by linarith
  apply h _ hR hu i
  exact hT.trans (by nlinarith [pow_le_pow_left₀ (by positivity) hN 2])

end FactorRow
end MaynardReduction
