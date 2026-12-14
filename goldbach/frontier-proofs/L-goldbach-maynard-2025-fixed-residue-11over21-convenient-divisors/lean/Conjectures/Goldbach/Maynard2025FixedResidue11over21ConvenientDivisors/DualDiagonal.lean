import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.WeilDual

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def dualWave (R : ℝ) (c l s b : ℤ) (k : ZMod b.natAbs) : ℂ := by
  classical
  exact if hb : b ≠ 0 then
    let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
    if IsCoprime s b then
      (b.natAbs : ℂ)⁻¹ * dualTerm R c ((l : ZMod b.natAbs)*(s : ZMod b.natAbs)⁻¹) k
    else 0
  else 0

noncomputable def dualDiag (R H : ℝ) (c l s b : ℤ) :=
  ∑ k ∈ (lowModes R H b.natAbs).erase 0, ‖dualWave R c l s b k‖^2

noncomputable def dualCross (R H : ℝ) (c l s b : ℤ) :=
  crossSum ((lowModes R H b.natAbs).erase 0) (dualWave R c l s b)

theorem dual_split (R H : ℝ) (c l s b : ℤ) :
    ‖oscRow R H c l s b‖^2 = dualDiag R H c l s b + (dualCross R H c l s b).re := by
  have he : oscRow R H c l s b =
      ∑ k ∈ (lowModes R H b.natAbs).erase 0, dualWave R c l s b k := by
    by_cases hb : b = 0
    · simp [oscRow,dualWave,hb]
    by_cases hs : IsCoprime s b <;> simp [oscRow,dualWave,hb,hs,mul_sum]
  rw [he]
  exact diagonal_identity _ _

theorem dual_diag_le {R H : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (c l s b : ℤ) :
    dualDiag R H c l s b ≤ 4*R*(b.natAbs.divisors.card:ℝ)^3*H := by
  have hr' : 0 < R := by linarith
  by_cases hb : b = 0
  · simp [dualDiag,dualWave,hb]
  let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
  by_cases hs : IsCoprime s b
  · simp only [dualDiag,dualWave,dite_eq_left hb,hs,ite_true]
    exact dual_square hr hh c _
  simp [dualDiag,dualWave,hb,hs]
  positivity

noncomputable def diagMass (i : Block) (R H : ℝ) :=
  ∑ z ∈ rectangle i, ∑ c ∈ smoothBox R, dualDiag R H c z.1 z.2.1 (z.2.2*c)

noncomputable def mixedModes (i : Block) (R H : ℝ) :=
  ∑ z ∈ rectangle i, ((∑ c ∈ smoothBox R, (dualCross R H c z.1 z.2.1 (z.2.2*c)).re) +
    (crossSum (smoothBox R) (fun c => oscRow R H c z.1 z.2.1 (z.2.2*c))).re)

theorem dual_identity (i : Block) (R H : ℝ) :
    rectMass i (oscKernel R H) = diagMass i R H + mixedModes i R H := by
  unfold rectMass diagMass mixedModes
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [oscKernel,diagonal_identity]
  simp_rw [dual_split]
  rw [sum_add_distrib,add_assoc]

theorem diag_point {R H D : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (hd : 0 ≤ D) (l s b : ℤ)
    (h : ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ c ∈ smoothBox R, dualDiag R H c l s (b*c) ≤ 2*D^3*H*(2*R)^2 := by
  have hr' : 0 < R := by linarith
  apply le_trans (b := ∑ _c ∈ smoothBox R, 4*R*D^3*H)
  · apply sum_le_sum
    intro c hc
    apply (dual_diag_le hr hh _ _ _ _).trans
    have := h c hc
    gcongr
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (box_card hr) (by positivity)).trans
  exact le_of_eq (by ring)

theorem diag_budget {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.2 ≤ 4*x^2 →
        diagMass i R (x^(t/8)) ≤ C*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := uniform_small_divisors ht
  refine ⟨8*B^3,by positivity,?_⟩
  intro x hx R hr hu i hT
  have hx' : 0 < x := by linarith
  have hr' : 0 < R := by linarith
  unfold diagMass
  apply le_trans (b := ∑ _z ∈ rectangle i, 2*(B*x^(t/8))^3*x^(t/8)*(2*R)^2)
  · apply sum_le_sum
    rintro ⟨l,s,b⟩ hz
    apply diag_point hr (by positivity) (by positivity)
    intro c hc
    obtain ⟨hb,hb'⟩ := band_range (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
    change (b:ℝ) ≤ 2*scale i.2.2.2 at hb'
    have hb₀ : 0 < b := hb
    have hm := mul_pos hb₀ (box_pos hr' hc)
    apply h x (by linarith) _ (Int.natAbs_pos.mpr hm.ne')
    change ((b*c).natAbs : ℝ) ≤ _
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le,Int.cast_mul]
    have hb₁ : (0:ℝ) < b := by exact_mod_cast hb₀
    have hc₀ : (0:ℝ) < c := by exact_mod_cast box_pos hr' hc
    have hc' : (c:ℝ) ≤ 9*x/4 := by linarith [(box_mem.mp hc).2]
    have hb₂ : (b:ℝ) ≤ 8*x^2 := by linarith
    calc
      _ ≤ 8*x^2*(9*x/4) := by gcongr
      _ ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3)]
      _ ≤ x^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : x^(t/2) = (x^(t/8))^4 := by
    rw [← Real.rpow_mul_natCast hx'.le]
    congr 1
    push_cast
    ring
  rw [sum_const,nsmul_eq_mul,hp]
  linarith only [mul_le_mul_of_nonneg_left (diagonal_cost hr'.le i)
    (by positivity : 0 ≤ 2*B^3*(x^(t/8))^4)]

open Filter

theorem critical_mixed {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      scale i.2.2.2 ≤ (2*x^n)^2 →
      rectMass i (smoothKernel (x^r)) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*mixedModes i (x^r) (x^(t/8)) := by
  obtain ⟨B,hB,h⟩ := critical_nonzero (by positivity : 0 < t/8) ht
  obtain ⟨D,hD,hd⟩ := diag_budget ht
  refine ⟨B+2*D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (20:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x hu hx h₂
  intro n q r i hf hq hqr hL hT
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hr := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (critical_exponents hf hq hqr).1.le)
  have hr' : x^r ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show r ≤ 1 by linarith [hf.empty,hf.short])).trans (Real.rpow_one x).le
  have hn : x^n ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show n ≤ 1 by linarith [hf.small])).trans (Real.rpow_one x).le
  have hdiag := hd x hx _ hr hr' i
    (hT.trans (by nlinarith [pow_le_pow_left₀ (by positivity) hn 2]))
  have hsum := hu hf hq hqr hL hT
  rw [dual_identity] at hsum
  linarith only [hsum,hdiag]

theorem pair_mixed {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      (∑ p ∈ productPairs i, (pairCorrelation (x^r) p.1 p.2 i.2.1).re) ≤
        C*x^(t/2)*tileCost (x^r) (x^r) i + 2*mixedModes i (x^r) (x^(t/8)) := by
  obtain ⟨C,hC,h⟩ := critical_mixed ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4)] with x hu hx h₄
  intro n q r i hf hq hqr hL hlo hT
  have hx' : 0 < x := by linarith
  have hn : 4 ≤ x^n := h₄.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hf.short]))
  have hbig : 2 ≤ i.2.2.2 := by
    by_contra! he
    have hs : scale i.2.2.2 ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) he.le
    nlinarith
  rw [← correlation_eq (by positivity : 0 < x^r) hbig]
  apply le_trans _ (hu hf hq hqr hL hT)
  unfold correlation rectMass
  apply sum_le_sum
  rintro ⟨l,s,b⟩ _
  rw [smooth_sum,diagonal_identity]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end FactorRow
end MaynardReduction
