import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CriticalRange
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CrossModuli

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def crossSum {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℂ) :=
  ∑ p ∈ A, ∑ q ∈ A.erase p, f p * star (f q)

theorem diagonal_identity {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℂ) :
    ‖∑ p ∈ A, f p‖^2 = (∑ p ∈ A, ‖f p‖^2) + (crossSum A f).re := by
  have h : ((‖∑ p ∈ A, f p‖^2 : ℝ) : ℂ) =
      ((∑ p ∈ A, ‖f p‖^2 : ℝ) : ℂ) + crossSum A f := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,star_sum,
      sum_mul,Complex.ofReal_sum,crossSum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum,← add_sum_erase _ _ hp,Complex.ofReal_pow,Complex.star_def,
      Complex.mul_conj']
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re h

noncomputable def summand (R : ℝ) (l s t : ℤ) (p : ℤ × ℤ) :=
  (smoothG R p.1 p.2 : ℂ) * exponential l (s*p.2) (t*p.1).natAbs

theorem smooth_sum (R : ℝ) (l s t : ℤ) :
    smoothKernel R l (s,t) = ∑ p ∈ atoms R s t, summand R l s t p := by
  unfold smoothKernel kloosterman atoms
  rw [sum_filter,sum_product]
  rfl

theorem diagonal_le {R : ℝ} (hr : 2 ≤ R) (l s t : ℤ) :
    ∑ p ∈ atoms R s t, ‖summand R l s t p‖^2 ≤ (2*R)^2 := by
  have hcard : (atoms R s t).card ≤ (smoothBox R ×ˢ smoothBox R).card :=
    card_filter_le _ _
  calc
    _ ≤ ∑ _p ∈ atoms R s t, (1:ℝ)^2 := by
      apply sum_le_sum
      intro p _
      obtain ⟨ha,hb⟩ := smoothG_bounds R p.1 p.2
      rw [summand,norm_mul,exponential_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ha]
      exact pow_le_pow_left₀ ha hb 2
    _ = ((atoms R s t).card : ℝ) := by simp
    _ ≤ (((smoothBox R ×ˢ smoothBox R).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ _ := by
      rw [card_product,Nat.cast_mul,← sq]
      exact pow_le_pow_left₀ (by positivity) (box_card hr) 2

noncomputable def correlation (R : ℝ) (i : Block) :=
  ∑ z ∈ rectangle i, (crossSum (atoms R z.2.1 z.2.2)
    (summand R z.1 z.2.1 z.2.2)).re

theorem rectangle_decomposition {R : ℝ} (hr : 2 ≤ R) (i : Block) :
    rectMass i (smoothKernel R) ≤
      (rectangle i).card * (2*R)^2 + correlation R i := by
  unfold rectMass correlation
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨l,s,t⟩ _
  rw [smooth_sum,diagonal_identity]
  exact add_le_add_left (diagonal_le hr l s t) _

theorem band_card (i : ℕ) : ((band i).card : ℝ) = scale i := by
  rw [band,Int.card_Ico,pow_succ]
  have he : (2:ℤ)^i*2-2^i = (2:ℤ)^i := by ring
  rw [he,← Int.cast_natCast,Int.toNat_of_nonneg (by positivity)]
  unfold scale
  push_cast
  rfl

theorem rectangle_of_mass {g : Kernel} {i : Block} {J : ℝ}
    (h : rectMass i g ≤ J) : RectangleEstimate i g J := by
  intro b _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  have he := sum_mul_sq_le_sq_mul_sq (rectangle i) (fun p => ‖b p‖)
    (fun p => ‖g p.1 p.2‖)
  apply he.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)


theorem diagonal_cost {R : ℝ} (hr : 0 ≤ R) (i : Block) :
    (rectangle i).card * (2*R)^2 ≤ 4*tileCost R R i := by
  have hc : ((rectangle i).card : ℝ) ≤ scale i.2.1*(scale i.2.2.1*scale i.2.2.2) := by
    unfold rectangle
    apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    simp only [card_product,Nat.cast_mul,band_card,le_refl]
  let S := scale i.2.2.1
  let T := scale i.2.2.2
  let L := scale i.2.1
  have hs : 0 ≤ S := by unfold S scale; positivity
  have ht : 0 ≤ T := by unfold T scale; positivity
  have hl : 0 ≤ L := by unfold L scale; positivity
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
  calc
    _ = 4*(R*T*L*(R*S)) := by unfold S T L; ring
    _ ≤ 4*(R*T*(S*T+L)*(R+R*S)) := by
      have h1 : L ≤ S*T+L := le_add_of_nonneg_left (by positivity)
      have h2 : R*S ≤ R+R*S := le_add_of_nonneg_left hr
      gcongr
    _ ≤ 4*spectralSize R R S T L := by
      unfold spectralSize
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (by norm_num)

theorem correlation_suffices {R K : ℝ} (hr : 2 ≤ R) (i : Block)
    (h : correlation R i ≤ K * tileCost R R i) :
    RectangleEstimate i (smoothKernel R) ((4+K)*tileCost R R i) := by
  apply rectangle_of_mass
  rw [add_mul]
  exact (rectangle_decomposition hr i).trans (add_le_add (diagonal_cost (by linarith) i) h)

end FactorRow
end MaynardReduction
