import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Spacing
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Correlation
import Conjectures.Goldbach.SelbergSharpLargeSieve

namespace MaynardReduction
namespace FactorRow
open Finset Real
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

theorem kernel_points {R : ℝ} {s t : ℤ} (hr : 0 < R) (ht : 0 < t) (l : ℕ) :
    smoothKernel R l (s,t) =
      ∑ p : ↥(atoms R s t), (smoothG R p.val.1 p.val.2 : ℂ) *
        sieveHalfPhase (2*(0+(l : ℝ))*point s t p.val) := by
  rw [kernel_atoms hr ht,← sum_attach]
  rw [← attach_eq_univ]
  apply sum_congr rfl
  intro p _
  have hc := (mem_product.mp (mem_filter.mp p.property).1).1
  have hcp := box_pos hr hc
  let _ : NeZero (t*p.val.1).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (mul_pos ht hcp).ne'⟩
  rw [root,← exp_nat]
  congr 1
  have he : ((t*p.val.1).natAbs : ℝ) = (t : ℝ)*p.val.1 := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (mul_pos ht hcp).le,Int.cast_mul]
  unfold exponential sieveHalfPhase point numerator
  rw [he]
  push_cast
  ring_nf

theorem kernel_short {R : ℝ} {s t : ℤ} (hr : 2 ≤ R) (ht : 3 ≤ t) (M : ℕ) :
    ∑ l ∈ range M, ‖smoothKernel R l (s,t)‖^2 ≤
      ((M : ℝ)+(t : ℝ)*(9*R/4)^2)*(2*R)^2 := by
  have hr' : 0 < R := by linarith
  have ht' : 0 < t := by omega
  have ht₀ : (0:ℝ) < t := by exact_mod_cast ht'
  let δ := 1/((t : ℝ)*(9*R/4)^2)
  let x := fun p : ↥(atoms R s t) => point s t p.val
  let b := fun p : ↥(atoms R s t) => (smoothG R p.val.1 p.val.2 : ℂ)
  have hsep : CircleSeparated x δ := by
    intro p q hne j
    exact separated_points hr' ht p.property q.property (fun he => hne (Subtype.ext he)) j
  have h := sieve_dual_energy_bound x δ (by unfold δ; positivity) hsep b M 0
  simp_rw [kernel_points hr' ht']
  apply h.trans
  have he : 1/δ = (t : ℝ)*(9*R/4)^2 := by simp [δ]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _p : ↥(atoms R s t), (1 : ℝ)^2 := by
      apply sum_le_sum
      intro p _
      obtain ⟨ha,hb⟩ := smoothG_bounds R p.val.1 p.val.2
      simp only [b,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      exact pow_le_pow_left₀ ha hb 2
    _ = ((atoms R s t).card : ℝ) := by simp
    _ ≤ (((smoothBox R ×ˢ smoothBox R).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ _ := by
      rw [card_product,Nat.cast_mul,← sq]
      exact pow_le_pow_left₀ (by positivity) (box_card hr) 2

theorem kernel_band {R : ℝ} {s t : ℤ} (hr : 2 ≤ R) (ht : 3 ≤ t) (i : ℕ) :
    ∑ l ∈ band i, ‖smoothKernel R l (s,t)‖^2 ≤
      (2*scale i+(t : ℝ)*(9*R/4)^2)*(2*R)^2 := by
  let M : ℕ := 2^(i+1)
  have hi : Function.Injective (fun l : ℕ => (l : ℤ)) := Nat.cast_injective
  have hs : band i ⊆ (range M).image (fun l : ℕ => (l : ℤ)) := by
    intro l hl
    obtain ⟨ha,hb⟩ := mem_Ico.mp hl
    have hp : 0 ≤ l := le_trans (by positivity) ha
    have hm : l.toNat < M := by
      unfold M
      exact_mod_cast (show (l.toNat : ℤ) < 2^(i+1) by rw [Int.toNat_of_nonneg hp]; exact hb)
    exact mem_image.mpr ⟨l.toNat,mem_range.mpr hm,Int.toNat_of_nonneg hp⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_image hi.injOn]
  apply (kernel_short hr ht M).trans
  unfold M scale
  push_cast
  exact le_of_eq (by ring)

theorem rectangle_short {R : ℝ} (hr : 2 ≤ R) (i : Block) (ht : 2 ≤ i.2.2.2) :
    rectMass i (smoothKernel R) ≤
      scale i.2.2.1 * scale i.2.2.2 *
        (2*scale i.2.1 + 2*scale i.2.2.2*(9*R/4)^2)*(2*R)^2 := by
  let A := band i.2.1
  let S := band i.2.2.1
  let T := band i.2.2.2
  let Z := (2*scale i.2.1 + 2*scale i.2.2.2*(9*R/4)^2)*(2*R)^2
  have hsub : rectangle i ⊆ A ×ˢ S ×ˢ T := filter_subset _ _
  unfold rectMass
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_product,sum_comm]
  apply le_trans (b := ∑ _p ∈ S ×ˢ T, Z)
  · apply sum_le_sum
    intro p hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_product.mp hp).2
    have hh : 3 ≤ p.2 := le_trans (by norm_num : (3:ℤ) ≤ 2^2)
      ((pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ht).trans hlo)
    have hupper : (p.2 : ℝ) ≤ 2*scale i.2.2.2 := by
      unfold scale
      rw [pow_succ,mul_comm] at hhi
      exact_mod_cast hhi.le
    apply (kernel_band hr hh _).trans
    unfold Z
    gcongr
  · simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,S,T,band_card,Z]
    exact le_of_eq (by ring)

theorem short_cost {R S T L : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S) (ht : 0 ≤ T) (hl : 0 ≤ L)
    (h : T*R^2 ≤ S*T+L) :
    S*T*(2*L + 2*T*(9*R/4)^2)*(2*R)^2 ≤ 49*spectralSize R R S T L := by
  have h₁ : 2*L + 2*T*(9*R/4)^2 ≤ 49/4*(S*T+L) := by
    nlinarith only [h,mul_nonneg hs ht,hl]
  have h₂ : R*S ≤ R+R*S := le_add_of_nonneg_left hr
  calc
    _ ≤ S*T*(49/4*(S*T+L))*(2*R)^2 := by gcongr
    _ = 49*(R*T*(S*T+L)*(R*S)) := by ring
    _ ≤ 49*(R*T*(S*T+L)*(R+R*S)) := by gcongr
    _ ≤ _ := by
      unfold spectralSize
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (by norm_num)

theorem rectangle_resolved {R : ℝ} (hr : 2 ≤ R) (i : Block) (ht : 2 ≤ i.2.2.2)
    (h : scale i.2.2.2*R^2 ≤ scale i.2.2.1*scale i.2.2.2+scale i.2.1) :
    RectangleEstimate i (smoothKernel R) (49*tileCost R R i) := by
  have hp (j : ℕ) : 0 ≤ scale j := by unfold scale; positivity
  exact rectangle_of_mass ((rectangle_short hr i ht).trans
    (short_cost (by linarith) (hp _) (hp _) (hp _) h))

end FactorRow
end MaynardReduction
