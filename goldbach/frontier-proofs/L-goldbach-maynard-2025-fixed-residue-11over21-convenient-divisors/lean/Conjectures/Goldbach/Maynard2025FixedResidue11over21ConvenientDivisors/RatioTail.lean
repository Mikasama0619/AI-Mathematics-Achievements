import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RatioEnergy

namespace MaynardReduction
namespace FactorRow
open Finset Real

theorem band_lower {k : ℕ} {s : ℤ} (h : s ∈ band k) : scale k ≤ (s:ℝ) := by
  unfold scale
  exact_mod_cast (mem_Ico.mp h).1

def grid (a b : ℕ) := band a ×ˢ band b

theorem grid_range {a b : ℕ} {p : Node} (hp : p ∈ grid a b) :
    InBand (scale a) (scale b) p := by
  obtain ⟨hl,hs⟩ := mem_product.mp hp
  exact ⟨(band_range hl).1,(band_range hl).2,(band_range hs).1,band_lower hs,(band_range hs).2⟩

theorem grid_content {a b : ℕ} {D : ℝ}
    (hd : ∀ s ∈ band b, (s.natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ grid a b, (content p:ℝ) ≤ 3*scale a*scale b*D := by
  have hL : 0 < scale a := by unfold scale; positivity
  have hsub : band a ⊆ smoothBox (scale a) := by
    intro l hl
    exact central_mem hL ⟨band_lower hl,(band_range hl).2⟩
  rw [grid,sum_product,sum_comm]
  apply le_trans (b := ∑ _s ∈ band b, 3*scale a*D)
  · apply sum_le_sum
    intro s hs
    have h₁ := box_gcd_sum hL (Int.natAbs_pos.mpr (band_range hs).1.ne')
    simp only [content,Int.gcd,Nat.gcd_comm _ s.natAbs]
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
    apply h₁.trans
    have ht := hd s hs
    nlinarith [mul_le_mul_of_nonneg_right ht hL.le,Nat.cast_nonneg (α := ℝ) s.natAbs.divisors.card]
  rw [sum_const,nsmul_eq_mul,band_card]
  exact le_of_eq (by ring)

theorem grid_tail {a b : ℕ} {D G : ℝ}
    (hd : ∀ s ∈ band b, (s.natAbs.divisors.card:ℝ) ≤ D) :
    (((grid a b).filter (fun p => ¬ (content p:ℝ) ≤ G)).card:ℝ)*G ≤
      3*scale a*scale b*D := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (grid_content hd (a := a))
  apply le_trans (b := ∑ p ∈ (grid a b).filter (fun p => ¬ (content p:ℝ) ≤ G), (content p:ℝ))
  · exact sum_le_sum (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem row_count_bound {R H T : ℝ} (hr : 2 ≤ R) (hh : 1 ≤ H) (ht : 1 ≤ T)
    {b c : ℤ} (hc : c ∈ smoothBox R) {j : ℕ} (hb : b ∈ band j) (hj : scale j = T)
    (l s : ℤ) :
    ‖oscRow R H c l s (b*c)‖^2 ≤
      16*R*T*H^2*((b*c).natAbs.divisors.card:ℝ)^3 := by
  have hr' : 0 < R := by linarith
  have hh' : 0 ≤ H := by linarith
  have ht' : 0 ≤ T := by linarith
  let A := (lowModes R H (b*c).natAbs).erase 0
  let w := dualWave R c l s (b*c)
  have he : oscRow R H c l s (b*c) = ∑ k ∈ A, w k := by
    have hm := mul_pos (band_range hb).1 (box_pos hr' hc)
    by_cases hs : IsCoprime s (b*c) <;>
      simp [oscRow,dualWave,hm.ne',hs,mul_sum,A,w]
  have hcard : (A.card:ℝ) ≤ 4*T*H := by
    apply (Nat.cast_le.mpr card_erase_le).trans
    apply (block_mode_count hr' hh' hc hb).trans
    rw [hj]
    nlinarith
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun k => ‖w k‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  apply hcs.trans
  apply (mul_le_mul hcard (dual_diag_le hr hh' c l s (b*c))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans
  exact le_of_eq (by ring)

theorem grid_row {R H D : ℝ} (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    {a u j : ℕ} (ht : 4 ≤ scale j) (hcomp : scale j ≤ 8*scale u)
    {b c : ℤ} (hc : c ∈ smoothBox R) (hb : b ∈ band j)
    (hs : ∀ s ∈ band u, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ((b*c).natAbs.divisors.card:ℝ) ≤ D) :
    ∑ p ∈ grid a u, ‖oscRow R H c p.1 p.2 (b*c)‖^2 ≤
      16*R*scale a*scale u + 72*R^2*scale u*√(scale j) +
      48*R*scale a*scale u*√(scale j)*D^4*H^2 := by
  let T := scale j
  let S := scale u
  let L := scale a
  let A := grid a u
  let f := fun p : Node => ‖oscRow R H c p.1 p.2 (b*c)‖^2
  let B := A.filter (fun p => ¬ (content p:ℝ) ≤ √T)
  have ht' : 0 < T := by unfold T; linarith
  have hs' : 0 < S := by unfold S scale; positivity
  have hl' : 0 < L := by unfold L scale; positivity
  have hr' : 0 < R := by linarith
  have hh' : 0 < H := by linarith
  have hd' : 0 < D := by linarith
  have hb' := band_lower hb
  have hbc := mul_pos (band_range hb).1 (box_pos hr' hc)
  have hcast : ((b*c).natAbs:ℝ) = (b:ℝ)*c := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hbc.le,Int.cast_mul]
  have hlow : 3*R/2 < ((b*c).natAbs:ℝ) := by
    rw [hcast]
    nlinarith [(box_mem.mp hc).1]
  have hu : ((b*c).natAbs:ℝ) ≤ 36*S*R := by
    rw [hcast]
    have h₁ : (b:ℝ) ≤ 16*S := by unfold S; linarith [(band_range hb).2]
    have h₂ : (0:ℝ) ≤ c := by linarith [(box_mem.mp hc).1]
    linarith only [mul_le_mul h₁ (box_mem.mp hc).2 h₂ (by positivity)]
  have hmain : ∑ p ∈ A.filter (fun p => (content p:ℝ) ≤ √T), f p ≤
      16*R*L*S+72*R^2*S*√T := by
    apply (small_content_energy hl' hs' (Real.sqrt_nonneg T) hr H c (b*c) hlow
      (fun _ h => grid_range (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)).trans
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ R*√T)]
  have htail : ∑ p ∈ B, f p ≤ 48*R*L*S*√T*D^4*H^2 := by
    apply le_trans (b := ∑ _p ∈ B, 16*R*T*H^2*D^3)
    · apply sum_le_sum
      intro p _
      apply (row_count_bound hr hh (by linarith : 1 ≤ scale j) hc hb rfl p.1 p.2).trans
      unfold T
      gcongr
    rw [sum_const,nsmul_eq_mul]
    have hc' : (B.card:ℝ)*√T ≤ 3*L*S*D := grid_tail hs
    calc
      _ = (B.card:ℝ)*√T*(16*R*√T*H^2*D^3) := by
        conv_lhs => rw [← sq_sqrt ht'.le]
        ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 16*R*√T*H^2*D^3)]
  exact (sum_filter_add_sum_filter_not A (fun p => (content p:ℝ) ≤ √T) f).symm.le.trans
    (add_le_add hmain htail)

end FactorRow
end MaynardReduction
