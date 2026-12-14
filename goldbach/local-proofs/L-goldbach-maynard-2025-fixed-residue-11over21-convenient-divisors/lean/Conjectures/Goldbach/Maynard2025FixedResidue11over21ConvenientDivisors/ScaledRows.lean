import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ChargeScale

namespace MaynardReduction
namespace FactorRow
open Finset Real

theorem scaled_grid {R H D W : ℝ} (hw : 1 ≤ W) (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    {a u j : ℕ} (ht : 4 ≤ scale j) (hcomp : scale j ≤ 8*scale u)
    {b c : ℤ} (hc : c ∈ smoothBox R) (hb : b ∈ band j)
    (hs : ∀ s ∈ band u, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ((b*c).natAbs.divisors.card:ℝ) ≤ D)
    (hl : scale a ≤ W^2*R) :
    ∑ p ∈ grid a u, ‖oscRow R H c p.1 p.2 (b*c)‖^2 ≤
      136*W*rowCost R (scale a) (scale u) (scale j)*D^4*H^2 := by
  let T := scale j
  let S := scale u
  let L := scale a
  let A := grid a u
  let f := fun p : Node => ‖oscRow R H c p.1 p.2 (b*c)‖^2
  let G := W*√T
  let B := A.filter (fun p => ¬ (content p:ℝ) ≤ G)
  have hw' : 0 < W := by linarith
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
  have hg : 0 < G := by unfold G; positivity
  have hmain : ∑ p ∈ A.filter (fun p => (content p:ℝ) ≤ G), f p ≤
      88*W*rowCost R L S T := by
    apply (small_content_energy hl' hs' hg.le hr H c (b*c) hlow
      (fun _ h => grid_range (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)).trans
    unfold G rowCost
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ R*W*√T),
      mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ R*L*S),
      show 0 ≤ R*L*S by positivity,show 0 ≤ W*R^2*S*√T by positivity,
      show 0 ≤ W*R*S^2*T by positivity]
  have htail : ∑ p ∈ B, f p ≤ 48*W*rowCost R L S T*D^4*H^2 := by
    apply le_trans (b := ∑ _p ∈ B, 16*R*T*H^2*D^3)
    · apply sum_le_sum
      intro p _
      apply (row_count_bound hr hh (by linarith : 1 ≤ scale j) hc hb rfl p.1 p.2).trans
      unfold T
      gcongr
    rw [sum_const,nsmul_eq_mul]
    have hc' : (B.card:ℝ)*G ≤ 3*L*S*D := grid_tail hs
    have he : (B.card:ℝ)*T ≤ 3*W*R*S*D*√T := by
      apply le_of_mul_le_mul_right _ hg
      have hm : L ≤ W^2*R := hl
      have h₁ := mul_le_mul_of_nonneg_right hc' ht'.le
      unfold G at *
      rw [show 3*W*R*S*D*√T*(W*√T) = 3*W^2*R*S*D*T by
        conv_rhs => rw [← sq_sqrt ht'.le]
        ring]
      linarith only [h₁,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ S*D*T)]
    unfold rowCost
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 16*R*H^2*D^3),
      show 0 ≤ W*R*L*S*D^4*H^2 by positivity,show 0 ≤ W*R*S^2*T*D^4*H^2 by positivity]
  apply (sum_filter_add_sum_filter_not A (fun p => (content p:ℝ) ≤ G) f).symm.le.trans
  have hx : 1 ≤ D^4*H^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hd) (one_le_pow₀ hh)
  have hq : 0 ≤ W*rowCost R L S T := by unfold rowCost; positivity
  change _ ≤ 136*W*rowCost R L S T*D^4*H^2
  linarith only [hmain,htail,mul_le_mul_of_nonneg_left hx hq]

theorem scaled_bound {i : Block} {R H D W : ℝ} (hw : 1 ≤ W) (hr : 2 ≤ R) (hh : 1 ≤ H) (hd : 1 ≤ D)
    (ht : 4 ≤ scale i.2.2.2) (hcomp : scale i.2.2.2 ≤ 8*scale i.2.2.1)
    (hs : ∀ s ∈ band i.2.2.1, (s.natAbs.divisors.card:ℝ) ≤ D)
    (hm : ∀ b ∈ band i.2.2.2, ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ D)
    (hl : scale i.2.1 ≤ W^2*R) :
    sameMass i R H ≤ 272*W*D^4*H^2*tileCost R R i := by
  let T := scale i.2.2.2
  let S := scale i.2.2.1
  let L := scale i.2.1
  have hw' : 0 < W := by linarith
  let E := rowCost R L S T
  have ht' : 0 ≤ T := by unfold T scale; positivity
  have hs' : 0 ≤ S := by unfold S scale; positivity
  have hl' : 0 ≤ L := by unfold L scale; positivity
  have hr' : 0 ≤ R := by linarith
  have he : 0 ≤ E := by unfold E rowCost; positivity
  unfold sameMass rectangle
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans
  rw [sum_product]
  simp_rw [sum_product]
  rw [sum_comm]
  apply le_trans (b := ∑ _b ∈ band i.2.2.2, ∑ _c ∈ smoothBox R, 136*W*E*D^4*H^2)
  · have perm (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
        (∑ s ∈ band i.2.2.1, ∑ l ∈ band i.2.1, ∑ b ∈ band i.2.2.2, ∑ c ∈ smoothBox R,
          F l s b c) =
        ∑ b ∈ band i.2.2.2, ∑ c ∈ smoothBox R, ∑ p ∈ grid i.2.1 i.2.2.1, F p.1 p.2 b c := by
      rw [sum_comm]
      simp_rw [grid,sum_product]
      simp_rw [sum_comm (s := band i.2.2.1) (t := band i.2.2.2)]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp_rw [sum_comm (s := band i.2.2.1) (t := smoothBox R)]
      rw [sum_comm]
    rw [perm (fun l s b c => ‖oscRow R H c l s (b*c)‖^2)]
    exact sum_le_sum fun b hb => sum_le_sum fun c hc =>
      scaled_grid hw hr hh hd ht hcomp hc hb hs (hm b hb c hc) hl
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,band_card]
  change T*((_ : ℝ)*(136*W*E*D^4*H^2)) ≤ _
  have h₁ : R*T*E ≤ tileCost R R i := row_cost_le hr' hl' hs' ht'
  linarith only [mul_le_mul_of_nonneg_left (box_card hr) (by positivity : 0 ≤ T*136*W*E*D^4*H^2),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 272*W*D^4*H^2)]

theorem scaled_uniform {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      4 ≤ scale i.2.2.2 → scale i.2.2.2 ≤ 8*scale i.2.2.1 →
      ∀ W : ℝ, 1 ≤ W → scale i.2.1 ≤ W^2*R →
      sameMass i R (x^(t/8)) ≤ C*W*x^(t/2)*tileCost R R i := by
  obtain ⟨B,hB,h⟩ := divisor_box ht
  have hB' : 0 < B := by linarith
  refine ⟨272*B^4,by positivity,?_⟩
  intro x hx R hr hu i hs ht' hj hcomp W hw hl
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  obtain ⟨h₁,h₂⟩ := h x hx R hr hu i hs ht'
  have hh := Real.one_le_rpow hx' (by positivity : 0 ≤ t/8)
  have hd := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hx' (by positivity : 0 ≤ t/16))
  apply (scaled_bound hw hr hh hd hj hcomp h₁ h₂ hl).trans
  have he : x^(t/2) = (x^(t/16))^4*(x^(t/8))^2 := by
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    congr 1
    push_cast
    ring
  rw [he]
  exact le_of_eq (by ring)


end FactorRow
end MaynardReduction
