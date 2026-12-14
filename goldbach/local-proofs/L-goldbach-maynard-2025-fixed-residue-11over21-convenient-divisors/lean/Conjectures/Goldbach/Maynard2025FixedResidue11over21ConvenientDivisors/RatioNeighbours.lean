import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SameModulus

namespace MaynardReduction
namespace FactorRow
open Finset Real

def Adjacent (Q : ℕ) (c d : ℤ) : Prop :=
  ∃ u ∈ Icc (1:ℤ) Q, ∃ v ∈ Icc (1:ℤ) Q, |u*c-v*d| ≤ (Q:ℤ)

theorem adjacent_swap {Q : ℕ} {c d : ℤ} : Adjacent Q c d ↔ Adjacent Q d c := by
  unfold Adjacent
  constructor <;> rintro ⟨u,hu,v,hv,h⟩ <;> exact ⟨v,hv,u,hu,by rwa [abs_sub_comm]⟩

theorem adjacent_self {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ) : Adjacent Q c c := by
  have h : (1:ℤ) ∈ Icc (1:ℤ) Q := mem_Icc.mpr ⟨le_rfl,by omega⟩
  exact ⟨1,h,1,h,by simp⟩

open scoped Classical in
theorem adjacent_count (A : Finset ℤ) (Q : ℕ) (c : ℤ) :
    (A.filter (Adjacent Q c)).card ≤ Q*Q*(2*Q+1) := by
  classical
  let U := Icc (1:ℤ) (Q:ℤ)
  let B := A.filter (Adjacent Q c)
  have h : ∀ d ∈ B, ∃ u ∈ U, ∃ v ∈ U, |u*c-v*d| ≤ (Q:ℤ) := fun _ hd => (mem_filter.mp hd).2
  choose! u hu v hv he using h
  let f := fun d : ℤ => ((u d,v d),u d*c-v d*d)
  have hc : B.card ≤ ((U ×ˢ U) ×ˢ Icc (-(Q:ℤ)) Q).card := by
    apply card_le_card_of_injOn f
    · intro d hd
      exact mem_product.mpr ⟨mem_product.mpr ⟨hu d hd,hv d hd⟩,
        mem_Icc.mpr (abs_le.mp (he d hd))⟩
    intro d hd e he' hde
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hde
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
    have hh := (mem_Icc.mp (hv e he')).1
    change u d*c-v d*d = u e*c-v e*e at h₂
    rw [h₃,h₄] at h₂
    exact mul_left_cancel₀ (by omega : v e ≠ 0) (sub_right_injective h₂)
  have hU : U.card = Q := by rw [show U = _ from rfl,Int.card_Icc]; omega
  apply hc.trans
  rw [card_product,card_product,hU,Int.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def adjacentSum (A : Finset ℤ) (Q : ℕ) (w : ℤ → ℂ) : ℂ := by
  classical
  exact ∑ c ∈ A, ∑ d ∈ A.filter (Adjacent Q c), w c*star (w d)

noncomputable def apartSum (A : Finset ℤ) (Q : ℕ) (w : ℤ → ℂ) : ℂ := by
  classical
  exact ∑ c ∈ A, ∑ d ∈ A.filter (fun d => ¬ Adjacent Q c d), w c*star (w d)

theorem neighbour_split (A : Finset ℤ) (Q : ℕ) (w : ℤ → ℂ) :
    ‖∑ c ∈ A, w c‖^2 = (adjacentSum A Q w).re + (apartSum A Q w).re := by
  classical
  have he : ((‖∑ c ∈ A, w c‖^2 : ℝ) : ℂ) = adjacentSum A Q w + apartSum A Q w := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,star_sum,sum_mul,
      adjacentSum,apartSum,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    rw [mul_sum,sum_filter_add_sum_filter_not]
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re he

theorem adjacent_energy (A : Finset ℤ) (Q : ℕ) (w : ℤ → ℂ) :
    ‖adjacentSum A Q w‖ ≤ ((Q:ℝ)*Q*(2*Q+1)) * ∑ c ∈ A, ‖w c‖^2 := by
  classical
  let B := fun c => A.filter (Adjacent Q c)
  have he : (∑ c ∈ A, ∑ d ∈ B c, ‖w d‖^2) = ∑ c ∈ A, ∑ _d ∈ B c, ‖w c‖^2 := by
    simp only [B,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun d _ => sum_congr rfl
      (fun c _ => if_congr adjacent_swap rfl rfl))
  have hb : ∑ c ∈ A, ∑ _d ∈ B c, ‖w c‖^2 ≤
      ((Q:ℝ)*Q*(2*Q+1)) * ∑ c ∈ A, ‖w c‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro c _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast adjacent_count A Q c) (sq_nonneg _)
  unfold adjacentSum
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ c ∈ A, ∑ d ∈ B c, (‖w c‖^2/2+‖w d‖^2/2))
  · apply sum_le_sum
    intro c _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d _
    rw [norm_mul,norm_star]
    nlinarith only [sq_nonneg (‖w c‖-‖w d‖)]
  simp only [sum_add_distrib,← sum_div]
  rw [he]
  linarith

end FactorRow
end MaynardReduction
