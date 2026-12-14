import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BalancedCritical

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def raiseWeight (W : ℝ) (f : Kernel) : Kernel :=
  fun l p => (√(penalty W (l,p)):ℂ)*f l p

noncomputable def lowerWeight (W : ℝ) (g : Kernel) : Kernel :=
  fun l p => g l p/(√(penalty W (l,p)):ℂ)

theorem rescaled_mass {W : ℝ} (hw : 0 ≤ W) (L : Finset ℤ) (S : Finset FactorRow)
    (f : Kernel) : mass L S (raiseWeight W f) = mass L S f + chargedMass L S W f := by
  unfold mass chargedMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [raiseWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (zero_le_one.trans (penalty_one hw _)),penalty,add_mul,one_mul]

theorem rescaled_phase {W : ℝ} (hw : 0 ≤ W) (L H : Finset ℤ) (a : ℤ) (S : Finset FactorRow)
    (w : Weight) (g : Kernel) :
    phaseSum S H L a w g =
      pairing L S (raiseWeight W (coeff S H a w)) (lowerWeight W g) := by
  rw [group_phase,pairing]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro p _
  have hp : 0 < penalty W (l,p) := zero_lt_one.trans_le (penalty_one hw _)
  have h₁ : (√(penalty W (l,p)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  unfold raiseWeight lowerWeight
  field_simp

theorem lower_tile {L : Finset ℤ} {S : Finset FactorRow} (hl : (0 : ℤ) ∉ L)
    (hs : ∀ b ∈ S, b.Admissible) (i : Block) (R : ℝ) {W : ℝ} (hw : 0 ≤ W) :
    tileMass L S (lowerWeight W (smoothKernel R)) i ≤
      adjustedMass i W (smoothKernel R) := by
  have ht := fun z (hz : z ∈ tile L S i) => in_tile hl (fun b hb => (hs b hb).good) hz
  have hinj : Set.InjOn positiveTriple (tile L S i : Set Triple) :=
    fun z hz y hy => positive_inj (ht z hz).1 (ht y hy).1
  have hsub : (tile L S i).image positiveTriple ⊆ rectangle i := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨_,h₁,h₂,h₃⟩,ha,hb⟩ := ht z hz
    obtain ⟨b,hm,he⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hz).1).2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨abs_mem_band h₁,mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
    · change z.2.1 ∈ band i.2.2.1
      simpa only [abs_of_pos ha] using abs_mem_band h₂
    · change z.2.2 ∈ band i.2.2.2
      simpa only [abs_of_pos hb] using abs_mem_band h₃
    · change IsCoprime z.2.1 z.2.2
      rw [← he]
      exact (hs b hm).cop
  unfold adjustedMass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
    div_nonneg (sq_nonneg _) (zero_le_one.trans (penalty_one hw z))))
  rw [sum_image hinj,tileMass]
  apply sum_le_sum
  intro z _
  have he : penalty W (positiveTriple z) = penalty W (z.1,z.2) := by
    simp only [penalty,positiveTriple,tax,content,Int.gcd,Int.natAbs_abs]
  rw [lowerWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (zero_le_one.trans (penalty_one hw _)),he]
  simp only [smoothKernel,positiveTriple,kernel_abs,le_refl]

theorem weighted_phase_square {W : ℝ} (hw : 0 ≤ W) (L H : Finset ℤ) (a : ℤ)
    (S : Finset FactorRow) (w : Weight) (g : Kernel) :
    ‖phaseSum S H L a w g‖^2 ≤
      (mass L S (coeff S H a w)+chargedMass L S W (coeff S H a w)) *
        mass L S (lowerWeight W g) := by
  rw [rescaled_phase hw,← rescaled_mass hw]
  let b := raiseWeight W (coeff S H a w)
  let k := lowerWeight W g
  let A := support L S
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun p => ‖b p.1 p.2‖) (fun p => ‖k p.1 p.2‖)
  have he : pairing L S b k = ∑ z ∈ A, b z.1 z.2*k z.1 z.2 := by
    rw [pairing,show A = L ×ˢ S.image st from rfl,sum_product]
  change ‖pairing L S b k‖^2 ≤ mass L S b * mass L S k
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply hcs.trans
  simp only [mass,A,support,sum_product,le_refl]

end FactorRow
end MaynardReduction
