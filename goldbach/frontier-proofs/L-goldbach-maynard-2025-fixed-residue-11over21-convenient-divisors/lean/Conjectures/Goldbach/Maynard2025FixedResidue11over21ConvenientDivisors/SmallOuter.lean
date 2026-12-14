import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallD3

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

noncomputable def outerForm (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (Y : ℤ → Finset ℤ) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ → ℂ) :=
  ∑ q ∈ I, ∑ y ∈ Y q, v q y * ∑ p ∈ P, w q p*rowTerm a d q y p

theorem outer_cauchy (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (Y : ℤ → Finset ℤ) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ → ℂ) :
    ‖outerForm a d P I Y w v‖^2 ≤
      (∑ q ∈ I, ∑ y ∈ Y q, ‖v q y‖^2)*d3 a d P I Y w := by
  let f := fun z : Σ _ : ℤ, ℤ => v z.1 z.2
  let g := fun z : Σ _ : ℤ, ℤ => ∑ p ∈ P, w z.1 p*rowTerm a d z.1 z.2 p
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (I.sigma Y)
    (fun z => f z*g z)) 2)
  simp only [norm_mul] at h
  have he := h.trans (sum_mul_sq_le_sq_mul_sq _ (fun z => ‖f z‖) (fun z => ‖g z‖))
  simpa only [sum_sigma,f,g,outerForm,d3] using he

theorem outer_mass {I : Finset ℤ} {Y : ℤ → Finset ℤ} {v : ℤ → ℤ → ℂ}
    {Q R S D : ℝ} (hq : 1 ≤ Q) (hs : 1 ≤ S) (hu : S ≤ 4*Q*R) (hi : I ⊆ smoothBox Q)
    (hy : ∀ q ∈ I, ∀ y ∈ Y q, central S y)
    (hv : ∀ q ∈ I, ∀ y ∈ Y q, ‖v q y‖ ≤ D) :
    ∑ q ∈ I, ∑ y ∈ Y q, ‖v q y‖^2 ≤ 64*Q^2*R*D^2 := by
  have hs' : 0 < S := by linarith
  apply le_trans (b := ∑ _q ∈ I, 4*S*D^2)
  · apply sum_le_sum
    intro q h
    apply (sum_le_sum (fun y h₀ => pow_le_pow_left₀ (norm_nonneg _) (hv q h y h₀) 2)).trans
    rw [sum_const,nsmul_eq_mul]
    have hsub : Y q ⊆ smoothBox S := fun y h₀ => central_mem hs' (hy q h y h₀)
    exact mul_le_mul_of_nonneg_right (short_box_card hs hsub) (sq_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (short_box_card hq hi) (by positivity)).trans
  have hq' : 0 < Q := by linarith
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ Q*D^2)]

end SmallRow

end FactorRow
end MaynardReduction
