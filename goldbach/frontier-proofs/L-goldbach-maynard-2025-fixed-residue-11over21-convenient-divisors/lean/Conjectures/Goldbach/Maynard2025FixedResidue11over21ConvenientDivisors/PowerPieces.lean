import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarOuter

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem fourth_sum (J : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ range J, f i‖^4 ≤ (J:ℝ)^3*∑ i ∈ range J, ‖f i‖^4 := by
  have step (g : ℕ → ℝ) : (∑ i ∈ range J, g i)^2 ≤ (J:ℝ)*∑ i ∈ range J, (g i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1:ℝ)) g
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ f) 2).trans (step fun i => ‖f i‖)
  have h' := step fun i => ‖f i‖^2
  simp only [← pow_mul,show 2*2 = 4 by decide] at h'
  have he := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul,show 2*2 = 4 by decide,mul_pow] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left h' (sq_nonneg (J:ℝ))).trans
  exact le_of_eq (by ring)

theorem pieces_fourth {J : ℕ} {f : Coloring} {T : Family} {V H : Finset ℤ} {a : ℤ}
    {w : InputWeight} {P : Finset Triple} {u : Coef} {D B C : ℝ} {g : Family → ℝ}
    (hc : ∀ q ∈ V, ∀ p ∈ T q, f q p < J) (hp : ∀ p ∈ P, p.2.2 ∈ V)
    (he : ∀ i ∈ range J, ‖weighted P u (innerSum (piece T f i) H a w)‖^4 ≤
      D*(B+C*g (piece T f i))) :
    ‖weighted P u (innerSum T H a w)‖^4 ≤
      (J:ℝ)^3*D*((J:ℝ)*B+C*∑ i ∈ range J, g (piece T f i)) := by
  rw [weighted_pieces hc hp]
  apply (fourth_sum J _).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : 0 ≤ (J:ℝ)^3)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,mul_assoc]

end FactorRow
end MaynardReduction
