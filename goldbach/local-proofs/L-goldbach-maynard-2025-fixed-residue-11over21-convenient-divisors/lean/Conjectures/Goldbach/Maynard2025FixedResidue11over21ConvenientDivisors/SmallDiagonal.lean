import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallCollisions

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem trivial_packet {S : ℝ} (hs : 1 ≤ S) (l s : ℤ) (m : ℕ) :
    ‖packet S l s m‖ ≤ 4*S := by
  classical
  by_cases h : m = 0
  · simp [packet,h]
    linarith
  let _ : NeZero m := ⟨h⟩
  rw [packet,dite_eq_right h]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ smoothBox S, (1:ℝ))
  · apply sum_le_sum
    intro d _
    have hb := bump_bounds (d/S)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
    apply (mul_le_of_le_one_right hb.1 _).trans hb.2
    unfold inverseWave
    split <;> simp [ZMod.stdAddChar_apply]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact short_box_card hs (Subset.refl _)

theorem diagonal {P : Finset SmallRow} {U : Finset (SmallRow × SmallRow)}
    {I : SmallRow → SmallRow → Finset ℤ} {N R H D S Q : ℝ} (a d : ℤ)
    (hn : 0 ≤ N) (hr : 0 ≤ R) (hh : 0 ≤ H) (hp : ∀ p ∈ P, Valid p N R H)
    (hl : ∀ p ∈ P, N^2*R ≤ (den p:ℝ)) (hd : 0 ≤ D)
    (ht : ∀ p ∈ P, ((den p).natAbs.divisors.card:ℝ) ≤ D)
    (hu : ∀ p ∈ P, ((n p-u p).natAbs.divisors.card:ℝ) ≤ D)
    (hs : U ⊆ P ×ˢ P) (he : ∀ w ∈ U, cross w.1 w.2 = 0)
    (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hup : S ≤ 4*Q*R) (hi : ∀ w ∈ U, I w.1 w.2 ⊆ smoothBox Q) :
    ∑ w ∈ U, pairMass S a d (I w.1 w.2) w.1 w.2 ≤
      8192*D^4*(Q^2*R^2*N^2*H) := by
  have hq : 0 < Q := by linarith
  apply le_trans (b := ∑ _w ∈ U, 4*Q*(4*S))
  · apply sum_le_sum
    intro w hw
    unfold pairMass
    apply (sum_le_sum (fun _ _ => trivial_packet hS _ _ _)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (short_box_card hQ (hi w hw)) (by linarith)
  rw [sum_const,nsmul_eq_mul]
  have h₁ := collision_count hn hr hh hp hl hd ht hu hs he
  apply (mul_le_mul h₁ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 4*Q))
    (by have : 0 < S := by linarith
        positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end SmallRow

end FactorRow
end MaynardReduction
