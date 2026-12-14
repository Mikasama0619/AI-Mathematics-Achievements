import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketAverage

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem short_box_card {Q : ℝ} (hq : 1 ≤ Q) {I : Finset ℤ} (hi : I ⊆ smoothBox Q) :
    (I.card:ℝ) ≤ 4*Q := by
  rcases le_total 2 Q with h | h
  · exact (Nat.cast_le.mpr (card_le_card hi)).trans ((box_card h).trans (by linarith))
  have hs : I ⊆ Icc (1:ℤ) 4 := by
    intro q hq'
    have hp := box_pos (by linarith : 0 < Q) (hi hq')
    have hu : (q:ℝ) < 5 := by linarith [(box_mem.mp (hi hq')).2]
    have : q < 5 := by exact_mod_cast hu
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := (card_le_card hs).trans (by decide : (Icc (1:ℤ) 4).card ≤ 4)
  exact (show (I.card:ℝ) ≤ 4 by exact_mod_cast hc).trans (by linarith)

theorem packet_scale {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℕ} {l s : ℤ} {S Q N R X : ℝ} {I : Finset ℤ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 < S → S ≤ 4*Q*R → 0 < b →
      (b:ℝ) ≤ 16*N^2*R^2 → l ≠ 0 → (l.natAbs:ℝ) ≤ X →
      (6*N*R*√Q)^2 ≤ X → I ⊆ smoothBox Q →
      ∑ q ∈ I, ‖packet S l s (b*q.natAbs)‖ ≤ C*X^e*(Q*√Q*N*R) := by
  obtain ⟨A,hA,h⟩ := packet_average (by positivity : 0 < e/2)
  obtain ⟨B,hB,hb⟩ := divisor_bound (e/2) (by positivity)
  refine ⟨A*(24+12*B),by positivity,?_⟩
  intro b l s S Q N R X I hQ hN hR hS hs hp hbu hl hlu hX hi
  have hq : 0 < Q := by linarith
  have hn : 0 < N := by linarith
  have hr : 0 < R := by linarith
  have ht : 1 ≤ √Q := Real.one_le_sqrt.mpr hQ
  let Z := (6*N*R*√Q)^2
  have hz : 0 < Z := by unfold Z; positivity
  have hx : 1 ≤ X := by
    apply le_trans _ hX
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hN) hR) ht
  have hx' : 0 < X := by linarith
  have hu : ∀ q ∈ I, ((b*q.natAbs:ℕ):ℝ) ≤ Z := by
    intro q hq'
    rw [Nat.cast_mul,← Int.cast_natCast q.natAbs,Int.natAbs_of_nonneg (box_pos hq (hi hq')).le]
    apply (mul_le_mul hbu (box_mem.mp (hi hq')).2
      (by exact_mod_cast (box_pos hq (hi hq')).le) (by positivity)).trans
    unfold Z
    rw [mul_pow,Real.sq_sqrt hq.le]
    exact le_of_eq (by ring)
  apply (h hp hl hS hq hz hi hu).trans
  have hd := (hb _ (Int.natAbs_pos.mpr hl)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlu (by positivity)) hB.le)
  have hf := one_le_rpow hx (by positivity : 0 ≤ e/2)
  have h₁ : (I.card:ℝ)*√Z ≤ 24*X^(e/2)*(Q*√Q*N*R) := by
    unfold Z
    rw [Real.sqrt_sq (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (short_box_card hQ hi) (by positivity : 0 ≤ 6*N*R*√Q),
      mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ Q*√Q*N*R)]
  have h₂ : 3*S*(l.natAbs.divisors.card:ℝ) ≤ 12*B*X^(e/2)*(Q*√Q*N*R) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3)) hd
      (by positivity) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ht hN)
      (by positivity : 0 ≤ Q*R*B*X^(e/2))]
  have hv := Real.rpow_le_rpow hz.le hX (by positivity : 0 ≤ e/2)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hv hA.le) (add_le_add h₁ h₂)
    (by positivity) (by positivity)).trans
  have he' : X^(e/2)*X^(e/2) = X^e := by rw [← Real.rpow_add hx',add_halves]
  rw [← he']
  exact le_of_eq (by ring)

end FactorRow
end MaynardReduction
