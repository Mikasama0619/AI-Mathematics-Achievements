import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallHeight

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

noncomputable def pairMass (S : ℝ) (a d : ℤ) (I : Finset ℤ) (p z : SmallRow) :=
  ∑ q ∈ I, ‖packet S (a*cross p z) (u p*u z*d) ((base p*base z).natAbs*q.natAbs)‖

theorem off_diagonal {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a d : ℤ} {S Q N R H X : ℝ} {P : Finset SmallRow}
      {U : Finset (SmallRow × SmallRow)} {I : SmallRow → SmallRow → Finset ℤ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 0 < S → S ≤ 4*Q*R → a ≠ 0 →
      64*(a.natAbs:ℝ)*H*N^3*R ≤ X → (6*N*R*√Q)^2 ≤ X →
      (∀ p ∈ P, Valid p N R H) → U ⊆ P ×ˢ P →
      (∀ w ∈ U, cross w.1 w.2 ≠ 0) → (∀ w ∈ U, I w.1 w.2 ⊆ smoothBox Q) →
      ∑ w ∈ U, pairMass S a d (I w.1 w.2) w.1 w.2 ≤
        C*X^e*(N^5*(Q*√Q)*R^3*H^2) := by
  obtain ⟨C,hC,h⟩ := packet_scale he
  refine ⟨256*C,by positivity,?_⟩
  intro a d S Q N R H X P U I hq hn hr hh hs hu ha hx hz hp hsub hne hi
  have hn' : 0 < N := by linarith
  have hr' : 0 < R := by linarith
  have hq' : 0 < Q := by linarith
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hz
  apply le_trans (b := ∑ _w ∈ U, C*X^e*(Q*√Q*N*R))
  · apply sum_le_sum
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hsub hw)
    have vp := hp w.1 h₁
    have vz := hp w.2 h₂
    obtain ⟨hb,hl⟩ := pair_heights vp vz a
    have hpos : 0 < base w.1*base w.2 :=
      mul_pos (mul_pos vp.np vp.rp) (mul_pos vz.np vz.rp)
    exact h (s := u w.1*u w.2*d) hq hn hr hs hu (Int.natAbs_pos.mpr hpos.ne') hb
      (mul_ne_zero ha (hne w hw)) (hl.trans hx) hz (hi w hw)
  have hc := population hn'.le hr'.le hh hp
  have hc' : (U.card:ℝ) ≤ (16*N^2*R*H)^2 := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [card_product,Nat.cast_mul,← sq]
    gcongr
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
  exact le_of_eq (by ring)

theorem off_budget {N Q R H K E x : ℝ} (hn : 0 ≤ N) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (he : 0 < E) (hx : 0 < x) (hh : K*H^2*x^2 ≤ Q^4*R^4*N^2*E)
    (hlim : N^3*Q^3*√Q*R^4*E^6 ≤ x^2) :
    K*(N^5*(Q*√Q)*R^3*H^2) ≤ N^4*Q^2*R^3/E^5 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ N^5*Q*√Q*R^3*E^5),
    mul_le_mul_of_nonneg_right hlim (by positivity : 0 ≤ N^4*Q^2*R^3)]

end SmallRow

end FactorRow
end MaynardReduction
