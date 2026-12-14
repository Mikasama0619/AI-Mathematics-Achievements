import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallDiagonal

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

theorem row_control {N R H X Q : ℝ} {p : SmallRow} (hp : Valid p N R H)
    (hn : 1 ≤ N) (hr : 1 ≤ R) (hq : 1 ≤ Q) (hx : (6*N*R*√Q)^2 ≤ X) :
    ((den p).natAbs:ℝ) ≤ X ∧ ((n p-u p).natAbs:ℝ) ≤ X := by
  have hn' : 0 < N := by linarith
  have hr' : 0 < R := by linarith
  have hq' : 0 < Q := by linarith
  have h₁ : 8*N^2*R ≤ X := by
    apply le_trans _ hx
    rw [mul_pow,Real.sq_sqrt hq'.le]
    have ht := one_le_mul_of_one_le_of_one_le hr hq
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ N^2*R),
      show 0 ≤ N^2*R by positivity]
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Int.natAbs_sub_le (n p) (u p))
  rw [Nat.cast_add] at h₂
  refine ⟨(heights hp).2.1.trans h₁,?_⟩
  linarith only [h₂,hp.bn,hp.bu,h₁,hn',
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hn hr) hn'.le]

theorem d4_estimate {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a d : ℤ} {S Q N R H X : ℝ} {P : Finset SmallRow}
      {U : Finset (SmallRow × SmallRow)} {I : SmallRow → SmallRow → Finset ℤ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → a ≠ 0 →
      64*(a.natAbs:ℝ)*H*N^3*R ≤ X → (6*N*R*√Q)^2 ≤ X →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      U ⊆ P ×ˢ P → (∀ w ∈ U, I w.1 w.2 ⊆ smoothBox Q) →
      ∑ w ∈ U, pairMass S a d (I w.1 w.2) w.1 w.2 ≤
        C*X^e*(Q^2*R^2*N^2*H + N^5*(Q*√Q)*R^3*H^2) := by
  obtain ⟨B,hB,hb⟩ := divisor_bound (e/4) (by positivity)
  obtain ⟨A,hA,h⟩ := off_diagonal he
  refine ⟨8192*B^4+A,by positivity,?_⟩
  intro a d S Q N R H X P U I hq hn hr hh hs hu ha hx hz hp hl hsub hi
  have hn' : 0 < N := by linarith
  have hr' : 0 < R := by linarith
  have hq' : 0 < Q := by linarith
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hz
  let D := B*X^(e/4)
  have hd : 0 ≤ D := by unfold D; positivity
  have hv {z : ℤ} (hne : z ≠ 0) (hv' : (z.natAbs:ℝ) ≤ X) :
      (z.natAbs.divisors.card:ℝ) ≤ D :=
    (hb _ (Int.natAbs_pos.mpr hne)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hv' (by positivity)) hB.le)
  let f := fun w : SmallRow × SmallRow => cross w.1 w.2 = 0
  have h₁ := diagonal (I := I) a d hn'.le hr'.le hh hp hl hd
    (fun p h₀ => hv (show 0 < den p from mul_pos (mul_pos (hp p h₀).np (hp p h₀).rp)
      (hp p h₀).up).ne' (row_control (hp p h₀) hn hr hq hz).1)
    (fun p h₀ => hv (sub_ne_zero.mpr (hp p h₀).diff) (row_control (hp p h₀) hn hr hq hz).2)
    ((filter_subset f U).trans hsub) (fun _ hw => (mem_filter.mp hw).2) hq hs hu
    (fun w hw => hi w (mem_filter.mp hw).1)
  have h₂ := h (d := d) (I := I) hq hn hr hh (by linarith : 0 < S) hu ha hx hz hp
    ((filter_subset (fun w => ¬ f w) U).trans hsub) (fun _ hw => (mem_filter.mp hw).2)
    (fun w hw => hi w (mem_filter.mp hw).1)
  rw [← sum_filter_add_sum_filter_not U f]
  apply (add_le_add h₁ h₂).trans
  have hD : D^4 = B^4*X^e := by
    unfold D
    rw [mul_pow,← Real.rpow_mul_natCast hx'.le]
    push_cast
    ring_nf
  rw [hD]
  linarith only [show 0 ≤ A*X^e*(Q^2*R^2*N^2*H) by positivity,
    show 0 ≤ B^4*X^e*(N^5*(Q*√Q)*R^3*H^2) by positivity]

end SmallRow

end FactorRow
end MaynardReduction
