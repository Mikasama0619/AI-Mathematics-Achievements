import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RatioPacking

namespace MaynardReduction
namespace FactorRow
open Finset Real

variable {m : ℕ} [NeZero m]

theorem complete_operator (K : Finset (ZMod m)) (w : ZMod m → ℂ) :
    ∑ v : ZMod m, ‖(m:ℂ)⁻¹ * ∑ k ∈ K, w k * completeSum (-k) v‖^2 ≤
      ∑ k ∈ K, ‖w k‖^2 := by
  classical
  let D := univ.filter fun z : ZMod m => IsUnit z
  let F (z : ZMod m) := ∑ k ∈ K, w k*ZMod.stdAddChar (z*(-k))
  have hi : Set.InjOn (fun z => z⁻¹) (D : Set (ZMod m)) := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have h₁ := ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit a ha')
    have h₂ := ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit b hb')
    exact h₁.symm.trans ((congrArg Inv.inv he).trans h₂)
  have h (v : ZMod m) : (∑ k ∈ K, w k * completeSum (-k) v) =
      ∑ z ∈ D, F z*ZMod.stdAddChar (v*z⁻¹) := by
    simp only [D,F,completeSum,← sum_filter,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro k _
    rw [AddChar.map_add_eq_mul,mul_comm (-k),mul_assoc]
  have hf : ∑ z : ZMod m, ‖F z‖^2 = (m:ℝ)*∑ k ∈ K, ‖w k‖^2 :=
    transform_mass K (fun k => -k) w (fun _ _ _ _ he => neg_injective he)
  simp_rw [h,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  rw [← mul_sum,transform_mass D _ F hi]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ht := (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun z _ _ => sq_nonneg ‖F z‖)).trans hf.le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hm.le)
    (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

noncomputable def response (R H : ℝ) (c : ℤ) (v : ZMod m) :=
  (m:ℂ)⁻¹ * ∑ k ∈ (lowModes R H m).erase 0, dualTerm R c v k

theorem response_energy {R : ℝ} (hr : 2 ≤ R) (hm : 3*R/2 < (m:ℝ))
    (H : ℝ) (c : ℤ) :
    ∑ v : ZMod m, ‖response R H c v‖^2 ≤ (m:ℝ)*(2*R) := by
  let w (k : ZMod m) := fourierWeight (smoothBox R) (fun d => smoothG R c d) k
  apply (complete_operator _ w).trans
  apply le_trans _ (smooth_fourier_mass hr hm c)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [NeZero m] in
theorem small_content_energy {L S G R : ℝ} (hl : 0 < L) (hs : 0 < S) (hg : 0 ≤ G)
    (hr : 2 ≤ R) (H : ℝ) (c b : ℤ) (hm : 3*R/2 < (b.natAbs:ℝ))
    {A : Finset Node} (ha : ∀ p ∈ A, InBand L S p) (hd : ∀ p ∈ A, (content p:ℝ) ≤ G) :
    ∑ p ∈ A, ‖oscRow R H c p.1 p.2 b‖^2 ≤
      (8*L*S+G*b.natAbs)*(2*R) := by
  have hb : b ≠ 0 := by intro h; simp [h] at hm; linarith
  let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
  let B := A.filter fun p => IsCoprime p.2 b
  let f := fun y : ZMod b.natAbs => ‖response R H c y‖^2
  have he : (∑ p ∈ A, ‖oscRow R H c p.1 p.2 b‖^2) =
      ∑ p ∈ B, f (residue b.natAbs p) := by
    unfold B
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hc : IsCoprime p.2 b <;> simp [oscRow,hb,hc,f,residue,response]
  have hu : ∀ p ∈ B, IsUnit (p.2 : ZMod b.natAbs) :=
    fun _ hp => (coe_unit _ _).mpr (mem_filter.mp hp).2
  rw [he]
  apply (ratio_weighted hl hs hg (fun _ hp => ha _ (mem_filter.mp hp).1)
    hu (fun _ hp => hd _ (mem_filter.mp hp).1) f (fun _ => sq_nonneg _)).trans
  have hm' : (0:ℝ) < b.natAbs := by linarith
  apply (mul_le_mul_of_nonneg_left (response_energy hr hm H c) (by positivity)).trans
  apply le_of_eq
  field_simp

end FactorRow
end MaynardReduction
