import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierDecay
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace MaynardReduction
namespace FactorRow
open Finset Real

variable {m : ℕ} [NeZero m]

theorem char_lower (k : ZMod m) :
    4*|(k.valMinAbs:ℝ)| ≤ (m:ℝ)*‖ZMod.stdAddChar k-1‖ := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hpi := Real.pi_pos
  let u := π*(k.valMinAbs:ℝ)/m
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I*((2*u : ℝ):ℂ)) := by
    conv_lhs => rw [← k.coe_valMinAbs,ZMod.stdAddChar_coe]
    unfold u
    push_cast
    ring_nf
  have hu : |u| = π*|(k.valMinAbs:ℝ)|/m := by
    unfold u
    rw [abs_div,abs_mul,abs_of_pos hpi,abs_of_pos hm]
  have hb : 2*|(k.valMinAbs:ℝ)| ≤ m := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (show 2*k.valMinAbs.natAbs ≤ m by have := k.natAbs_valMinAbs_le; omega)
  have ht : |u| ≤ π/2 := by
    rw [hu,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hb hpi.le]
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.mul_abs_le_abs_sin ht) (by norm_num : (0:ℝ) ≤ 2)) hm.le)
  rw [hu]
  apply le_of_eq
  field_simp
  ring

noncomputable def lowModes (R H : ℝ) (m : ℕ) : Finset (ZMod m) := by
  classical
  by_cases h : m = 0
  · exact ∅
  let _ : NeZero m := ⟨h⟩
  exact univ.filter fun k : ZMod m => 4*R*|((-k).valMinAbs:ℝ)| ≤ m*H

theorem low_mem (R H : ℝ) (k : ZMod m) :
    k ∈ lowModes R H m ↔ 4*R*|((-k).valMinAbs:ℝ)| ≤ m*H := by
  classical
  simp [lowModes,NeZero.ne m]

theorem high_chord {R H : ℝ} (hr : 0 < R) {k : ZMod m} (hk : k ∉ lowModes R H m) :
    H ≤ R*‖chord k‖ := by
  have h := not_le.mp (mt (low_mem R H k).mpr hk)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)
  unfold chord
  linarith only [h,mul_le_mul_of_nonneg_left (char_lower (-k)) hr.le]

theorem complete_trivial (u v : ZMod m) : ‖completeSum u v‖ ≤ (m : ℝ) := by
  classical
  unfold completeSum
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _z : ZMod m, (1:ℝ))
  · apply sum_le_sum
    intro z _
    split <;> simp [ZMod.stdAddChar_apply]
  simp [ZMod.card]

theorem low_count {R H : ℝ} (hr : 0 < R) (hh : 0 ≤ H) :
    ((lowModes R H m).card : ℝ) ≤ m*H/(2*R)+1 := by
  let L := (m:ℝ)*H/(4*R)
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : (lowModes R H m).card ≤ (Icc (-⌊L⌋) ⌊L⌋).card := by
    apply card_le_card_of_injOn fun k => (-k).valMinAbs
    · intro k hk
      have he : |((-k).valMinAbs:ℝ)| ≤ L := by
        apply (le_div_iff₀ (by positivity : 0 < 4*R)).mpr
        rw [mul_comm]
        exact (low_mem R H k).mp hk
      rw [← Int.cast_abs,← Int.le_floor] at he
      exact mem_Icc.mpr (abs_le.mp he)
    intro a _ b _ he
    exact neg_injective (by simpa using congrArg (fun i : ℤ => (i : ZMod m)) he)
  apply (Nat.cast_le.mpr hc).trans
  have hf := Int.floor_nonneg.mpr hl
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  have he : m*H/(2*R) = 2*L := by unfold L; ring
  rw [he]
  linarith [Int.floor_le L]

noncomputable def dualTerm (R : ℝ) (c : ℤ) (v k : ZMod m) : ℂ :=
  fourierWeight (smoothBox R) (fun d => smoothG R c d) k * completeSum (-k) v

theorem mode_tail {n : ℕ} {C R H : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (hc : 0 < C)
    {c : ℤ} (v : ZMod m)
    (hd : ∀ k : ZMod m,
      (R*‖chord k‖)^n * ‖fourierWeight (smoothBox R) (fun d => smoothG R c d) k‖ ≤ C*R) :
    H^n * ‖(m:ℂ)⁻¹ * ∑ k : ZMod m, dualTerm R c v k -
      (m:ℂ)⁻¹ * ∑ k ∈ lowModes R H m, dualTerm R c v k‖ ≤ C*R*m := by
  classical
  have hr' : 0 < R := by linarith
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let A := univ \ lowModes R H m
  have ha : (A.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ A).trans_eq (ZMod.card m)
  rw [← mul_sub,← sum_sdiff_eq_sub (subset_univ _),norm_mul,norm_inv,Complex.norm_natCast,
    mul_left_comm,← div_eq_inv_mul,div_le_iff₀ hm]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (by positivity : 0 ≤ H^n)).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _k ∈ A, C*R*m)
  · apply sum_le_sum
    intro k hk
    have hh' := high_chord hr' (mem_sdiff.mp hk).2
    rw [dualTerm,norm_mul,← mul_assoc]
    apply mul_le_mul _ (complete_trivial _ _) (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hh' n)
      (norm_nonneg _)).trans (hd k)
  rw [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end FactorRow
end MaynardReduction
