import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.NonzeroModes
import Conjectures.SieveParity.KloostermanGeneralWeilBound

namespace MaynardReduction
namespace FactorRow
open Finset Real

variable {m : ℕ} [NeZero m]

theorem val_conductor (u : ZMod m) : u.val.gcd m ∣ u.valMinAbs.natAbs := by
  have he : ((u.val:ℤ) : ZMod m) = (u.valMinAbs : ZMod m) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.coe_valMinAbs]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hd : ((u.val.gcd m:ℕ):ℤ) ∣ u.valMinAbs :=
    (dvd_sub_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))).mp
      ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans h)
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem complete_weil (u v : ZMod m) :
    ‖completeSum u v‖^2 ≤ (m.divisors.card:ℝ)^2*(u.valMinAbs.natAbs.gcd m:ℝ)*m := by
  classical
  have hm := NeZero.pos m
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound m u.val v.val hm
  simp only [NeZero.ne m,dite_false] at hw
  have he : completeSum u v = ∑ z : (ZMod m)ˣ,
      Complex.exp ((2*(π:ℂ)*Complex.I)*
        (((u.val*(z:ZMod m).val + v.val*((z⁻¹:(ZMod m)ˣ):ZMod m).val : ℕ):ℂ)/(m:ℂ))) := by
    symm
    unfold completeSum
    rw [← sum_filter]
    apply sum_bij (fun (z : (ZMod m)ˣ) _ => (z:ZMod m))
    · exact fun z _ => mem_filter.mpr ⟨mem_univ _,z.isUnit⟩
    · exact fun _ _ _ _ he => Units.ext he
    · intro z hz
      exact ⟨(mem_filter.mp hz).2.unit,mem_univ _,rfl⟩
    intro z _
    let a := u.val*(z:ZMod m).val + v.val*((z⁻¹:(ZMod m)ˣ):ZMod m).val
    have hz : ((a:ℤ):ZMod m) = u*(z:ZMod m)+v*(z:ZMod m)⁻¹ := by
      rw [Int.cast_natCast]
      simp only [a,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
        ZMod.inv_coe_unit]
    rw [← hz,ZMod.stdAddChar_coe,Int.cast_natCast,mul_div_assoc]
  have hg : (u.val.gcd v.val).gcd m ≤ u.valMinAbs.natAbs.gcd m := by
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm)
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    exact dvd_trans (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)) (val_conductor u)
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
  gcongr

noncomputable def conductor (k : ZMod m) := (-k).valMinAbs.natAbs.gcd m

theorem conductor_sum {R H : ℝ} (hr : 0 < R) (hh : 0 ≤ H) :
    (∑ k ∈ (lowModes R H m).erase 0, (conductor k:ℝ)) * R ≤
      (m.divisors.card:ℝ)*m*H := by
  let A := (lowModes R H m).erase 0
  have hmem : ∀ k ∈ A, conductor k ∈ m.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne m⟩
  rw [← sum_fiberwise_of_maps_to hmem,sum_mul,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  let S := A.filter (fun k => conductor k = d)
  have hd' := Nat.pos_of_mem_divisors hd
  let f := fun k : ZMod m => (-k).valMinAbs / (d:ℤ)
  have he (k : ZMod m) (hk : k ∈ S) : f k * (d:ℤ) = (-k).valMinAbs := by
    apply Int.ediv_mul_cancel
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,← (mem_filter.mp hk).2]
    exact Nat.gcd_dvd_left _ _
  let U := (m:ℝ)*H/(4*R*d)
  have hu : 0 ≤ U := by unfold U; positivity
  have hc : S.card ≤ ((Icc (-⌊U⌋) ⌊U⌋).erase 0).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hne,hk'⟩ := mem_erase.mp (mem_filter.mp hk).1
      apply mem_erase.mpr
      constructor
      · intro hz
        have h := he k hk
        rw [hz,zero_mul] at h
        have ha := congrArg (fun i : ℤ => (i:ZMod m)) h
        exact hne (by simpa using ha.symm)
      have h : |(f k:ℝ)| ≤ U := by
        apply (le_div_iff₀ (by positivity : 0 < 4*R*d)).mpr
        have h₁ := (low_mem R H k).mp hk'
        rw [← he k hk,Int.cast_mul,Int.cast_natCast,abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at h₁
        linarith only [h₁]
      rw [← Int.cast_abs,← Int.le_floor] at h
      exact mem_Icc.mpr (abs_le.mp h)
    intro a ha b hb h
    have heq := (he a ha).symm.trans ((congrArg (· * (d:ℤ)) h).trans (he b hb))
    simpa using congrArg (fun i : ℤ => (i:ZMod m)) heq
  have hf := Int.floor_nonneg.mpr hu
  rw [card_erase_of_mem (mem_Icc.mpr (by omega)),Int.card_Icc] at hc
  have hcard : (S.card:ℝ) ≤ 2*U := by
    have h : (S.card:ℤ) ≤ 2*⌊U⌋ := by omega
    have h' : (S.card:ℝ) ≤ 2*(⌊U⌋:ℝ) := by exact_mod_cast h
    linarith [Int.floor_le U]
  have heq : ∑ k ∈ S, (conductor k:ℝ) = (S.card:ℝ)*d := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ hk => congrArg Nat.cast (mem_filter.mp hk).2)
  change (∑ k ∈ S, (conductor k:ℝ))*R ≤ _
  rw [heq]
  have hu' := (le_div_iff₀ (by positivity : 0 < 4*R*d)).mp
    (show (S.card:ℝ)/2 ≤ U by linarith)
  linarith only [hu',show 0 ≤ (S.card:ℝ)*d*R by positivity]

theorem weight_any {R : ℝ} (hr : 2 ≤ R) (c : ℤ) (k : ZMod m) :
    ‖fourierWeight (smoothBox R) (fun d => smoothG R c d) k‖ ≤ 2*R := by
  unfold fourierWeight
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ smoothBox R, (1:ℝ))
  · apply sum_le_sum
    intro d _
    obtain ⟨h₁,h₂⟩ := smoothG_bounds R c d
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
    simpa [ZMod.stdAddChar_apply] using h₂
  simpa using box_card hr

theorem dual_square {R H : ℝ} (hr : 2 ≤ R) (hh : 0 ≤ H) (c : ℤ) (v : ZMod m) :
    ∑ k ∈ (lowModes R H m).erase 0, ‖(m:ℂ)⁻¹ * dualTerm R c v k‖^2 ≤
      4*R*(m.divisors.card:ℝ)^3*H := by
  have hr' : 0 < R := by linarith
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let B := (m.divisors.card:ℝ)
  apply le_trans (b := ∑ k ∈ (lowModes R H m).erase 0, 4*R^2*B^2/m*(conductor k:ℝ))
  · apply sum_le_sum
    intro k _
    rw [dualTerm,norm_mul,norm_inv,Complex.norm_natCast,norm_mul,mul_pow,mul_pow]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (weight_any hr c k) 2)
      (complete_weil (-k) v) (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans
    unfold conductor B
    apply le_of_eq
    field_simp
    ring
  rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ hm]
  have h := mul_le_mul_of_nonneg_left (conductor_sum (m := m) hr' hh)
    (by positivity : 0 ≤ 4*R*B^2)
  unfold B at *
  linarith only [h]

end FactorRow
end MaynardReduction
