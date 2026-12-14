import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ShortModes
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace MaynardReduction
namespace FactorRow
open Finset ArithmeticFunction

variable {m : ℕ} [NeZero m]

theorem unit_expansion (y : ℕ) :
    (if Nat.Coprime y m then (1:ℂ) else 0) =
      ∑ d ∈ m.divisors, if d ∣ y then (moebius d : ℂ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right y (NeZero.pos m)
  have he : m.divisors.filter (fun d => d ∣ y) = (y.gcd m).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have hm := NeZero.ne m
    have hn := hg.ne'
    tauto
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (y.gcd m)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  rw [← sum_filter,he,← Int.cast_sum,h]
  simp [Nat.coprime_iff_gcd_eq_one,apply_ite]

omit [NeZero m] in
theorem inverse_perm {s z : ZMod m} (hs : IsUnit s) (hz : IsUnit z) :
    IsUnit (s⁻¹*z⁻¹) ∧ s⁻¹*(s⁻¹*z⁻¹)⁻¹ = z := by
  have h : s⁻¹*z⁻¹*(s*z) = 1 := by
    rw [mul_mul_mul_comm,ZMod.inv_mul_of_unit _ hs,ZMod.inv_mul_of_unit _ hz,one_mul]
  exact ⟨⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩, by
    rw [ZMod.inv_eq_of_mul_eq_one _ _ _ h,← mul_assoc,ZMod.inv_mul_of_unit _ hs,one_mul]⟩

theorem zero_character (l : ℕ) {s : ZMod m} (hs : IsUnit s) :
    completeSum 0 ((l:ZMod m)*s⁻¹) =
      ∑ y ∈ (range m).filter (fun y => Nat.Coprime y m),
        ZMod.stdAddChar ((l:ZMod m)*(y:ZMod m)) := by
  classical
  unfold completeSum
  rw [← sum_filter]
  apply sum_bij (fun z _ => (s⁻¹*z⁻¹).val)
  · intro z hz
    have h := (inverse_perm hs (mem_filter.mp hz).2).1
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rwa [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  · intro a ha b hb he
    have h := ZMod.val_injective m he
    have hy := (inverse_perm hs (mem_filter.mp ha).2).2
    rw [h] at hy
    exact hy.symm.trans (inverse_perm hs (mem_filter.mp hb).2).2
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨ha,hb⟩ := inverse_perm hs ((ZMod.isUnit_iff_coprime y m).mpr h₂)
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,ha⟩,by rw [hb,ZMod.val_natCast_of_lt (mem_range.mp h₁)]⟩
  · intro z _
    rw [ZMod.natCast_zmod_val,zero_mul,zero_add,mul_assoc]

theorem progression_norm (l : ℕ) {d : ℕ} (hd : d ∈ m.divisors) :
    ‖∑ y ∈ (range m).filter (fun y => d ∣ y),
      ZMod.stdAddChar ((l:ZMod m)*(y:ZMod m))‖ ≤ (l.gcd m : ℝ) := by
  have hd' := Nat.pos_of_mem_divisors hd
  have hdm := (Nat.mem_divisors.mp hd).1
  let a := ZMod.stdAddChar ((l:ZMod m)*(d:ZMod m))
  have he : (∑ y ∈ (range m).filter (fun y => d ∣ y),
      ZMod.stdAddChar ((l:ZMod m)*(y:ZMod m))) = ∑ j ∈ range (m/d), a^j := by
    symm
    apply sum_bij (fun j _ => d*j)
    · intro j hj
      have h := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd'
      rw [Nat.mul_div_cancel' hdm] at h
      exact mem_filter.mpr ⟨mem_range.mpr h,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd' h
    · intro y hy
      obtain ⟨hy,hdy⟩ := mem_filter.mp hy
      obtain ⟨j,rfl⟩ := hdy
      refine ⟨j,mem_range.mpr ?_,rfl⟩
      apply lt_of_mul_lt_mul_left' (a := d)
      rw [Nat.mul_div_cancel' hdm]
      exact mem_range.mp hy
    · intro j _
      rw [Nat.cast_mul,← mul_assoc,mul_comm _ (j : ZMod m),← nsmul_eq_mul,
        AddChar.map_nsmul_eq_pow]
  rw [he]
  by_cases ha : a = 1
  · have hzero : (l:ZMod m)*d = 0 := by
      apply ZMod.injective_stdAddChar
      exact ha.trans (AddChar.map_zero_eq_one _).symm
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at hzero
    have hdiv : m/d ∣ l :=
      Nat.dvd_of_mul_dvd_mul_right hd' (by rw [Nat.div_mul_cancel hdm]; exact hzero)
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right l (NeZero.pos m))
      (Nat.dvd_gcd hdiv (Nat.div_dvd_of_dvd hdm))
    simpa [ha] using (Nat.cast_le.mpr hg : ((m/d:ℕ):ℝ) ≤ _)
  have hz : a^(m/d) = 1 := by
    unfold a
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_left_comm,← Nat.cast_mul,
      Nat.div_mul_cancel hdm,ZMod.natCast_self,mul_zero,AddChar.map_zero_eq_one]
  rw [geom_sum_eq ha,hz,sub_self,zero_div,norm_zero]
  positivity

theorem ramanujan_bound (l : ℕ) {s : ZMod m} (hs : IsUnit s) :
    ‖completeSum 0 ((l:ZMod m)*s⁻¹)‖ ≤ (m.divisors.card:ℝ)*(l.gcd m:ℝ) := by
  let g (y : ℕ) := ZMod.stdAddChar ((l:ZMod m)*(y:ZMod m))
  have h (y : ℕ) : (if y.Coprime m then g y else 0) =
      ∑ d ∈ m.divisors, (moebius d:ℂ)*(if d ∣ y then g y else 0) := by
    rw [← show (if y.Coprime m then (1:ℂ) else 0)*g y =
      (if y.Coprime m then g y else 0) by split <;> simp,unit_expansion,sum_mul]
    exact sum_congr rfl (fun d _ => by split <;> simp)
  rw [zero_character l hs,sum_filter]
  change ‖∑ y ∈ range m, if y.Coprime m then g y else 0‖ ≤ _
  simp_rw [h]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  rw [← mul_sum,← sum_filter,norm_mul]
  have hm : ‖(moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (progression_norm l hd)

end FactorRow
end MaynardReduction
