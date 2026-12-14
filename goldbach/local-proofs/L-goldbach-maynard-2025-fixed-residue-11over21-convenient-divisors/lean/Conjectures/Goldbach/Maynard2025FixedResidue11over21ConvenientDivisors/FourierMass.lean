import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Completion

namespace MaynardReduction
namespace FactorRow
open Finset AddChar

variable {m : ℕ} [NeZero m]

theorem char_star (z : ZMod m) : star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [Complex.star_def,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]

theorem char_orthogonal (a b : ZMod m) :
    ∑ k : ZMod m, ZMod.stdAddChar (k*a) * star (ZMod.stdAddChar (k*b)) =
    if a = b then (m : ℂ) else 0 := by
  simp only [char_star,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub,mul_comm _ (a-b)]
  by_cases h : a = b
  · simp [h,ZMod.card]
  rw [ite_eq_right h]
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m (sub_ne_zero.mpr h))

theorem transform_mass {α : Type*} (D : Finset α) (f : α → ZMod m) (G : α → ℂ)
    (hi : Set.InjOn f (D : Set α)) :
    ∑ k : ZMod m, ‖∑ d ∈ D, G d * ZMod.stdAddChar (k*f d)‖^2 =
      (m : ℝ) * ∑ d ∈ D, ‖G d‖^2 := by
  classical
  have hpair (d e : α) :
      ∑ k : ZMod m, G d * ZMod.stdAddChar (k*f d) * star (G e * ZMod.stdAddChar (k*f e)) =
        G d * star (G e) * (if f d = f e then (m : ℂ) else 0) := by
    rw [← char_orthogonal,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [star_mul]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj',← Complex.star_def,star_sum]
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro d hd
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [hpair]
  rw [sum_eq_single_of_mem d hd]
  · rw [ite_eq_left rfl,mul_comm]
  intro e he hne
  rw [ite_eq_right (show f d ≠ f e from fun h => hne (hi hd he h).symm),mul_zero]

theorem fourier_mass (D : Finset ℤ) (G : ℤ → ℂ)
    (hi : Set.InjOn (fun d : ℤ => (d : ZMod m)) (D : Set ℤ)) :
    ∑ k : ZMod m, ‖fourierWeight D G k‖^2 = (m : ℝ) * ∑ d ∈ D, ‖G d‖^2 :=
  transform_mass D _ G hi

omit [NeZero m] in
theorem box_injective {R : ℝ} (hm : 3*R/2 < (m : ℝ)) :
    Set.InjOn (fun d : ℤ => (d : ZMod m)) (smoothBox R : Set ℤ) := by
  intro c hc d hd he
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub c d m).mp he
  obtain ⟨hl,hu⟩ := box_mem.mp hc
  obtain ⟨hl',hu'⟩ := box_mem.mp hd
  have hlt : (d-c).natAbs < m := by
    have he' : |(d : ℝ)-c| < (m : ℝ) := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hcast : ((d-c).natAbs : ℝ) = |(d : ℝ)-c| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
    rw [← hcast] at he'
    exact_mod_cast he'
  by_contra hne
  have hdvd : m ∣ (d-c).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hdvd)

theorem smooth_fourier_mass {R : ℝ} (hr : 2 ≤ R) (hm : 3*R/2 < (m : ℝ)) (c : ℤ) :
    ∑ k : ZMod m, ‖fourierWeight (smoothBox R) (fun d => smoothG R c d) k‖^2 ≤
      (m : ℝ)*(2*R) := by
  rw [fourier_mass _ _ (box_injective hm)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ (box_card hr)
  calc
    _ ≤ ∑ _d ∈ smoothBox R, (1 : ℝ)^2 := by
      apply sum_le_sum
      intro d _
      obtain ⟨h₁,h₂⟩ := smoothG_bounds R c d
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
      exact pow_le_pow_left₀ h₁ h₂ _
    _ = _ := by simp

open scoped Classical in
theorem complete_mass (v : ZMod m) :
    ∑ k : ZMod m, ‖completeSum k v‖^2 =
      (m : ℝ) * ((univ.filter (fun z : ZMod m => IsUnit z)).card : ℝ) := by
  classical
  let D := univ.filter (fun z : ZMod m => IsUnit z)
  let G := fun z : ZMod m => ZMod.stdAddChar (v*z⁻¹)
  have he (k : ZMod m) : completeSum k v = ∑ z ∈ D, G z * ZMod.stdAddChar (k*z) := by
    simp only [D,G,completeSum,sum_filter,AddChar.map_add_eq_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_comm]
  simp_rw [he]
  simpa [G,ZMod.stdAddChar_apply,D] using transform_mass D id G (Set.injOn_id _)

end FactorRow
end MaynardReduction
