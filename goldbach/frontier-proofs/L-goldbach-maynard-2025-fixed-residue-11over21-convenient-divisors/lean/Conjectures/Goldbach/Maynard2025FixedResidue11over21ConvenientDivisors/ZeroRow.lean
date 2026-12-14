import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TruncatedKernel
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZeroCharacter

namespace MaynardReduction
namespace FactorRow
open Finset Real

theorem box_gcd_sum {R : ℝ} (hr : 0 < R) {l : ℕ} (hl : 0 < l) :
    ∑ c ∈ smoothBox R, ((l.gcd c.natAbs) : ℝ) ≤ (l.divisors.card:ℝ)*(9*R/4) := by
  let g := fun c : ℤ => l.gcd c.natAbs
  have hmem : ∀ c ∈ smoothBox R, g c ∈ l.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hl.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmem,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  let S := (smoothBox R).filter fun c => g c = d
  have he (c : ℤ) (hc : c ∈ S) : c.natAbs/d*d = c.natAbs := by
    rw [← (mem_filter.mp hc).2]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : S.card ≤ (Icc 1 (⌊9*R/4⌋₊/d)).card := by
    apply card_le_card_of_injOn fun c => c.natAbs/d
    · intro c hh
      have hb := (mem_filter.mp hh).1
      have hp := box_pos hr hb
      apply mem_Icc.mpr
      constructor
      · have hz : c.natAbs/d ≠ 0 := by
          intro hn
          have := he c hh
          rw [hn,zero_mul] at this
          omega
        exact Nat.one_le_iff_ne_zero.mpr hz
      apply Nat.div_le_div_right
      apply Nat.le_floor
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le]
      exact (box_mem.mp hb).2
    intro a ha b hb h
    have ha' := box_pos hr (mem_filter.mp ha).1
    have hb' := box_pos hr (mem_filter.mp hb).1
    have hh := (he a ha).symm.trans ((congrArg (· * d) h).trans (he b hb))
    omega
  have hle : S.card*d ≤ ⌊9*R/4⌋₊ := by
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)
  apply le_trans (b := ∑ _c ∈ S, (d:ℝ))
  · apply le_of_eq
    exact sum_congr rfl (fun _ hh => congrArg Nat.cast (mem_filter.mp hh).2)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul]
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

theorem gcd_scale (a b c : ℕ) (hb : 0 < b) (ha : 0 < a) :
    a.gcd (b*c) ≤ b*a.gcd c := by
  rw [← Nat.gcd_mul_left]
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hb ha))
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem weight_zero {R : ℝ} (hr : 2 ≤ R) (c : ℤ) {m : ℕ} [NeZero m] :
    ‖fourierWeight (smoothBox R) (fun d => smoothG R c d) (0:ZMod m)‖ ≤ 2*R := by
  unfold fourierWeight
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ smoothBox R, (1:ℝ))
  · apply sum_le_sum
    intro d _
    obtain ⟨h₁,h₂⟩ := smoothG_bounds R c d
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁] using h₂
  simpa using box_card hr

noncomputable def mainRow (R : ℝ) (c l s b : ℤ) : ℂ := by
  classical
  exact if hb : b ≠ 0 then
    let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
    if IsCoprime s b then
      (b.natAbs : ℂ)⁻¹ * dualTerm R c ((l : ZMod b.natAbs)*(s : ZMod b.natAbs)⁻¹) 0
    else 0
  else 0

theorem main_row_bound {R : ℝ} (hr : 2 ≤ R) {c l b : ℤ} (hc : c ∈ smoothBox R)
    (hl : 0 < l) (hb : 0 < b) (s : ℤ) :
    ‖mainRow R c l s (b*c)‖ ≤
      3*((b*c).natAbs.divisors.card : ℝ)*l.natAbs.gcd c.natAbs := by
  have hc' := box_pos (by linarith : 0 < R) hc
  have hm := mul_pos hb hc'
  let _ : NeZero (b*c).natAbs := ⟨Int.natAbs_ne_zero.mpr hm.ne'⟩
  rw [mainRow,dite_eq_left hm.ne']
  by_cases hs : IsCoprime s (b*c)
  · simp only [hs,ite_true,dualTerm,neg_zero,norm_mul,norm_inv,Complex.norm_natCast]
    have h₁ := ramanujan_bound l.natAbs ((coe_unit s (b*c)).mpr hs)
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hl.le] at h₁
    have h₂ : (l.natAbs.gcd (b*c).natAbs:ℝ) ≤
        (b.natAbs:ℝ)*l.natAbs.gcd c.natAbs := by
      rw [Int.natAbs_mul,← Nat.cast_mul]
      exact Nat.cast_le.mpr (gcd_scale _ _ _
        (Int.natAbs_pos.mpr hb.ne') (Int.natAbs_pos.mpr hl.ne'))
    have hpos : (0:ℝ) < (b*c).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm.ne')
    rw [← div_eq_inv_mul,div_le_iff₀ hpos]
    have hr' : 0 < R := by linarith
    apply (mul_le_mul (weight_zero hr c) (h₁.trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) (norm_nonneg _) (by positivity)).trans
    have h₃ : 2*R*b.natAbs ≤ 3*((b*c).natAbs:ℝ) := by
      rw [Int.natAbs_mul,Nat.cast_mul,← Int.cast_natCast c.natAbs,
        Int.natAbs_of_nonneg hc'.le]
      have h₄ : 2*R ≤ 3*(c:ℝ) := by linarith [(box_mem.mp hc).1]
      linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) b.natAbs)]
    linarith only [mul_le_mul_of_nonneg_right h₃
      (by positivity : 0 ≤ ((b*c).natAbs.divisors.card:ℝ)*l.natAbs.gcd c.natAbs)]
  simp only [hs,ite_false,norm_zero]
  positivity

noncomputable def mainKernel (R : ℝ) : Kernel :=
  fun l p => ∑ c ∈ smoothBox R, mainRow R c l p.1 (p.2*c)

theorem main_kernel_bound {R D : ℝ} (hr : 2 ≤ R) {l b : ℤ}
    (hl : 0 < l) (hb : 0 < b) (s : ℤ) (hd : 0 ≤ D)
    (hv : ∀ c ∈ smoothBox R, ((b*c).natAbs.divisors.card:ℝ) ≤ D) :
    ‖mainKernel R l (s,b)‖ ≤ 7*D*l.natAbs.divisors.card*R := by
  unfold mainKernel
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ c ∈ smoothBox R, 3*D*(l.natAbs.gcd c.natAbs : ℝ))
  · apply sum_le_sum
    intro c hc
    exact (main_row_bound hr hc hl hb s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv c hc)
        (by norm_num)) (by positivity))
  rw [← mul_sum]
  have hr' : 0 < R := by linarith
  apply (mul_le_mul_of_nonneg_left (box_gcd_sum hr' (Int.natAbs_pos.mpr hl.ne'))
    (by positivity : 0 ≤ 3*D)).trans
  linarith only [show 0 ≤ D*l.natAbs.divisors.card*R by positivity]

end FactorRow
end MaynardReduction
