import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BumpDifference

namespace MaynardReduction
namespace FactorRow
open Finset Real

noncomputable def pad (R : ℝ) (n : ℕ) : Finset ℤ :=
  Icc (⌈3*R/4⌉ - (n:ℤ)) ⌊9*R/4⌋

theorem pad_size {R : ℝ} (hr : 2 ≤ R) (n : ℕ) :
    ((pad R n).card : ℝ) ≤ 2*R+n := by
  have hh : (pad R n).card ≤ (smoothBox R).card+n := by
    rw [pad,smoothBox,Int.card_Icc,Int.card_Icc]
    omega
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_add]
  exact add_le_add_left (box_card hr) _

theorem pad_shift (R : ℝ) (n : ℕ) (g : ℤ → ℂ)
    (hg : ∀ d, g d ≠ 0 → d ∈ pad R n) :
    (∑ d ∈ pad R (n+1), g (d+1)) = ∑ d ∈ pad R n, g d := by
  rw [← sum_image (f := g) (g := fun d : ℤ => d+1) (by
    intro x _ y _ h
    exact add_right_cancel h)]
  symm
  apply sum_subset
  · intro d hd
    refine mem_image.mpr ⟨d-1,?_,by omega⟩
    simp only [pad,mem_Icc] at hd ⊢
    omega
  exact fun d _ hn => by_contra fun he => hn (hg d he)

variable {m : ℕ} [NeZero m]

noncomputable def mode (k : ZMod m) (d : ℤ) := ZMod.stdAddChar (k*(d:ZMod m))
noncomputable def chord (k : ZMod m) := ZMod.stdAddChar (-k)-1

noncomputable def diffWave (R : ℝ) (n : ℕ) (k : ZMod m) (d : ℤ) :=
  (diffStep (1/R) bump n (d/R) : ℂ) * mode k d

theorem diff_rec {R : ℝ} (hr : 0 < R) (n : ℕ) (k : ZMod m) :
    (∑ d ∈ pad R (n+1), diffWave R (n+1) k d) =
      chord k * ∑ d ∈ pad R n, diffWave R n k d := by
  have hmem : ∀ d, diffWave R n k d ≠ 0 → d ∈ pad R n := by
    intro d h
    apply mem_Icc.mpr
    apply diff_support hr
    exact fun he => h (by rw [diffWave,he,Complex.ofReal_zero,zero_mul])
  have hi : pad R n ⊆ pad R (n+1) := by
    intro d hd
    simp only [pad,mem_Icc] at hd ⊢
    omega
  have he : (∑ d ∈ pad R n, diffWave R n k d) =
      ∑ d ∈ pad R (n+1), diffWave R n k d :=
    sum_subset hi (fun d _ hn => by_contra fun hh => hn (hmem d hh))
  rw [chord,sub_mul,one_mul]
  nth_rw 1 [← pad_shift R n _ hmem]
  rw [he,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have hm : ZMod.stdAddChar (-k)*mode k (d+1) = mode k d := by
    rw [mode,mode,← AddChar.map_add_eq_mul]
    push_cast
    congr 1
    ring
  simp only [diffWave,diffStep,Int.cast_add,Int.cast_one,add_div,Complex.ofReal_sub]
  rw [mul_left_comm,hm,sub_mul]

theorem iterated_wave {R : ℝ} (hr : 0 < R) (n : ℕ) (k : ZMod m) :
    chord k ^ n * fourierWeight (smoothBox R) (fun d => (bump (d/R) : ℂ)) k =
      ∑ d ∈ pad R n, diffWave R n k d := by
  induction n with
  | zero => simp [pad,smoothBox,fourierWeight,diffWave,diffStep,mode]
  | succ n ih => rw [pow_succ',mul_assoc,ih,diff_rec hr]

omit [NeZero m] in
theorem smooth_decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ c : ℤ, ∀ {M : ℕ} [NeZero M] (k : ZMod M),
      (R*‖chord k‖)^n * ‖fourierWeight (smoothBox R) (fun d => smoothG R c d) k‖ ≤
        C*R := by
  obtain ⟨B,hB,h⟩ := step_bound n bump_smooth bump_compact
  refine ⟨(2+n)*B,by positivity,?_⟩
  intro R hr c M inst k
  have hr' : 0 < R := by linarith
  let W := fourierWeight (smoothBox R) (fun d => (bump (d/R) : ℂ)) k
  have he : fourierWeight (smoothBox R) (fun d => smoothG R c d) k =
      (bump (c/R) : ℂ) * W := by
    simp only [fourierWeight,smoothG,smoothPair,Complex.ofReal_mul,W,mul_sum,mul_assoc]
  have hw : ‖(bump (c/R) : ℂ) * W‖ ≤ ‖W‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bump_bounds _).2
  rw [he]
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
  rw [mul_pow,mul_assoc,← norm_pow,← norm_mul]
  unfold W
  rw [iterated_wave hr']
  have hnorm : ‖∑ d ∈ pad R n, diffWave R n k d‖ ≤ (2*R+n)*(B*(1/R)^n) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _d ∈ pad R n, B*(1/R)^n := by
        apply sum_le_sum
        intro d _
        have hm : ‖mode k d‖ = 1 := by simp [mode,ZMod.stdAddChar_apply]
        rw [diffWave,norm_mul,hm,mul_one,Complex.norm_real,Real.norm_eq_abs]
        exact h _ (by positivity) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (pad_size hr n) (by positivity)
  apply (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ R^n)).trans
  calc
    _ = (2*R+n)*B := by rw [div_pow,one_pow]; field_simp
    _ ≤ (2+n)*B*R := by
      rw [mul_right_comm (2+(n:ℝ))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]) hB.le

end FactorRow
end MaynardReduction
