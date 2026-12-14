import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionCRT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter MeasureTheory

-- The original smooth cutoff vanishes off the interval [3/4,9/4].
noncomputable def packetHat (ξ : ℝ) : ℂ :=
  ∫ z in (0:ℝ)..3, (bump z:ℂ) * circle (-ξ*z)

theorem circle_norm (x : ℝ) : ‖circle x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem packetHat_norm (ξ : ℝ) : ‖packetHat ξ‖ ≤ 3 := by
  unfold packetHat
  apply le_trans (b := (1:ℝ)*|3-0|)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z _
    rw [norm_mul,circle_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (bump_bounds z).1]
    exact (bump_bounds z).2
  norm_num

theorem circle_diff_bound (x y : ℝ) : ‖circle x - circle y‖ ≤ 4*Real.pi*|x-y| := by
  have he : circle x - circle y = (circle (x-y)-1)*circle y := by
    rw [sub_mul,one_mul,circle_mul,sub_add_cancel]
  rw [he,norm_mul,circle_norm,mul_one]
  exact circle_error _

theorem packetHat_variation (x y : ℝ) :
    ‖packetHat x - packetHat y‖ ≤ 36*Real.pi*|x-y| := by
  have hc (ξ : ℝ) :
      IntervalIntegrable (fun z : ℝ => (bump z:ℂ) * circle (-ξ*z)) volume 0 3 := by
    have hb := bump_smooth.continuous
    apply Continuous.intervalIntegrable
    unfold circle
    fun_prop
  unfold packetHat
  rw [← intervalIntegral.integral_sub (hc x) (hc y)]
  apply le_trans (b := 12*Real.pi*|x-y| * |3-0|)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 3)] at hz
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds z).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (bump_bounds z).2).trans
    apply (circle_diff_bound _ _).trans
    rw [show -x*z - -y*z = -(x-y)*z by ring,abs_mul,abs_neg,abs_of_pos hz.1]
    linarith only [mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ 4*Real.pi*|x-y|)]
  rw [sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact le_of_eq (by ring)

-- The Fourier parameter is the only place where the row and outer
-- variables meet.  Abel summation on the product y alone is sufficient.
namespace SmallRow

abbrev Coupling := ℕ → ℤ → SmallRow → ℂ

noncomputable def coupledD2 (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (W : Coupling) (v : ℤ → ℤ × ℤ → ℂ) : ℂ := by
  classical
  exact ∑ q ∈ I, ∑ z ∈ L q, ∑ p ∈ P,
    if rawGate d q (z.1*z.2) p then
      v q z * W (z.1*z.2).natAbs q p / ((((z.1*z.2:ℤ):ℝ):ℂ) * (((r p*q:ℤ):ℝ):ℂ)) *
        crtAtom a d q (z.1*z.2) p
    else 0

noncomputable def outerCut (v : ℤ → ℤ × ℤ → ℂ) (j : ℕ) (q : ℤ) (z : ℤ × ℤ) :=
  if (z.1*z.2).natAbs ≤ j then v q z else 0

noncomputable def rowStep (T : ℝ) (W : Coupling) (j : ℕ) (q : ℤ) (p : SmallRow) :=
  if T ≤ (j:ℝ) then W (j+1) q p - W j q p else 0

theorem rowStep_telescope {J : ℕ} {T : ℝ} {z : ℤ × ℤ}
    (hl : T ≤ ((z.1*z.2).natAbs:ℝ)) (hu : (z.1*z.2).natAbs ≤ J)
    (q : ℤ) (p : SmallRow) (v : ℤ → ℤ × ℤ → ℂ) (W : Coupling) :
    ∑ j ∈ range J, outerCut v j q z * rowStep T W j q p =
      v q z * (W J q p - W (z.1*z.2).natAbs q p) := by
  have hf : ((range J).filter fun j => (z.1*z.2).natAbs ≤ j) =
      Ico (z.1*z.2).natAbs J := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  simp only [outerCut,ite_mul,zero_mul,← sum_filter,hf]
  rw [← mul_sum]
  congr 1
  rw [← sum_Ico_sub (fun i => W i q p) hu]
  apply sum_congr rfl
  intro j hj
  simp only [rowStep,hl.trans (Nat.cast_le.mpr (mem_Ico.mp hj).1),ite_true]

theorem coupledD2_split {J : ℕ} {T : ℝ} {I : Finset ℤ} {L : Factors}
    (hL : ∀ q ∈ I, ∀ z ∈ L q, T ≤ ((z.1*z.2).natAbs:ℝ) ∧ (z.1*z.2).natAbs ≤ J)
    (a d : ℤ) (P : Finset SmallRow) (W : Coupling) (v : ℤ → ℤ × ℤ → ℂ) :
    coupledD2 a d P I L W v =
      crtD2 a d P I L (W J) v -
        ∑ j ∈ range J, crtD2 a d P I L (rowStep T W j) (outerCut v j) := by
  classical
  unfold coupledD2 crtD2
  rw [sum_comm (s := range J) (t := I),← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm (s := range J) (t := L q),← sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm (s := range J) (t := P),← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hg : rawGate d q (z.1*z.2) p
  · simp only [hg,ite_true]
    rw [← sum_mul,← sum_div,rowStep_telescope (hL q hq z hz).1 (hL q hq z hz).2]
    ring
  simp [hg]

theorem crtD2_weight {a d : ℤ} {P : Finset SmallRow} {I : Finset ℤ} {L : Factors}
    {B : ℝ} (hc : ∀ {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) → ‖crtD2 a d P I L w v‖ ≤ B)
    {Y : ℝ} (hy : 0 < Y) {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ}
    (hv : ∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1)
    (hw : ∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ Y) :
    ‖crtD2 a d P I L w v‖ ≤ B*Y := by
  classical
  let W := fun q p => w q p / (Y:ℂ)
  have hW : ∀ q ∈ I, ∀ p ∈ P, ‖W q p‖ ≤ 1 := by
    intro q h p h'
    unfold W
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    exact (div_le_one hy).mpr (hw q h p h')
  have he : crtD2 a d P I L W v = crtD2 a d P I L w v / (Y:ℂ) := by
    simp only [crtD2,sum_div]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro p _
    simp only [W]
    split <;> ring
  have hh := hc hv hW
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] at hh
  exact (div_le_iff₀ hy).mp hh

theorem coupledD2_le {a d : ℤ} {P : Finset SmallRow} {I : Finset ℤ} {L : Factors}
    {J : ℕ} {T X B : ℝ} {W : Coupling} {v : ℤ → ℤ × ℤ → ℂ}
    (ht : 0 < T) (hx : 0 < X) (hb : 0 ≤ B) (hj : (J:ℝ) ≤ 4*T)
    (hc : ∀ {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) → ‖crtD2 a d P I L w v‖ ≤ B)
    (hL : ∀ q ∈ I, ∀ z ∈ L q, T ≤ ((z.1*z.2).natAbs:ℝ) ∧ (z.1*z.2).natAbs ≤ J)
    (hv : ∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1)
    (hW : ∀ q ∈ I, ∀ p ∈ P, ‖W J q p‖ ≤ 3)
    (hstep : ∀ j : ℕ, T ≤ (j:ℝ) → ∀ q ∈ I, ∀ p ∈ P, ‖W (j+1) q p - W j q p‖ ≤ X/T) :
    ‖coupledD2 a d P I L W v‖ ≤ B*(3+4*X) := by
  rw [coupledD2_split hL]
  apply (norm_sub_le _ _).trans
  apply le_trans (b := B*3 + ∑ _j ∈ range J, B*(X/T))
  · refine add_le_add (crtD2_weight hc (by norm_num) hv hW) ((norm_sum_le _ _).trans ?_)
    apply sum_le_sum
    intro j _
    apply crtD2_weight hc (div_pos hx ht)
    · intro q hq z hz
      unfold outerCut
      split
      · exact hv q hq z hz
      simp
    intro q hq p hp
    unfold rowStep
    split
    · rename_i hj'
      exact hstep j hj' q hq p hp
    rw [norm_zero]
    positivity
  rw [sum_const,nsmul_eq_mul,card_range]
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ B*(X/T)))).trans
  exact le_of_eq (by field_simp)

noncomputable def packetWeight (M : ℝ) (d : ℤ) (w : ℤ → SmallRow → ℂ) : Coupling :=
  fun j q p => w q p * packetHat (((h p:ℝ)*M / ((d:ℝ)*((r p*q:ℤ):ℝ))) / j)

theorem reciprocal_step {T X θ : ℝ} {j : ℕ} (ht : 0 < T) (hx : 0 < X)
    (hj : T ≤ (j:ℝ)) (hθ : |θ| ≤ T*X) :
    |θ/((j+1:ℕ):ℝ)-θ/j| ≤ X/T := by
  have hj₀ := ht.trans_le hj
  push_cast
  rw [show θ/((j:ℝ)+1)-θ/j = -θ/((j:ℝ)*(j+1)) by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < (j:ℝ)*(j+1))]
  apply le_trans (b := T*X/(T*T))
  · exact div_le_div₀ (by positivity) hθ (by positivity)
      (mul_le_mul hj (by linarith) ht.le hj₀.le)
  exact le_of_eq (by field_simp)

-- The natural scale is HM/(QR)^2; no hypothesis of separated Fourier weights is used.
theorem weighted_packet_le {a d : ℤ} {P : Finset SmallRow} {I : Finset ℤ} {L : Factors}
    {M Q R N H X B : ℝ} {w : ℤ → SmallRow → ℂ} {v : ℤ → ℤ × ℤ → ℂ}
    (hd : 1 ≤ d) (hm : 0 ≤ M) (hq : 0 < Q) (hr : 0 < R)
    (hx : 0 < X) (hb : 0 ≤ B) (hh : H*M ≤ (Q*R)^2*X)
    (hp : ∀ p ∈ P, Valid p N R H)
    (hl : ∀ p ∈ P, N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ))
    (hi : ∀ q ∈ I, central Q q)
    (hL : ∀ q ∈ I, ∀ z ∈ L q, central Q z.1 ∧ central R z.2)
    (hv : ∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1)
    (hw : ∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1)
    (hc : ∀ {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) → ‖crtD2 a d P I L w v‖ ≤ B) :
    ‖coupledD2 a d P I L (packetWeight M d w) v‖ ≤ B*(3+4*(36*Real.pi*X)) := by
  have ht := mul_pos hq hr
  have hs : ∀ q ∈ I, ∀ z ∈ L q, Q*R ≤ ((z.1*z.2).natAbs:ℝ) ∧
      (z.1*z.2).natAbs ≤ ⌊4*(Q*R)⌋₊ := by
    intro q hq' z hz
    obtain ⟨⟨hb₁,hb₂⟩,hc₁,hc₂⟩ := hL q hq' z hz
    have hp₁ := hq.trans_le hb₁
    have hp₂ := hr.trans_le hc₁
    have hh' : ((z.1*z.2).natAbs:ℝ) = (z.1:ℝ)*z.2 := by
      rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,abs_of_pos (mul_pos hp₁ hp₂)]
    refine ⟨by rw [hh']; exact mul_le_mul hb₁ hc₁ hr.le hp₁.le, Nat.le_floor ?_⟩
    rw [hh']
    exact (mul_le_mul hb₂ hc₂ hp₂.le (by positivity)).trans (le_of_eq (by ring))
  apply coupledD2_le ht (by positivity : 0 < 36*Real.pi*X) hb (Nat.floor_le (by positivity))
    hc hs hv
  · intro q hq' p hp'
    rw [packetWeight,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw q hq' p hp')).trans (packetHat_norm _)
  intro j hj q hq' p hp'
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : Q*R ≤ (d:ℝ)*((r p*q:ℤ):ℝ) := by
    rw [Int.cast_mul]
    calc
      _ = 1*((R:ℝ)*Q) := by ring
      _ ≤ _ := mul_le_mul hd' (mul_le_mul (hl p hp').2.2 (hi q hq').1 hq.le
        (hr.trans_le (hl p hp').2.2).le) (by positivity) (by linarith)
  have hθ : |(h p:ℝ)*M/((d:ℝ)*((r p*q:ℤ):ℝ))| ≤ Q*R*X := by
    have hden := ht.trans_le hm'
    rw [abs_div,abs_mul,abs_of_nonneg hm,abs_of_pos hden,div_le_iff₀ hden]
    have hh' : |(h p:ℝ)| ≤ H := by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using (hp p hp').bh
    apply (mul_le_mul_of_nonneg_right hh' hm).trans
    apply hh.trans
    linarith only [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ Q*R*X)]
  simp only [packetWeight]
  rw [← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw q hq' p hp')).trans
  apply (packetHat_variation _ _).trans
  rw [mul_div_assoc (36*Real.pi) X (Q*R)]
  exact mul_le_mul_of_nonneg_left (reciprocal_step ht hx hj hθ) (by positivity)

theorem packetD2_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {d : ℤ} {M Q N R H D : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ d → 1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ M → M*N ≤ 8*x → 0 ≤ D → D ≤ x^(t/8) → H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 →
      (∀ p ∈ P, Valid p N R H) →
      (∀ p ∈ P, N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ)) →
      (∀ q ∈ I, central Q q) →
      (∀ q ∈ I, ∀ z ∈ L q, central Q z.1 ∧ central R z.2) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      ‖coupledD2 a d P I L (packetWeight M d w) v‖ ≤ A*N^2/x^(t/2) := by
  obtain ⟨A,hA,h⟩ := crtD2_bound ht ht' ha
  refine ⟨A*(3+144*Real.pi),by positivity,?_⟩
  filter_upwards [h,cutoff_absorb ht,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < t/4)).eventually (eventually_ge_atTop 8)]
    with x he hcut hx h₈
  intro d M Q N R H D P I L v w hd hq hn hr hh hq' hn' hr' hm hm' hD hD' hH hp hl hi hL hv hw
    h₁ h₂
  have hx₀ : 0 < x := by linarith
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hcut' := hcut hD hD' hn₀.le hH
  have hmH : H*M ≤ (Q*R)^2*x^(t/2) := by
    apply le_of_mul_le_mul_right _ hn₀
    calc
      _ = H*(M*N) := by ring
      _ ≤ H*(8*x) := mul_le_mul_of_nonneg_left hm' hh
      _ = H*x*8 := by ring
      _ ≤ Q^2*R^2*N*(x^(t/8))^2*x^(t/4) := mul_le_mul hcut' h₈ (by norm_num) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx₀.le,mul_assoc (Q^2*R^2*N),← Real.rpow_add hx₀]
        push_cast
        rw [show t/8*2+t/4 = t/2 by ring]
        ring
  have hc : ∀ {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) → ‖crtD2 a d P I L w v‖ ≤ A*N^2/x^t := by
    intro v' w' hv' hw'
    exact he hd hq hn hr hh hq' hn' hr' hD hD' hH hp hl hi hL hv' hw' h₁ h₂
  apply (weighted_packet_le hd hm hq₀ hr₀ (by positivity) (by positivity) hmH hp hl hi hL hv hw hc).trans
  have hx' := Real.one_le_rpow hx (by positivity : 0 ≤ t/2)
  have heq : x^t = (x^(t/2))^2 := by
    rw [← Real.rpow_mul_natCast hx₀.le]
    push_cast
    ring_nf
  rw [heq]
  apply le_trans (b := A*N^2/(x^(t/2))^2 * ((3+144*Real.pi)*x^(t/2)))
  · exact mul_le_mul_of_nonneg_left (by linarith only [hx']) (by positivity)
  exact le_of_eq (by field_simp)

end SmallRow

end FactorRow
end MaynardReduction
