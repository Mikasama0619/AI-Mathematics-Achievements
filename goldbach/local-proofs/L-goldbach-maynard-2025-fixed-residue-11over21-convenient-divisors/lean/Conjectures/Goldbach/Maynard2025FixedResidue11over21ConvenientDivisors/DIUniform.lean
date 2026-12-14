import Mathlib
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DIScale
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DIReindex

/-
Adapted from PropFouvryDI.lean in CGandGameEngineLearner/goldbach-proofs,
revision d7456e0cedc64d3de1690f6d357eaca6a83f329f, Apache-2.0.
Only the variable-loss, unrestricted-frequency DI argument is backported.
The private divisor estimate replaces the public dispersion preparation
dependency; namespace isolated for the pinned checkout.
The physical cells and frequency window are adapted from
RedTeamSplitSwitchUpper/Spectral.lean at the pinned revision
6644c37e589a61f9f02f5b3a68c7b102b5db9c16, Apache-2.0.
They now identify cells directly with the private integral kernel.
-/

section PartSpectralCore

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff

namespace MaynardReduction.FouvryCells
open MaynardReduction.FactorRow
noncomputable section

def diSign (negative : Bool) (k:ℕ) : ℤ := if negative then -(k:ℤ) else k

def spectralWeight (N:ℝ) (n:ℕ) : ℝ := phi order ((n:ℝ)/N)

theorem spectralWeight_bounds (N:ℝ) (n:ℕ) :
    0 ≤ spectralWeight N n ∧ spectralWeight N n ≤ 1 := phi_bounds _ _

theorem spectralWeight_full {N : ℝ} (hN : 0 < N) (n:ℕ)
    (hn : N ≤ n) (hn' : (n:ℝ) ≤ 2*N) : spectralWeight N n = 1 := by
  apply phi_eq_one
  exact ⟨(le_div_iff₀ hN).mpr (by linarith), (div_le_iff₀ hN).mpr (by linarith)⟩

theorem integralReciprocal {q : ℕ} [NeZero q] (a:ℕ) (w:ℤ) :
    Kloosterman.reciprocalPhase q w (a : ZMod q) =
      if a.Coprime q then diNaturalPhase a q w else 0 := by
  unfold Kloosterman.reciprocalPhase
  simp only [ZMod.isUnit_iff_coprime]
  split
  · unfold diNaturalPhase diNaturalInv
    rw [dite_eq_right (NeZero.ne q), ← DIPoisson.fourier_residue, fourier_coe_apply]
    push_cast
    congr 1
    ring
  · rfl

theorem spectralWeight_tsum {N : ℝ} (hN : 0 < N) (F : ℤ → ℂ) :
    (∑' n : ℤ, F n*schwartzPhi order ((n:ℝ)/N)) =
      ∑ k ∈ Icc 1 ⌈5*N⌉₊, F k*spectralWeight N k := by
  let S := Icc 1 ⌈5*N⌉₊
  rw [tsum_eq_sum (s := S.image Int.ofNat)]
  · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)]
    apply sum_congr rfl
    intro k hk
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, schwartzPhi_apply, spectralWeight]
  · intro n hn
    rw [schwartzPhi_apply]
    have hz : phi order ((n:ℝ)/N) = 0 := by
      by_cases h : n ≤ 0
      · apply phi_eq_zero_left
        exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hN.le).trans (by norm_num)
      · apply phi_eq_zero_right
        apply (le_div_iff₀ hN).mpr
        have hnk : ⌈5*N⌉₊ < n.toNat := by
          by_contra! hk
          exact hn (mem_image.mpr ⟨n.toNat, mem_Icc.mpr ⟨by omega, hk⟩, Int.toNat_of_nonneg (by omega)⟩)
        have hn' : (⌈5*N⌉₊:ℤ) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hn')
    rw [hz, Complex.ofReal_zero, mul_zero]

theorem sumPNats {E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ s.subtype (0 < ·), F n) = ∑ n ∈ s, G n := by
  refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ ?_
  · intro n hn
    exact (mem_subtype.mp hn)
  · intro n hn m hm eq
    exact Subtype.ext eq
  · intro n hn
    exact ⟨⟨n, h n hn⟩, mem_subtype.mpr hn, rfl⟩
  · intro n _
    exact hFG n

end
end MaynardReduction.FouvryCells

end PartSpectralCore

section PartSpectralKernel

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment

namespace MaynardReduction.FouvryCells
open MaynardReduction.FactorRow
noncomputable section

lemma integralReciprocal_cell (c v : ℕ+) (u:ℕ) (w:ℤ) (k:ℕ) :
    typeISecondNativeKernel c v u w k =
      if (k*u).Coprime (c.val*v.val) then diNaturalPhase (k*u) (c.val*v.val) w else 0 := by
  have eq : c.val*v.val = DIPoisson.cellModulus v c := Nat.mul_comm _ _
  rw [eq]
  unfold typeISecondNativeKernel
  rw [← integralReciprocal, Nat.cast_mul, Int.cast_natCast, mul_comm]

theorem spectral_cell {N : ℝ} (hN : 0 < N) (u v : ℕ+) (w:ℤ) :
    (∑ c ∈ typeISecondCompactPNats N, schwartzPhi order ((c:ℝ)/N) *
      ∑' k : ℤ, typeISecondNativeKernel c v u w k*schwartzPhi order ((k:ℝ)/N)) =
    diNaturalKernel (spectralWeight N) N u v w := by
  unfold diNaturalKernel typeISecondCompactPNats
  refine sumPNats _ (fun n hn => (mem_Icc.mp hn).1) _ _ ?_
  intro c
  rw [spectralWeight_tsum hN, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integralReciprocal_cell, schwartzPhi_apply]
  change ((spectralWeight N c:ℂ)*_) = _
  split <;> ring

theorem sumDiWindow {E : Type*} [AddCommMonoid E] (U:ℝ) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ typeISecondWindowPNats U, F n) = ∑ n ∈ diNaturalWindow U, G n :=
  sumPNats (DIMellin.frequencyWindow U) (fun _ hn => DIMellin.frequencyWindow_pos hn) F G hFG

theorem spectral_block {N : ℝ} (hN : 0 < N) (U V W:ℝ) (negative : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) N N
      (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats N) (fun u v w => B u v w) =
    ∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
      B u v (diSign negative k)*diNaturalKernel (spectralWeight N) N u v (diSign negative k) := by
  unfold sharedShortPhysicalBlock
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  rw [sharedShortSignedWindow_sum]
  apply sum_congr rfl
  intro k _
  rw [spectral_cell hN]
  rfl

theorem spectral_mass (U V W:ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negative W) (fun u v w => B u v w) =
    ∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W, ‖B u v (diSign negative k)‖^2 := by
  unfold DITail.coefficientMass
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  exact sharedShortSignedWindow_sum negative W (fun w => ‖B u v w‖^2)

end
end MaynardReduction.FouvryCells

end PartSpectralKernel

namespace MaynardReduction.FouvryCells
open Finset Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

theorem window_bound {x N V : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (j:ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N N) + 1)) :
    secondHWindowScale j ≤ 15*x^spectralLoss*V := by
  let Y := completionHeight spectralLoss x V N N
  have hY : 1 ≤ Y :=
    (by norm_num : (1:ℝ) ≤ 2).trans (completionHeight_ge_two hx (by norm_num [spectralLoss]))
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j:ℝ) ≤ 3*Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10*x^spectralLoss*V := by
    dsimp [Y, completionHeight]
    rw [mul_div_cancel_right₀ V (by positivity : N ≠ 0), max_eq_right hV]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

end MaynardReduction.FouvryCells

namespace MaynardReduction.FouvryDI

section PropFouvryDI

open scoped ComplexConjugate Topology SchwartzMap FourierTransform
open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open DIBilinear DIAverage DIMellin

private lemma one_add_log_le_rpow {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    1 + Real.log t ≤ (1 + 1/a)*t^a := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog : Real.log t ≤ t^a/a := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos a)
    rw [Real.log_rpow ht_pos] at h0
    rw [le_div_iff₀ ha]
    linarith only [h0]
  have h1 : (1:ℝ) ≤ t^a := Real.one_le_rpow ht ha.le
  calc 1 + Real.log t ≤ t^a + t^a/a := add_le_add h1 hlog
    _ = (1 + 1/a)*t^a := by ring

private lemma divisorMaximum_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
      ((IntervalMean.divisorMaximum K:ℕ):ℝ) ≤ C*(K:ℝ)^η := by
  obtain ⟨C₀, hC₀, hτ⟩ := FactorRow.divisor_bound η hη
  refine ⟨max 1 C₀, le_max_left _ _, fun K hK => ?_⟩
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  obtain ⟨n, hn_mem, hn_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 K) hne (fun m => m.divisors.card)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
  have hnK : (n:ℝ) ≤ (K:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_mem).2
  change ((Finset.sup (Finset.Icc 1 K) (fun m => m.divisors.card):ℕ):ℝ) ≤ _
  rw [hn_eq]
  have h1 : (n.divisors.card:ℝ) ≤ C₀*(n:ℝ)^η := by
    exact hτ n hn1
  have h2 : C₀*(n:ℝ)^η ≤ max 1 C₀*(K:ℝ)^η :=
    mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (Nat.cast_nonneg n) hnK hη.le)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  exact h1.trans h2

set_option maxHeartbeats 2600000 in
private lemma norm_sourceGeometry_initial_gen {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_g : ℝ, 1 ≤ C_g ∧
      ∀ {L P Y : ℝ} (_hL : 1 ≤ L) (_hP : 1 ≤ P) (hY : 1 ≤ Y),
        ∀ {I : Finset ℤ}, IntervalMean.IsInterval I → IntervalMean.InWindow I P →
          (hn : ∀ n ∈ I, 0 < n) →
            ‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
              C_g*(2*L*P*Y)^(δ/10)*P*(P + Y) := by
  obtain ⟨C_τ, hCτ1, hτ⟩ := divisorMaximum_le_rpow (η := δ/60) (by positivity)
  set K_fac : ℝ := (10:ℝ)^15*4*C_τ^2*(5:ℝ)^(δ/60) *
    (1 + 40/δ)^2*(2*(10:ℝ)^6)*((10:ℝ)^6)^(δ/10)
  refine ⟨max 1 K_fac, le_max_left _ _, ?_⟩
  intro L P Y hL hP hY I hI hIP hn
  obtain ⟨A, B, rfl⟩ := hI
  by_cases hab : A ≤ B
  · let M := (Finset.Icc A B).card
    let K := IntervalMean.initialModulus P Y
    have hK_pos : 0 < K := by
      dsimp only [K]; unfold IntervalMean.initialModulus
      exact Nat.ceil_pos.mpr (by positivity)
    have hK1 : 1 ≤ K := hK_pos
    have hK_ge : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK1
    have hPY_ge1 : 1 ≤ P*Y := one_le_mul_of_one_le_of_one_le hP hY
    have hK_le : (K:ℝ) ≤ 2*(10:ℝ)^6*(P*Y) := by
      have h1 : (K:ℝ) < (10:ℝ)^6*(P*Y) + 1 := by
        have h0 := Nat.ceil_lt_add_one (a := (10:ℝ)^6*(P*Y)) (by positivity)
        have hkeq : (K:ℝ) = ((⌈(10:ℝ)^6*(P*Y)⌉₊:ℕ):ℝ) := by
          unfold K IntervalMean.initialModulus; congr 2; norm_num
        rwa [hkeq]
      linarith only [h1, hPY_ge1]
    have hbox := IntervalMean.Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
    have hm := IntervalMean.complete_smooth_rectangle_mean (zero_lt_one.trans_le hY)
      hK_pos hbox.1 hbox.1 M M hbox.2 hbox.2
    have hg := IntervalMean.norm_sourceGeometry_le_product_divisors
      (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP) hY (Finset.Icc A B) hn hIP
    simp only [IntervalMean.physicalRectangle_Icc_eq_smoothRectangle] at hg
    have hstart : ‖IntervalMean.sourceGeometry hY L (Finset.Icc A B) (fun _ => 1)
        (fun n hnI => (hn n hnI).ne')‖ ≤
        (10:ℝ)^(15:ℕ)*(4*(IntervalMean.divisorMaximum K:ℝ) *
          (IntervalMean.divisorMaximum (5*K^2):ℝ) *
          ((M:ℝ)*M + K)*(1 + Real.log K)^2) :=
      (hg.trans hm).trans (mul_le_mul_of_nonneg_left (IntervalMean.rectangleBudget_bound hK_pos M M) (by positivity))
    have hM_le : (M:ℝ) ≤ 2*P := IntervalMean.interval_card_le hP ⟨A, B, rfl⟩ hIP
    have hd1 : (IntervalMean.divisorMaximum K:ℝ) ≤ C_τ*(K:ℝ)^(δ/60) := hτ K hK1
    have h5K2_pos : 1 ≤ 5*K^2 := by nlinarith only [hK1]
    have hd2 : (IntervalMean.divisorMaximum (5*K^2):ℝ) ≤
        C_τ*(5:ℝ)^(δ/60)*(K:ℝ)^(δ/30) := by
      have h0 := hτ (5*K^2) h5K2_pos
      refine h0.trans_eq ?_
      push_cast
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (K:ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg K)]
      have he : ((2:ℕ):ℝ)*(δ/60) = δ/30 := by push_cast; ring
      rw [he]; ring
    have hlogK : (1 + Real.log K)^2 ≤ (1 + 40/δ)^2*(K:ℝ)^(δ/20) := by
      have h0 := one_add_log_le_rpow (a := δ/40) (by positivity) hK_ge
      have h1 : (1 + 1/(δ/40)) = 1 + 40/δ := by field_simp [hδ.ne']
      rw [h1] at h0
      have h2 := pow_le_pow_left₀ (by linarith only [Real.log_nonneg hK_ge]) h0 2
      refine h2.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((K:ℝ)^(δ/40)) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
      have he : (δ/40)*((2:ℕ):ℝ) = δ/20 := by push_cast; ring
      rw [he]
    have hMK : (M:ℝ)*M + K ≤ 2*(10:ℝ)^6*P*(P + Y) := by
      have hM2 : (M:ℝ)*M ≤ 4*P^2 := by
        have := mul_le_mul hM_le hM_le (Nat.cast_nonneg M) (by positivity)
        linarith only [this, show 2*P*(2*P) = 4*P^2 by ring]
      nlinarith only [hM2, hK_le, hP, hY]
    have hK_prod : (K:ℝ)^(δ/60)*(K:ℝ)^(δ/30)*(K:ℝ)^(δ/20) = (K:ℝ)^(δ/10) := by
      rw [← Real.rpow_add (by linarith only [hK_ge]), ← Real.rpow_add (by linarith only [hK_ge])]
      congr 1; ring
    have hK_pow : (K:ℝ)^(δ/10) ≤ ((10:ℝ)^6)^(δ/10)*(2*L*P*Y)^(δ/10) := by
      have hle : (K:ℝ) ≤ (10:ℝ)^6*(2*L*P*Y) := by
        have hLPY : P*Y ≤ L*(P*Y) := le_mul_of_one_le_left (by positivity) hL
        linarith only [hK_le, hLPY]
      refine (Real.rpow_le_rpow (Nat.cast_nonneg K) hle (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity)]
    have hprod_d : (IntervalMean.divisorMaximum K:ℝ)*(IntervalMean.divisorMaximum (5*K^2):ℝ) ≤
        C_τ^2*(5:ℝ)^(δ/60)*((K:ℝ)^(δ/60)*(K:ℝ)^(δ/30)) := by
      exact (mul_le_mul hd1 hd2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hstep1 : (IntervalMean.divisorMaximum K:ℝ)*(IntervalMean.divisorMaximum (5*K^2):ℝ) *
          ((M:ℝ)*M + K)*(1 + Real.log K)^2 ≤
        C_τ^2*(5:ℝ)^(δ/60)*(1 + 40/δ)^2*(2*(10:ℝ)^6) *
          ((K:ℝ)^(δ/60)*(K:ℝ)^(δ/30)*(K:ℝ)^(δ/20))*P*(P + Y) := by
      have h1 := mul_le_mul hprod_d hMK (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hlogK (sq_nonneg _) (by positivity)
      exact h2.trans_eq (by ring)
    rw [hK_prod] at hstep1
    have hstep1' : 4*(IntervalMean.divisorMaximum K:ℝ)*(IntervalMean.divisorMaximum (5*K^2):ℝ) *
          ((M:ℝ)*M + K)*(1 + Real.log K)^2 ≤
        4*(C_τ^2*(5:ℝ)^(δ/60)*(1 + 40/δ)^2 *
          (2*(10:ℝ)^6)*(K:ℝ)^(δ/10)*P*(P + Y)) := by
      have h4 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0:ℝ) ≤ 4)
      linarith only [h4]
    have hstep2 := hstart.trans (mul_le_mul_of_nonneg_left hstep1' (by positivity))
    have hstep3 : (10:ℝ)^(15:ℕ)*(4*(C_τ^2*(5:ℝ)^(δ/60)*(1 + 40/δ)^2 *
          (2*(10:ℝ)^6)*(K:ℝ)^(δ/10)*P*(P + Y))) ≤
        K_fac*(2*L*P*Y)^(δ/10)*P*(P + Y) := by
      have h0 := mul_le_mul_of_nonneg_left hK_pow
        (show (0:ℝ) ≤ (10:ℝ)^15*4*C_τ^2*(5:ℝ)^(δ/60) *
          (1 + 40/δ)^2*(2*(10:ℝ)^6)*P*(P + Y) by positivity)
      refine le_trans (le_of_eq ?_) (h0.trans_eq ?_)
      · ring
      · dsimp only [K_fac]; ring
    exact (hstep2.trans hstep3).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K_fac) (by positivity)) (by positivity))
      (by positivity))
  · have he : Finset.Icc A B = ∅ := Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab)
    have hz : IntervalMean.sourceGeometry hY L (Finset.Icc A B) (fun _ => 1)
        (fun n hnI => (hn n hnI).ne') = 0 := by
      unfold IntervalMean.sourceGeometry IntervalMean.physicalBilinear
      apply Finset.sum_eq_zero; intro l _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro c _
      exact False.elim (Finset.notMem_empty c.val (he ▸ c.property))
    rw [hz, norm_zero]; positivity

set_option maxHeartbeats 2600000 in
private lemma interval_initial_bound_gen {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_init : ℝ, 1 ≤ C_init ∧
      ∀ {L P Y : ℝ}, 1 ≤ L → 1 ≤ P → (hY : 1 ≤ Y) →
        IntervalMean.intervalSup L Y P (zero_lt_one.trans_le hY) ≤
          C_init*(2*L*P*Y)^(δ/10)*P*(L + P + Y) := by
  obtain ⟨C_g, hCg1, hgeo⟩ := norm_sourceGeometry_initial_gen hδ
  set C_ord : ℝ := 32*(10:ℝ)^15*Real.exp (301*1000 + 200)*(1 + 10/δ)
  set C_init : ℝ := max 1 (C_ord + 16*C_g)
  refine ⟨C_init, le_max_left _ _, fun {L P Y} hL hP hY => ?_⟩
  apply IntervalMean.intervalSup_le L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hn : ∀ n ∈ I, 0 < n := fun n hnI => by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P := fun n hnI => by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := IntervalMean.mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hA : ExchangeBudget.coefficientMass I (fun _ => 1) ≤ 2*P :=
    IntervalMean.interval_coefficientMass_le hP hI hIP
  have hlog : 1 + Real.log (2*Y) ≤ (1 + 10/δ)*(2*L*P*Y)^(δ/10) := by
    have h0 := one_add_log_le_rpow (a := δ/10) (by positivity) (show (1:ℝ) ≤ 2*Y by linarith only [hY])
    have h1 : 1 + 1/(δ/10) = 1 + 10/δ := by field_simp [hδ.ne']
    rw [h1] at h0
    have hLP : 1 ≤ L*P := one_le_mul_of_one_le_of_one_le hL hP
    have h2Y : 2*Y ≤ 2*L*P*Y := by nlinarith only [hLP, hY]
    exact h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h2Y (by positivity)) (by positivity))
  have hord : 16*((10:ℝ)^15*Real.exp (301*1000 + 200)*(1 + Real.log (2*Y)) *
        (L + P)*ExchangeBudget.coefficientMass I (fun _ => 1)) ≤
      C_ord*(2*L*P*Y)^(δ/10)*P*(L + P + Y) := by
    have h1 : (1 + Real.log (2*Y))*(L + P)*ExchangeBudget.coefficientMass I (fun _ => 1) ≤
        ((1 + 10/δ)*(2*L*P*Y)^(δ/10))*(L + P + Y)*(2*P) := by
      refine mul_le_mul (mul_le_mul hlog (by linarith only [hY]) (by positivity) (by positivity))
        hA (ExchangeBudget.coefficientMass_nonneg I _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 16*((10:ℝ)^15*Real.exp (301*1000 + 200)) by positivity)
    refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
    · ring
    · dsimp only [C_ord]; ring
  have hm' : IntervalMean.mean L Y I (fun _ => 1) (fun n hnI => (hn n hnI).ne') ≤
      16*((10:ℝ)^15*Real.exp (301*1000 + 200)*(1 + Real.log (2*Y)) *
        (L + P)*ExchangeBudget.coefficientMass I (fun _ => 1) +
        ‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖) := by
    convert hm using 3; norm_num
  have hge := hgeo hL hP hY hI hIP hn
  have hge' : 16*‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      16*C_g*(2*L*P*Y)^(δ/10)*P*(L + P + Y) := by
    have h1 := mul_le_mul_of_nonneg_left hge (by norm_num : (0:ℝ) ≤ 16)
    have h2 : 16*(C_g*(2*L*P*Y)^(δ/10)*P*(P + Y)) ≤
        16*C_g*(2*L*P*Y)^(δ/10)*P*(L + P + Y) := by
      have h0 := mul_le_mul_of_nonneg_left (show P + Y ≤ L + P + Y by linarith only [hL])
        (show (0:ℝ) ≤ 16*C_g*(2*L*P*Y)^(δ/10)*P by positivity)
      linarith only [h0]
    exact h1.trans h2
  have htot : IntervalMean.mean L Y I (fun _ => 1) (fun n hnI => (hn n hnI).ne') ≤
      (C_ord + 16*C_g)*((2*L*P*Y)^(δ/10)*P*(L + P + Y)) := by
    rw [mul_add] at hm'
    exact hm'.trans ((add_le_add hord hge').trans_eq (by ring))
  have hle_init : C_ord + 16*C_g ≤ C_init := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_right hle_init
    (show (0:ℝ) ≤ (2*L*P*Y)^(δ/10)*P*(L + P + Y) by positivity)
  exact htot.trans (h3.trans_eq (by ring))

private noncomputable def recWtGen (δ L P:ℝ) : ℝ := L^(2 - 2*δ)/P

private noncomputable def exLvlGen (δ L:ℝ) (i : Fin 18) : ℝ := (2:ℝ)^i.val*L^(1 - 2*δ)

private lemma recWtGen_ratio_id {δ L L' P : ℝ} (hL : 0 < L) (hL' : 0 < L') (hP : 0 < P) :
    (recWtGen δ L P/recWtGen δ L' P)^((1:ℝ)/2)*L'^(1 + 4*δ) =
      L^(1 + 4*δ)*(L'/L)^(5*δ) := by
  unfold recWtGen
  have hdiv : L^(2 - 2*δ)/P/(L'^(2 - 2*δ)/P) = (L/L')^(2 - 2*δ) := by
    rw [div_div_div_cancel_right₀ hP.ne', Real.div_rpow hL.le hL'.le]
  rw [hdiv, ← Real.rpow_mul (div_nonneg hL.le hL'.le),
    show (2 - 2*δ)*((1:ℝ)/2) = 1 - δ by ring,
    Real.div_rpow hL.le hL'.le, Real.div_rpow hL'.le hL.le]
  have hL_split : L^(1 - δ) = L^(1 + 4*δ)/L^(5*δ) := by
    rw [← Real.rpow_sub hL]; congr 1; ring
  have hL'_split : L'^(1 + 4*δ)/L'^(1 - δ) = L'^(5*δ) := by
    rw [← Real.rpow_sub hL']; congr 1; ring
  calc L^(1 - δ)/L'^(1 - δ)*L'^(1 + 4*δ)
      = L^(1 - δ)*(L'^(1 + 4*δ)/L'^(1 - δ)) := by ring
    _ = (L^(1 + 4*δ)/L^(5*δ))*L'^(5*δ) := by rw [hL_split, hL'_split]
    _ = L^(1 + 4*δ)*(L'^(5*δ)/L^(5*δ)) := by ring

set_option maxHeartbeats 2600000 in
private lemma interval_preliminary_bound_gen {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1/100) :
    ∃ C_avg : ℝ, 1 ≤ C_avg ∧
      ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
        IntervalMean.intervalSup L (recWtGen δ L P) P
            (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
          C_avg*L^(1 + 4*δ)*P := by
  obtain ⟨C_init, hCi1, hinit⟩ := interval_initial_bound_gen hδ
  have hEx_pos : 0 < IntervalMean.exchangeConstant := IntervalMean.exchangeConstant_pos
  set K_con : ℝ := IntervalMean.exchangeConstant*3*(1 + 1/(5*δ^2)) *
    (2:ℝ)^(5*δ^2)*((2:ℝ)^17)^(5*δ)
  have hKcon_pos : 0 < K_con := by dsimp only [K_con]; positivity
  set L₀ : ℝ := max 2 (max ((2:ℝ)^(9/δ)) ((2*K_con)^(1/(5*δ^2))))
  have hL₀_ge2 : 2 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := by linarith only [hL₀_ge2]
  set C_small : ℝ := 2*C_init*(2*L₀^4)^(δ/10)*(3*L₀^2)
  set C_high : ℝ := 12*C_init
  set C_add : ℝ := 18*IntervalMean.exchangeConstant*(1 + 1/(4*δ))*(2:ℝ)^(4*δ)
  set C_avg : ℝ := max 1 (max C_small (max C_high C_add))
  have hCavg1 : 1 ≤ C_avg := le_max_left _ _
  have hCavg_pos : 0 < C_avg := by linarith only [hCavg1]
  refine ⟨C_avg, hCavg1, ?_⟩
  have haux : ∀ n : ℕ, ∀ (L P:ℝ), ⌈L⌉₊ = n → (hL : 1 ≤ L) → (hP : 1 ≤ P) → P ≤ L →
      IntervalMean.intervalSup L (recWtGen δ L P) P
          (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        C_avg*L^(1 + 4*δ)*P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L P hn hL hP hPL
      have hL0 : 0 < L := zero_lt_one.trans_le hL
      have hP0 : 0 < P := zero_lt_one.trans_le hP
      have hY0 : 0 < recWtGen δ L P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
      have hY1 : 1 ≤ recWtGen δ L P := by
        unfold recWtGen
        rw [one_le_div hP0]
        have h1 : L ≤ L^(2 - 2*δ) := by
          conv_lhs => rw [← Real.rpow_one L]
          exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hδ_le])
        exact hPL.trans h1
      have hY_le_L2 : recWtGen δ L P ≤ L^2 := by
        unfold recWtGen
        refine (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans ?_
        rw [← Real.rpow_natCast L 2]
        exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith only [hδ])
      by_cases hsmall : L ≤ L₀
      · refine (hinit hL hP hY1).trans ?_
        have hLPY : 2*L*P*recWtGen δ L P ≤ 2*L₀^4 := by
          have hP_le : P ≤ L₀ := hPL.trans hsmall
          have hY_le : recWtGen δ L P ≤ L₀^2 := hY_le_L2.trans (pow_le_pow_left₀ hL0.le hsmall 2)
          have h1 := mul_le_mul (mul_le_mul hsmall hP_le hP0.le hL₀_pos.le) hY_le hY0.le (by positivity)
          linarith only [h1, show L₀*L₀*L₀^2 = L₀^4 by ring]
        have hsum : L + P + recWtGen δ L P ≤ 3*L₀^2 := by
          have h1 : L ≤ L₀^2 := hsmall.trans (by nlinarith only [hL₀_ge2])
          have h2 : P ≤ L₀^2 := (hPL.trans hsmall).trans (by nlinarith only [hL₀_ge2])
          have h3 : recWtGen δ L P ≤ L₀^2 := hY_le_L2.trans (pow_le_pow_left₀ hL0.le hsmall 2)
          linarith only [h1, h2, h3]
        have h1L : 1 ≤ L^(1 + 4*δ) := Real.one_le_rpow hL (by positivity)
        have hC_ge : C_small ≤ C_avg := (le_max_left _ _).trans (le_max_right _ _)
        have hm1 : C_init*(2*L*P*recWtGen δ L P)^(δ/10)*P*(L + P + recWtGen δ L P) ≤
            (C_small/2)*1*P := by
          have hpow := Real.rpow_le_rpow (by positivity) hLPY (by positivity : 0 ≤ δ/10)
          have h0 := mul_le_mul (mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ C_init by positivity)) hsum (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h0 hP0.le
          refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
          · ring
          · dsimp only [C_small]; ring
        have hm2 : (C_small/2)*1*P ≤ C_avg*L^(1 + 4*δ)*P := by
          refine mul_le_mul_of_nonneg_right ?_ hP0.le
          exact mul_le_mul (by linarith only [hC_ge, hCavg_pos]) h1L (by norm_num) hCavg_pos.le
        exact hm1.trans hm2
      have hlarge : L₀ ≤ L := (lt_of_not_ge hsmall).le
      by_cases hhigh : L^(1 - 2*δ) ≤ P
      · refine (hinit hL hP hY1).trans ?_
        have hY_le_L : recWtGen δ L P ≤ L := by
          unfold recWtGen
          rw [div_le_iff₀ hP0]
          have h1 : L^(2 - 2*δ) = L*L^(1 - 2*δ) := by
            conv_rhs => lhs; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hL0]; congr 1; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hhigh hL0.le
        have hLPY : 2*L*P*recWtGen δ L P ≤ 2*L^3 := by
          have h1 := mul_le_mul (mul_le_mul le_rfl hPL hP0.le hL0.le) hY_le_L hY0.le (by positivity)
          linarith only [h1, show L*L*L = L^3 by ring]
        have hsum : L + P + recWtGen δ L P ≤ 3*L := by linarith only [hPL, hY_le_L]
        have h2pow : (2:ℝ)^(δ/10) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one (2:ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_le])
        have hpow : (2*L*P*recWtGen δ L P)^(δ/10) ≤ 2*L^(4*δ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hLPY (by positivity : 0 ≤ δ/10)
          rw [Real.mul_rpow (by norm_num) (pow_nonneg hL0.le 3), ← Real.rpow_natCast L 3,
            ← Real.rpow_mul hL0.le] at h1
          have h2 : L^(((3:ℕ):ℝ)*(δ/10)) ≤ L^(4*δ) :=
            Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith only [hδ])
          exact h1.trans (mul_le_mul h2pow h2 (Real.rpow_nonneg hL0.le _) (by norm_num))
        have hC_ge : C_high ≤ C_avg := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ C_init by positivity)) hsum (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm hP0.le
        have hL_add : L*L^(4*δ) = L^(1 + 4*δ) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL0]
        calc C_init*(2*L*P*recWtGen δ L P)^(δ/10)*P*(L + P + recWtGen δ L P)
            = C_init*(2*L*P*recWtGen δ L P)^(δ/10)*(L + P + recWtGen δ L P)*P := by ring
          _ ≤ C_init*(2*L^(4*δ))*(3*L)*P := hm2
          _ = (6*C_init)*(L*L^(4*δ))*P := by ring
          _ = (6*C_init)*L^(1 + 4*δ)*P := by rw [hL_add]
          _ ≤ C_avg*L^(1 + 4*δ)*P := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hP0.le
              dsimp only [C_high] at hC_ge; linarith only [hC_ge, hCi1]

      have hlow : P ≤ L^(1 - 2*δ) := (lt_of_not_ge hhigh).le
      have hL2 : 2 ≤ L := hL₀_ge2.trans hlarge
      have hlog_Y : 1 + Real.log (2*recWtGen δ L P) ≤ 1 + 3*Real.log (2*L) := by
        have hle : 2*recWtGen δ L P ≤ (2*L)^3 := by
          have h1 : 2*recWtGen δ L P ≤ 2*L^2 := by linarith only [hY_le_L2]
          nlinarith only [h1, hL, show (2*L)^3 = 8*L^3 by ring]
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at hl
        push_cast at hl
        linarith only [hl]
      have hlog_2L : 1 + 3*Real.log (2*L) ≤ 3*(1 + Real.log (2*L)) := by
        linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*L by linarith only [hL])]
      have hcenter : P*recWtGen δ L P/L = L^(1 - 2*δ) := by
        unfold recWtGen
        have h1 : P*(L^(2 - 2*δ)/P) = L^(2 - 2*δ) := mul_div_cancel₀ _ hP0.ne'
        rw [h1]
        conv_lhs => rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL0]
        congr 1; ring
      have honce := IntervalMean.interval_once_exchange hL hP hY1
      rw [hcenter] at honce

      have hadd_bd : IntervalMean.exchangeConstant*(1 + Real.log (2*recWtGen δ L P)) *
            ((L + P + L^(1 - 2*δ))*P) ≤
          (C_avg/2)*L^(1 + 4*δ)*P := by
        have h1 : L^(1 - 2*δ) ≤ L := by
          conv_rhs => rw [← Real.rpow_one L]
          exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hδ])
        have hsum3 : L + P + L^(1 - 2*δ) ≤ 3*L := by linarith only [hPL, h1]
        have hlog4 : 1 + Real.log (2*recWtGen δ L P) ≤
            3*(1 + 1/(4*δ))*(2:ℝ)^(4*δ)*L^(4*δ) := by
          have h0 := one_add_log_le_rpow (a := 4*δ) (by positivity) (show (1:ℝ) ≤ 2*L by linarith only [hL])
          rw [Real.mul_rpow (by norm_num) hL0.le] at h0
          linarith only [hlog_Y, hlog_2L, mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 3)]
        have hC_ge : C_add ≤ C_avg := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hL_add : L^(4*δ)*L = L^(1 + 4*δ) := by
          conv_lhs => rhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL0]; congr 1; ring
        have h2 := mul_le_mul hlog4 hsum3 (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hEx_pos.le) hP0.le
        have h4 : IntervalMean.exchangeConstant *
              ((3*(1 + 1/(4*δ))*(2:ℝ)^(4*δ)*L^(4*δ))*(3*L))*P =
            (C_add/2)*(L^(4*δ)*L)*P := by
          dsimp only [C_add]; ring
        rw [h4, hL_add] at h3
        have h5 : (C_add/2)*L^(1 + 4*δ)*P ≤ (C_avg/2)*L^(1 + 4*δ)*P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC_ge]) (by positivity)) hP0.le
        calc IntervalMean.exchangeConstant*(1 + Real.log (2*recWtGen δ L P))*((L + P + L^(1 - 2*δ))*P)
            = IntervalMean.exchangeConstant*((1 + Real.log (2*recWtGen δ L P))*(L + P + L^(1 - 2*δ)))*P := by ring
          _ ≤ (C_add/2)*L^(1 + 4*δ)*P := h3
          _ ≤ (C_avg/2)*L^(1 + 4*δ)*P := h5

      have hX_bd : IntervalMean.exchangeIntervalSup (L^(1 - 2*δ)) (recWtGen δ L P) P hY0 ≤
          (C_avg*L^(1 + 4*δ)*P)*(((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2))) := by
        apply IntervalMean.exchangeIntervalSup_le
        intro i
        set L' : ℝ := exLvlGen δ L i
        have h2i_ge1 : (1:ℝ) ≤ (2:ℝ)^i.val := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
        have h2i_le : (2:ℝ)^i.val ≤ (2:ℝ)^17 :=
          pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
        have hP_le_L' : P ≤ L' := by
          dsimp only [L', exLvlGen]
          exact hlow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL0.le _) h2i_ge1)
        have hL'_ge1 : 1 ≤ L' := hP.trans hP_le_L'
        have hL'0 : 0 < L' := zero_lt_one.trans_le hL'_ge1
        have hL_2δ : (2:ℝ)^18 ≤ L^(2*δ) := by
          have h1 : (2:ℝ)^(9/δ) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2*δ)
          rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), show 9/δ*(2*δ) = ((18:ℕ):ℝ) by field_simp [hδ.ne']; ring,
            Real.rpow_natCast] at h2
          exact h2
        have hL'_shrink : L' ≤ L/2 := by
          have h1 : L'/L ≤ 1/2 := by
            dsimp only [L', exLvlGen]
            have hr : (2:ℝ)^i.val*L^(1 - 2*δ)/L = (2:ℝ)^i.val/L^(2*δ) := by
              rw [mul_div_assoc, show L^(1 - 2*δ)/L = L^(1 - 2*δ)/L^(1:ℝ) by rw [Real.rpow_one],
                ← Real.rpow_sub hL0, show (1 - 2*δ) - 1 = -(2*δ) by ring, Real.rpow_neg hL0.le, div_eq_mul_inv]
            rw [hr, div_le_div_iff₀ (Real.rpow_pos_of_pos hL0 _) (by norm_num)]
            have : (2:ℝ)^i.val*2 ≤ (2:ℝ)^18 := by
              calc (2:ℝ)^i.val*2 ≤ (2:ℝ)^17*2 := by linarith only [h2i_le]
                _ = (2:ℝ)^18 := by norm_num
            linarith only [this, hL_2δ]
          have := (div_le_iff₀ hL0).mp h1
          linarith only [this]
        have hL'_le_L : L' ≤ L := by linarith only [hL'_shrink, hL2]
        have hdec : ⌈L'⌉₊ < n := by
          rw [← hn]
          exact IntervalMean.ceil_rank_decreases hL2 hL'0.le hL'_shrink
        have hYi0 : 0 < recWtGen δ L' P := div_pos (Real.rpow_pos_of_pos hL'0 _) hP0
        have hYi_le : recWtGen δ L' P ≤ recWtGen δ L P :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hL'0.le hL'_le_L (by linarith only [hδ_le])) hP0.le
        have hIH := ih ⌈L'⌉₊ hdec L' P rfl hL'_ge1 hP hP_le_L'
        have hratio_pow : (L'/L)^(5*δ) ≤ ((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2)) := by
          have h1 : L'/L = (2:ℝ)^i.val*L^(-(2*δ)) := by
            dsimp only [L', exLvlGen]
            rw [mul_div_assoc, show L^(1 - 2*δ)/L = L^(1 - 2*δ)/L^(1:ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hL0, show (1 - 2*δ) - 1 = -(2*δ) by ring]
          rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le,
            show -(2*δ)*(5*δ) = -(10*δ^2) by ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) h2i_le (by positivity)) (Real.rpow_nonneg hL0.le _)
        calc IntervalMean.intervalSup L' (recWtGen δ L P) P hY0
            ≤ (recWtGen δ L P/recWtGen δ L' P)^((1:ℝ)/2) *
                IntervalMean.intervalSup L' (recWtGen δ L' P) P hYi0 :=
              IntervalMean.intervalSup_scale_of_le L' hP0 hYi0 hYi_le
          _ ≤ (recWtGen δ L P/recWtGen δ L' P)^((1:ℝ)/2)*(C_avg*L'^(1 + 4*δ)*P) :=
              mul_le_mul_of_nonneg_left hIH (Real.rpow_nonneg (by positivity) _)
          _ = C_avg*((recWtGen δ L P/recWtGen δ L' P)^((1:ℝ)/2)*L'^(1 + 4*δ))*P := by ring
          _ = C_avg*(L^(1 + 4*δ)*(L'/L)^(5*δ))*P := by rw [recWtGen_ratio_id hL0 hL'0 hP0]
          _ ≤ C_avg*(L^(1 + 4*δ)*(((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2))))*P := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hratio_pow (by positivity)) hCavg_pos.le) hP0.le
          _ = (C_avg*L^(1 + 4*δ)*P)*(((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2))) := by ring
      have hcon : IntervalMean.exchangeConstant*(1 + Real.log (2*recWtGen δ L P)) *
            (((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2))) ≤ 1/2 := by
        have hlog5 : 1 + Real.log (2*recWtGen δ L P) ≤
            3*(1 + 1/(5*δ^2))*(2:ℝ)^(5*δ^2)*L^(5*δ^2) := by
          have h0 := one_add_log_le_rpow (a := 5*δ^2) (by positivity) (show (1:ℝ) ≤ 2*L by linarith only [hL])
          rw [Real.mul_rpow (by norm_num) hL0.le] at h0
          linarith only [hlog_Y, hlog_2L, mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 3)]
        have hL_5δ2 : 2*K_con ≤ L^(5*δ^2) := by
          have h1 : (2*K_con)^(1/(5*δ^2)) ≤ L :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 5*δ^2)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 5*δ^2 ≠ 0),
            Real.rpow_one] at h2
          exact h2
        have hK_le : K_con*L^(-(5*δ^2)) ≤ 1/2 := by
          rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]
          linarith only [hL_5δ2]
        have hpow_comb : L^(5*δ^2)*L^(-(10*δ^2)) = L^(-(5*δ^2)) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog5 hEx_pos.le)
          (show (0:ℝ) ≤ ((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2)) by positivity)
        have h2 : IntervalMean.exchangeConstant *
              (3*(1 + 1/(5*δ^2))*(2:ℝ)^(5*δ^2)*L^(5*δ^2)) *
              (((2:ℝ)^17)^(5*δ)*L^(-(10*δ^2))) =
            K_con*(L^(5*δ^2)*L^(-(10*δ^2))) := by
          dsimp only [K_con]; ring
        rw [h2, hpow_comb] at h1
        exact h1.trans hK_le
      have hrec_bd : IntervalMean.exchangeConstant*(1 + Real.log (2*recWtGen δ L P)) *
            IntervalMean.exchangeIntervalSup (L^(1 - 2*δ)) (recWtGen δ L P) P hY0 ≤
          (C_avg/2)*L^(1 + 4*δ)*P := by
        have hF_nn : 0 ≤ 1 + Real.log (2*recWtGen δ L P) := by
          linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*recWtGen δ L P by linarith only [hY1])]
        have h1 := mul_le_mul_of_nonneg_left hX_bd (mul_nonneg hEx_pos.le hF_nn)
        have h2 := mul_le_mul_of_nonneg_right hcon (show (0:ℝ) ≤ C_avg*L^(1 + 4*δ)*P by positivity)
        exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))
      rw [mul_add] at honce
      linarith only [honce, hadd_bd, hrec_bd]
  exact fun {L P} hL hP hPL => haux ⌈L⌉₊ L P rfl hL hP hPL

private lemma interval_average_bound_gen {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1/100) :
    ∃ C_avg : ℝ, 1 ≤ C_avg ∧
      ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
        IntervalMean.intervalSup L (L^2/P) P
            (div_pos (pow_pos (zero_lt_one.trans_le hL) 2) (zero_lt_one.trans_le hP)) ≤
          C_avg*L^(1 + 5*δ)*P := by
  obtain ⟨C_avg, hC1, hprelim⟩ := interval_preliminary_bound_gen hδ hδ_le
  refine ⟨C_avg, hC1, fun {L P} hL hP hPL => ?_⟩
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < recWtGen δ L P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hYle : recWtGen δ L P ≤ L^2/P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    rw [← Real.rpow_natCast L 2]
    exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith only [hδ])
  have hratio : ((L^2/P)/recWtGen δ L P)^((1:ℝ)/2) = L^δ := by
    have hpow : L^2 = L^(2 - 2*δ)*L^(2*δ) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]; congr 1; push_cast; ring
    have hd : (L^2/P)/recWtGen δ L P = L^(2*δ) := by
      unfold recWtGen; rw [hpow]; field_simp [hP0.ne', (Real.rpow_pos_of_pos hL0 _).ne']
    rw [hd, ← Real.rpow_mul hL0.le]; congr 1; ring
  calc IntervalMean.intervalSup L (L^2/P) P (by positivity)
      ≤ ((L^2/P)/recWtGen δ L P)^((1:ℝ)/2) *
          IntervalMean.intervalSup L (recWtGen δ L P) P hY0 :=
        IntervalMean.intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ L^δ*(C_avg*L^(1 + 4*δ)*P) := by
        rw [hratio]; exact mul_le_mul_of_nonneg_left (hprelim hL hP hPL) (Real.rpow_nonneg hL0.le _)
    _ = C_avg*(L^δ*L^(1 + 4*δ))*P := by ring
    _ = C_avg*L^(1 + 5*δ)*P := by rw [← Real.rpow_add hL0]; congr 2; ring

private noncomputable def diGain (L V C Q:ℝ) : ℝ :=
  max 1 ((C^2*V/(L*max L Q))^((1:ℝ)/4))

private lemma diGain_nonneg (L V C Q:ℝ) : 0 ≤ diGain L V C Q :=
  zero_le_one.trans (le_max_left _ _)

private lemma classical_gain_ratio_gen {L l V C P Q Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q) (hl : L ≤ l)
    (hscale : Y^2*P*Q = C^2*V*L) :
    Y^2/((L^2/P)*max 1 (l/Q)) ≤ C^2*V/(L*max L Q) := by
  have hmax_le : max L Q/Q ≤ max 1 (l/Q) := by
    by_cases hLQ : L ≤ Q
    · rw [max_eq_right hLQ, div_self hQ.ne']; exact le_max_left _ _
    · rw [max_eq_left (le_of_not_ge hLQ)]
      exact (div_le_div_of_nonneg_right hl hQ.le).trans (le_max_right _ _)
  have hden_pos : 0 < (L^2/P)*(max L Q/Q) := by
    have hMLQ : 0 < max L Q := lt_of_lt_of_le hL (le_max_left _ _)
    positivity
  have h1 := div_le_div_of_nonneg_left (sq_nonneg Y) hden_pos
    (mul_le_mul_of_nonneg_left hmax_le (by positivity))
  refine h1.trans_eq ?_
  have hMLQ_ne : max L Q ≠ 0 := (lt_of_lt_of_le hL (le_max_left _ _)).ne'
  calc Y^2/((L^2/P)*(max L Q/Q))
      = (Y^2*P*Q)/(L^2*max L Q) := by field_simp [hL.ne', hP.ne', hQ.ne', hMLQ_ne]
    _ = (C^2*V*L)/(L^2*max L Q) := by rw [hscale]
    _ = C^2*V/(L*max L Q) := by field_simp [hL.ne', hMLQ_ne]

private lemma exceptional_growth_balance_gen {L l V C P Q Y r : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y) (hl : L ≤ l)
    (hr0 : 0 ≤ r) (hr : r ≤ 1/4) (hscale : Y^2*P*Q = C^2*V*L) :
    Y^(2*r) ≤ diGain L V C Q*(L^2/P)^r*(max 1 (l/Q))^r := by
  have h0 := SpectralProbe.exceptional_growth_balance (A := L^2/P) (B := max 1 (l/Q)) hY
    (div_pos (sq_pos_of_pos hL) hP) (zero_lt_one.trans_le (le_max_left 1 (l/Q))) hr0 hr
  have hrat := classical_gain_ratio_gen hL hP hQ hl hscale
  have hbal : (max 1 (Y^2/((L^2/P)*max 1 (l/Q))))^((1:ℝ)/4) ≤
      diGain L V C Q := by
    refine (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
      (max_le_max_left 1 hrat) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    unfold diGain
    by_cases h : C^2*V/(L*max L Q) ≤ 1
    · rw [max_eq_left h, Real.one_rpow]; exact le_max_left _ _
    · rw [max_eq_right (le_of_not_ge h)]; exact le_max_right _ _
  exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbal
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))

set_option maxHeartbeats 2600000 in
private lemma diGain_sq_mul_le {U V W C D : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 0 < C) (hD : 0 < D) :
    (C*D*U^2*V^2)*(1 + W/(U*V))*diGain (U*V) V C W^2 ≤
      3*correctedKSq U V W C D := by
  have hL : 0 < U*V := mul_pos hU hV
  have hM : 0 < max (U*V) W := lt_of_lt_of_le hL (le_max_left _ _)
  have hgain_sq : diGain (U*V) V C W^2 ≤
      1 + C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W) := by
    have hz : 0 ≤ C^2*V/((U*V)*max (U*V) W) := by positivity
    have he : ((C^2*V/((U*V)*max (U*V) W))^((1:ℝ)/4))^2 =
        C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz]
      norm_num only [show (1:ℝ)/4*((2:ℕ):ℝ) = 1/2 by push_cast; norm_num]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
    unfold diGain
    by_cases h : (C^2*V/((U*V)*max (U*V) W))^((1:ℝ)/4) ≤ 1
    · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right (le_of_not_ge h), he]; linarith
  have hfac : (C*D*U^2*V^2)*(1 + W/(U*V)) = C*D*U*V*(U*V + W) := by
    field_simp [hU.ne', hV.ne']
  rw [hfac]
  have hstep : C*D*U*V*(U*V + W)*diGain (U*V) V C W^2 ≤
      C*D*U*V*(U*V + W) +
      C*D*U*V*(U*V + W)*(C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W)) :=
    (mul_le_mul_of_nonneg_left hgain_sq (show 0 ≤ C*D*U*V*(U*V + W) by positivity)).trans_eq (by ring)
  have ht1 : C*D*U*V*(U*V + W) ≤ correctedKSq U V W C D := by
    unfold correctedKSq
    have h1 : C*D*U*V*(U*V + W) ≤ C*V*(U*V + W)*(C + D*U) := by
      have : 0 ≤ C*V*(U*V + W)*C := by positivity
      linarith only [this]
    have h2 : 0 ≤ C^2*D*V*Real.sqrt ((U*V + W)*U) + D^2*W*U := by positivity
    linarith only [h1, h2]
  have ht2 : C*D*U*V*(U*V + W) *
        (C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W)) ≤
      2*correctedKSq U V W C D := by
    have hsum_le : U*V + W ≤ 2*max (U*V) W := by
      linarith only [le_max_left (U*V) W, le_max_right (U*V) W]
    have hmax_le : max (U*V) W ≤ U*V + W := max_le (by linarith only [hW]) (by linarith only [hL])
    have h1 : C*D*U*V*(U*V + W) *
          (C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W)) ≤
        2*C^2*D*V*Real.sqrt (max (U*V) W*U) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ C*D*U*V by positivity))
        (show 0 ≤ C*Real.sqrt V/Real.sqrt ((U*V)*max (U*V) W) by positivity)
      refine hm.trans_eq ?_
      rw [Real.sqrt_mul hL.le, Real.sqrt_mul hU.le, Real.sqrt_mul hM.le]
      have hUeq : U = Real.sqrt U*Real.sqrt U := (Real.mul_self_sqrt hU.le).symm
      have hVeq : V = Real.sqrt V*Real.sqrt V := (Real.mul_self_sqrt hV.le).symm
      have hMeq : max (U*V) W = Real.sqrt (max (U*V) W)*Real.sqrt (max (U*V) W) :=
        (Real.mul_self_sqrt hM.le).symm
      have hrtU : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
      have hrtV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
      have hrtM : Real.sqrt (max (U*V) W) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      calc C*D*U*V*(2*max (U*V) W) *
            (C*Real.sqrt V/(Real.sqrt U*Real.sqrt V*Real.sqrt (max (U*V) W)))
          = 2*C^2*D*V *
              ((Real.sqrt U*Real.sqrt U)*(Real.sqrt (max (U*V) W)*Real.sqrt (max (U*V) W)) *
                Real.sqrt V/(Real.sqrt U*Real.sqrt V*Real.sqrt (max (U*V) W))) := by
            rw [← hUeq, ← hMeq]; ring
        _ = 2*C^2*D*V*(Real.sqrt (max (U*V) W)*Real.sqrt U) := by
            field_simp [hrtU, hrtV, hrtM]
    have h2 : 2*C^2*D*V*Real.sqrt (max (U*V) W*U) ≤
        2*(C^2*D*V*Real.sqrt ((U*V + W)*U)) := by
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax_le hU.le)
      have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C^2*D*V by positivity)
      linarith only [this]
    have h3 : C^2*D*V*Real.sqrt ((U*V + W)*U) ≤ correctedKSq U V W C D := by
      unfold correctedKSq
      have : 0 ≤ C*V*(U*V + W)*(C + D*U) + D^2*W*U := by positivity
      linarith only [this]
    linarith only [h1, h2, h3]
  linarith only [hstep, ht1, ht2]

set_option maxHeartbeats 2600000 in
private lemma multiplier_weight_bound_gen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) (N:ℕ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y) (hL : 0 < L) (hlevel : L ≤ (N:ℝ))
    (hscale : Y^2*P*Q = Cgeo^2*V*L) {C : ℝ} (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3/16:ℝ) ≤ r.val)
    (hreg : 1/4 ≤ r.val → ‖f r‖ ≤ C*decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand → ‖f r‖ ≤ C*Y^(2*Real.sqrt (1/4 - r.val))) :
    ‖f r‖ ≤ (C*diGain L V Cgeo Q) *
      growthRootWeight M (L^2/P) (div_pos (sq_pos_of_pos hL) hP) r *
        fullRootWeight M N Q r := by
  let hZ := div_pos (sq_pos_of_pos hL) hP
  by_cases hregular : 1/4 ≤ r.val
  · have hs : growthRootWeight M (L^2/P) hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change (L^2/P)^Real.sqrt (1/4 - r.val)*Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    have ht := fullRootWeight_regular M N Q r hregular
    change ‖f r‖ ≤ (C*diGain L V Cgeo Q)*growthRootWeight M (L^2/P) hZ r*fullRootWeight M N Q r
    rw [hs, ht, mul_assoc, Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (le_max_left _ _)) (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (exceptional_growth_balance_gen hL hP hQ hY hlevel hpar.1 hpar.2 hscale) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1/4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    change ‖f r‖ ≤ (C*diGain L V Cgeo Q)*growthRootWeight M (L^2/P) hZ r*fullRootWeight M N Q r
    simp only [growthRootWeight, fullRootWeight, ContinuousMap.mul_apply,
      ContinuousMap.coe_mk, exceptionalRootWeight, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

private lemma abstract_spectral_bilinear_bound_gen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (N:ℕ) (U:ℝ) {P Q Y L V Cgeo A B : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y) (hL : 0 < L) (hlevel : L ≤ (N:ℝ))
    (hscale : Y^2*P*Q = Cgeo^2*V*L) (hA : 0 ≤ A)
    (x y : H) (f : C(spectrum ℝ M, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3/16:ℝ) U)
    (hreg : ∀ r : spectrum ℝ M, 1/4 ≤ r.val → ‖f r‖ ≤ C*decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ M, r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C*Y^(2*Real.sqrt (1/4 - r.val)))
    (ha : (∫ r, growthRootWeight M (L^2/P) (div_pos (sq_pos_of_pos hL) hP) r^2 ∂scalarMeasure M hM x) ≤ A)
    (hb : (∫ r, fullRootWeight M N Q r^2 ∂scalarMeasure M hM y) ≤ B) :
    ‖inner ℂ x (complexContinuousCalculus M hM f y)‖^2 ≤
      (C*diGain L V Cgeo Q)^2*A*B := by
  let hZ : 0 < L^2/P := div_pos (sq_pos_of_pos hL) hP
  let s := growthRootWeight M (L^2/P) hZ
  let t := fullRootWeight M N Q
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C*diGain L V Cgeo Q)*s r*t r := by
    filter_upwards [hmem] with r hr
    exact multiplier_weight_bound_gen M N hP hQ hY hL hlevel hscale hC f r hr.1 (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M (L^2/P) hZ) x y hpt
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hA
  exact (hcs.trans_eq (mul_assoc _ _ _)).trans
    ((mul_le_mul_of_nonneg_left hp (sq_nonneg (C*diGain L V Cgeo Q))).trans_eq (mul_assoc _ _ _).symm)

private lemma integral_le_of_measure_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {f : α → ℝ} {B : ℝ} (h : μ = ν) (hle : (∫ r, f r ∂ν) ≤ B) : (∫ r, f r ∂μ) ≤ B := by
  subst h; exact hle

private lemma ae_of_measure_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {p : α → Prop} (h : μ = ν) (hp : ∀ᵐ r ∂ν, p r) : ∀ᵐ r ∂μ, p r := by
  subst h; exact hp

private lemma band_growth_mass_bound {N : ℕ} (hN : 0 < N) (U:ℝ) (hU : 1/4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Z : ℝ} (hP : 0 < P) (hZ : 0 < Z)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0), r.val ∈ Icc (3/16) U)
    (x : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0)) :
    (∫ r, growthRootWeight (bandLaplacian hN U) Z hZ r^2 ∂scalarMeasure (bandLaplacian hN U)
        (bandLaplacian_isSelfAdjoint hN U) x) ≤
      Real.exp (301*1000)*(1 + P/N) * ∑ n ∈ I, ‖a n‖^2 +
        IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
  refine integral_le_of_measure_eq hmu
    ((growthRootWeight_column_mass hN U hU Z hZ I a hP hn0 hnP hsupportI).trans_eq ?_)
  congr 3; norm_num

private lemma band_fixed_mass_bound {N : ℕ} (hN : 0 < N) (U:ℝ) (hU : 1/4 ≤ U)
    (J : Finset ℤ) (b : ℤ → ℂ) {Q : ℝ} (hQ : 0 < Q)
    (hm0 : ∀ m ∈ J, m ≠ 0) (hmQ : ∀ m ∈ J, (m.natAbs:ℝ) ≤ 2*Q)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0), r.val ∈ Icc (3/16) U)
    (y : Lp ℂ 2 (quotientArea N))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0)) :
    (∫ r, fullRootWeight (bandLaplacian hN U) N Q r^2 ∂scalarMeasure (bandLaplacian hN U)
        (bandLaplacian_isSelfAdjoint hN U) y) ≤
      (Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/N) * ∑ n ∈ J, ‖b n‖^2 := by
  refine integral_le_of_measure_eq hnu
    ((fixedRootWeight_column_mass hN U hU J b hQ hm0 hmQ hsupportJ).trans_eq ?_)
  congr 2; norm_num

set_option maxHeartbeats 2600000 in
private lemma classical_spectral_bilinear_bound_gen {N : ℕ} (hN : 0 < N) (U:ℝ) (hU : 1/4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {L V Cgeo : ℝ} (hL : 0 < L) (hlevel : L ≤ (N:ℝ))
    (hscale : Y^2*P*Q = Cgeo^2*V*L)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P) (hmQ : ∀ m ∈ J, (m.natAbs:ℝ) ≤ 2*Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0), r.val ∈ Icc (3/16) U)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0), r.val ∈ Icc (3/16) U)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1/4 ≤ r.val → ‖f r‖ ≤ C*decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C*Y^(2*Real.sqrt (1/4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f y)‖^2 ≤
      (C*diGain L V Cgeo Q)^2 *
        (Real.exp (301*1000)*(1 + P/N) * ∑ n ∈ I, ‖a n‖^2 +
          IntervalMean.surfaceMass hN (L^2/P) I (fun n => conj (a n)) hn0) *
        ((Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/N) * ∑ n ∈ J, ‖b n‖^2) := by
  have hZ : 0 < L^2/P := div_pos (sq_pos_of_pos hL) hP
  have hmass : 0 ≤ Real.exp (301*1000)*(1 + P/N)*(∑ n ∈ I, ‖a n‖^2) +
      IntervalMean.surfaceMass hN (L^2/P) I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hZ.le I _ hn0)

  exact abstract_spectral_bilinear_bound_gen (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    N U hP hQ hY hL hlevel hscale hmass x y f hC (ae_of_measure_eq hnu hsupportJ) hreg hexc
    (band_growth_mass_bound hN U hU I a hP hZ hn0 hnP hsupportI x hmu)
    (band_fixed_mass_bound hN U hU J b hQ hm0 hmQ hsupportJ y hnu)

set_option maxHeartbeats 2600000 in
private lemma mixed_band_bound_of_support_gen {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T:ℝ) (hT : 1/4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hlevel : L ≤ (u*v:ℕ))
    (hscale : Y^2*P*Q = Cgeo^2*V*L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P) (hmQ : ∀ m ∈ J, (m.natAbs:ℝ) ≤ 2*Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0), r.val ∈ Icc (3/16) T)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0), r.val ∈ Icc (3/16) T)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget g) *
        diGain L V Cgeo Q) *
      Real.sqrt (Real.exp (301*1000)*(1 + P/(u*v:ℕ))*(∑ n ∈ I, ‖a n‖^2) +
          IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L^2/P) I a hn0) *
      Real.sqrt ((Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(u*v:ℕ)) *
        ∑ n ∈ J, ‖b n‖^2) := by
  let hN := Nat.mul_pos hu hv
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget g) := mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1/4 ≤ r.val) :
      ‖f r‖ ≤ (2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hbase (by norm_num : (1:ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hbase (by norm_num : (1:ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T)) (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤ (2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget g)) *
          Y^(2*Real.sqrt (1/4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := classical_spectral_bilinear_bound_gen hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hL hlevel hscale hn0 hm0 hnP hmQ hsupportI hsupportJ
    (CuspTransport.unitary w hu (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (bandCoefficientVector hN T J b hm0)
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)) rfl f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  have hA : 0 ≤ Real.exp (301*1000)*(1 + P/(u*v:ℕ))*(∑ n ∈ I, ‖a n‖^2) +
      IntervalMean.surfaceMass hN (L^2/P) I a hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN (by positivity) I a hn0)

  have hK := mul_nonneg hc (diGain_nonneg L V Cgeo Q)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)]
  simpa only [mixedBandPairing, f] using hh

private noncomputable def familyCost (U V Q Cgeo D Y d A E:ℝ) : ℝ :=
  (2*(Real.exp 200*(1 + Real.log (2*Y))*d)*diGain (U*V) V Cgeo Q) *
    Real.sqrt (2*D^2*U*A) *
    Real.sqrt ((Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(U*V))*E)

private noncomputable def geometryCost (U V P Q Cgeo D Y F E:ℝ)
    (hZ : 0 < (U*V)^2/P) : ℝ :=
  holomorphicSourceBudget U V P Q D E +
    familyCost U V Q Cgeo D Y 1
      (firstMassBudget U V P ((U*V)^2/P) F hZ) E

set_option maxHeartbeats 2600000 in
private lemma family_cauchy_gen {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo*V*Real.sqrt U/Real.sqrt (P*Q))
    (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P) (hmQ : ∀ m ∈ J, (m.natAbs:ℝ) ≤ 2*Q)
    (same : Bool) (T:ℝ) (hT : 1/4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      familyCost U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U*V)^2/P) I a hn0 q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) := by
  let A := firstFamilyEnergy (U := U) (V := V) P ((U*V)^2/P) I a hn0
  let B := secondFamilyEnergy Q J b
  let weights := fun q : coprimeDyadicPairs U V => D*Real.sqrt (q.val.val.1:ℝ)
  let K := 2*(Real.exp 200*(1 + Real.log (2*Y))*d)*diGain (U*V) V Cgeo Q
  have hlog : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg (show 1 ≤ 2*Y by linarith)]
  have hA : ∀ q, 0 ≤ A q := fun q => add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg _ (by positivity) I a hn0)
  have hB : ∀ q, 0 ≤ B q := fun q => by dsimp [B, secondFamilyEnergy]; positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (diGain_nonneg _ _ _ _)
  have hs : Y^2*P*Q = Cgeo^2*V*(U*V) := by
    rw [hscale, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt (mul_pos hP hQ).le]
    field_simp
  have hpoint (q : coprimeDyadicPairs U V) :
      ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q) hn0 hm0 same‖ ≤
      K*Real.sqrt (A q)*Real.sqrt (B q) := by
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U*V ≤ (q.val.val.1*q.val.val.2:ℕ) := by
      rw [Nat.cast_mul]; exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hh := mixed_band_bound_of_support_gen (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T hT I J a (b q)
      hP hQ (mul_pos hU hV) hlevel hs (g q) hY hn0 hm0 hnP hmQ
      (Selberg.bandCoefficientVector_selberg_support
        (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T I (fun n => conj (a n)) hn0)
      (Selberg.bandCoefficientVector_selberg_support
        (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0) same
    have hderiv : 2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget (g q)) ≤
        2*(Real.exp 200*(1 + Real.log (2*Y))*d) := by
      have h0 := mul_le_mul_of_nonneg_left (hg q) (show 0 ≤ 2*(Real.exp 200*(1 + Real.log (2*Y))) by positivity)
      linarith only [h0]
    have hh' : ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q) hn0 hm0 same‖ ≤
        (2*(Real.exp 200*(1 + Real.log (2*Y))*derivativeBudget (g q)) *
          diGain (U*V) V Cgeo Q)*Real.sqrt (A q)*Real.sqrt (B q) := by
      convert hh using 3 <;> norm_num [A, B, firstFamilyEnergy, secondFamilyEnergy]
    exact hh'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hderiv (diGain_nonneg _ _ _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hh := norm_weighted_sum_le weights A B
    (fun q => CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q) hn0 hm0 same)
    hK (fun q => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q^2*A q) ≤
      2*D^2*U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro q _
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hp]
  have hsecond : (∑ q : coprimeDyadicPairs U V, B q) ≤
      (Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(U*V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro q _
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U*V ≤ (q.val.val.1*q.val.val.2:ℕ) := by
      rw [Nat.cast_mul]; exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hratio := div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) hlevel
    have h1r : 1 + Q/(q.val.val.1*q.val.val.2:ℕ) ≤ 1 + Q/(U*V) := add_le_add le_rfl hratio

    have h0 : (Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(q.val.val.1*q.val.val.2:ℕ)) *
          (∑ n ∈ J, ‖b q n‖^2) ≤
        (Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(U*V)) *
          (∑ n ∈ J, ‖b q n‖^2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1r (show (0:ℝ) ≤ Real.exp (301*1000) + (10:ℝ)^8 by positivity))
        (Finset.sum_nonneg fun n _ => sq_nonneg ‖b q n‖)
    have hBq : B q = (Real.exp (301*1000) + (10:ℝ)^8)*(1 + Q/(q.val.val.1*q.val.val.2:ℕ)) *
        (∑ n ∈ J, ‖b q n‖^2) := by
      dsimp only [B, secondFamilyEnergy]
      congr 2; norm_num
    rw [hBq]
    exact h0
  unfold familyCost
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _)))

private lemma sameSign_coprime_geometry_bound_gen {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo*V*Real.sqrt U/Real.sqrt (P*Q))
    (hmP : ∀ m ∈ I, (m:ℝ) ≤ 2*P) (hnQ : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (hA : (∑ n ∈ I, ‖a n‖^2) ≤ 2*P) :
    ‖sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn g (zero_lt_one.trans_le hY)‖ ≤
      1600*d*D*U*Real.sqrt (V*P)*Real.sqrt ((1 + P/(U*V))*(1 + Q/(U*V))) *
        Real.sqrt (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) +
      familyCost U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U*V)^2/P) (natCarrier I) (natCoefficient a)
            (natCarrier_nonzero I hm) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) := by
  have hholo := sameSignHolomorphicFamily_bound hU hV hP hQ hD hd
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hg hmP hnQ hA
  apply le_of_tendsto (sameSign_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjR : (1/4:ℝ) ≤ j := by linarith only [hj1]
  have hs := family_cauchy_gen (zero_lt_one.trans hU) hV hP hQ hD hd
    (natCarrier I) (natCarrier J) (natCoefficient a) (fun q => natCoefficient (b q))
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY hg hscale
    (natCarrier_length I hmP) (natCarrier_length J hnQ) true (j:ℝ) hjR
  simp only [natCoefficient_energy] at hs
  exact (norm_sub_le _ _).trans (add_le_add hholo hs)

set_option maxHeartbeats 2600000 in
private lemma opposite_coprime_raw_geometry_bound_gen {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo*V*Real.sqrt U/Real.sqrt (P*Q))
    (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P) (hmQ : ∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D*Real.sqrt (q.val.val.1:ℝ):ℝ):ℂ) *
      subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      2*familyCost U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U*V)^2/P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) := by
  have hbound : ‖∑ q : coprimeDyadicPairs U V, ((D*Real.sqrt (q.val.val.1:ℝ):ℝ):ℂ) *
        subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      familyCost U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U*V)^2/P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) := by
    apply le_of_tendsto (opposite_coprime_trace hU hV I J a b hm hn g hY).norm
    filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact family_cauchy_gen (zero_lt_one.trans hU) hV hP hQ hD hd I J a b
      (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ))
      g hY hg hscale hnP hmQ false (j:ℝ) (by linarith)
  let z : ℂ := ∑ q : coprimeDyadicPairs U V, ((D*Real.sqrt (q.val.val.1:ℝ):ℝ):ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q
  have hraw : (∑ q : coprimeDyadicPairs U V, ((D*Real.sqrt (q.val.val.1:ℝ):ℝ):ℂ) *
        subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q) =
      (Real.pi/2:ℝ) • z := by
    unfold subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro q _
    simp only [Complex.real_smul]; ring
  rw [hraw, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi/2)]
  exact (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four] : Real.pi/2 ≤ 2)
    (norm_nonneg z)).trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

private lemma familyCost_abel {U V Q Cgeo D Y d A R E : ℝ}
    (hU : 0 ≤ U) (hY : 1 ≤ Y) (hd : 0 ≤ d) (hR : 0 ≤ R) (ξ:ℂ) (hA : A ≤ MellinBudget.abelCost ξ*R) :
    familyCost U V Q Cgeo D Y d A E ≤
      (MellinBudget.abelCost ξ*d)*familyCost U V Q Cgeo D Y 1 R E := by
  have hlog : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg (show 1 ≤ 2*Y by linarith)]
  have hroot : Real.sqrt (2*D^2*U*A) ≤ MellinBudget.abelCost ξ*Real.sqrt (2*D^2*U*R) := by
    calc _ ≤ Real.sqrt (2*D^2*U*(MellinBudget.abelCost ξ*R)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = Real.sqrt (MellinBudget.abelCost ξ*(2*D^2*U*R)) := by congr 1; ring
      _ ≤ _ := sqrt_abel_mul_le ξ (by positivity)
  have hK : 0 ≤ 2*(Real.exp 200*(1 + Real.log (2*Y))*d)*diGain (U*V) V Cgeo Q :=
    mul_nonneg (by positivity) (diGain_nonneg _ _ _ _)
  unfold familyCost
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hK) (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma geometryCost_nonneg {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (_hF : 0 ≤ F) (_hE : 0 ≤ E) (hZ : 0 < (U*V)^2/P) :
    0 ≤ geometryCost U V P Q Cgeo D Y F E hZ := by
  have hlog : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg (show 1 ≤ 2*Y by linarith)]
  unfold geometryCost holomorphicSourceBudget familyCost
  exact add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (diGain_nonneg _ _ _ _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

private lemma geometryCost_mono_energy {U V P Q Cgeo D Y F E E' : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hZ : 0 < (U*V)^2/P) (hE : E ≤ E') :
    geometryCost U V P Q Cgeo D Y F E hZ ≤
      geometryCost U V P Q Cgeo D Y F E' hZ := by
  have hlog : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg (show 1 ≤ 2*Y by linarith)]
  unfold geometryCost holomorphicSourceBudget familyCost
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity)))
      (mul_nonneg (mul_nonneg (by positivity) (diGain_nonneg _ _ _ _)) (Real.sqrt_nonneg _)))

set_option maxHeartbeats 2600000 in
private lemma physical_signed_source_bound_gen {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100*Real.exp 6 ≤ Y) (hscale : Y = V*C*Real.sqrt U/(2*Real.pi*Real.sqrt (P*Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U*V ≤ (l:ℝ) → (l:ℝ) ≤ 4*(U*V) → ((l:ℕ).divisors.card:ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ≤
      2*Real.pi^2*fixedSourceCost 0 (2*V*C/D) P *
        geometryCost U V P Q (C/(2*Real.pi)) D Y F
          (DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)) (by positivity) := by
  rw [sharedShort_joint_signed_dictionary]
  set B' := sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B
  set opp := Bool.xor negativeH negativeW
  have hscale' : Y = (C/(2*Real.pi))*V*Real.sqrt U/Real.sqrt (P*Q) := by
    rw [hscale]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U*V)^2/P := by positivity
  have hfull : ‖typeISecondCFullSwitch D C P Q negativeH opp B'‖ ≤
      2*Real.pi^2*fixedSourceCost 0 (2*V*C/D) P *
        geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ := by
    unfold typeISecondCFullSwitch
    split_ifs
    · rw [typeISecondCOppositeFullSource_eq_raw hU hV hC hP hQ hY hscale,
        typeISecondCOppositeRawSource_eq_integral hU hV hD hC hP hQ hY hscale]
      have hpt : ∀ ξ : ℂ, ‖typeISecondCOppositeIntegrand hU hV D C P (2*V*C/D) Q Y hY negativeH B' ξ‖ ≤
          (fixedSourceCost 0 (2*V*C/D) P *
            (2*geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ)) *
          planeCauchyKernel ξ := fun ξ => by
        let d := derivativeBudget (typeISecondCSourceTest (signedSourceFrequency negativeH P (2*V*C/D)) Y hY ξ.re ξ.im)
        have hd : 0 ≤ d := derivativeBudget_nonneg _
        have hb := opposite_coprime_raw_geometry_bound_gen hU hV hP hQ hD.le hd
          (negativeFrequencyWindow P) (natCarrier (DIMellin.frequencyWindow Q))
          (typeISecondCHColumnInt P ξ) (fun q => natCoefficient (typeISecondCBColumn C P Q Y B' ξ q))
          (fun _ hn => negativeFrequencyWindow_neg hn) (natCarrier_positive _ (fun _ hn => DIMellin.frequencyWindow_pos hn))
          (fun _ => typeISecondCSourceTest (signedSourceFrequency negativeH P (2*V*C/D)) Y hY ξ.re ξ.im)
          hY1 (fun _ => le_rfl) hscale' (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
          (natCarrier_length _ (fun _ hn => (DIMellin.frequencyWindow_bounds hQ.le hn).2))
        simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
        have he := source_negative_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
        have hs := familyCost_abel (V := V) (Q := Q) (Cgeo := C/(2*Real.pi)) (D := D)
          (E := columnEnergy Q B') (zero_lt_one.trans hU).le hY1 hd
          (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
        have hholo : 0 ≤ holomorphicSourceBudget U V P Q D (columnEnergy Q B') := by
          unfold holomorphicSourceBudget; positivity
        have hgeom : ‖typeISecondCOppositeIntegrand hU hV D C P (2*V*C/D) Q Y hY negativeH B' ξ‖ ≤
            (MellinBudget.abelCost ξ*d)*(2*geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ) := by
          apply hb.trans
          apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans
          dsimp only [geometryCost]
          have hh := mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hd) hholo
          dsimp only [columnEnergy] at *
          nlinarith
        have hbud := mul_le_mul_of_nonneg_right
          (MellinBudget.sourceTest_abel_fixed_budget hP (by positivity : 0 < 2*V*C/D) hY negativeH ξ)
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (geometryCost_nonneg (Cgeo := C/(2*Real.pi))
            (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF (columnEnergy_nonneg Q B') hZ))
        exact (hgeom.trans hbud).trans_eq (by ring)
      have hi := integrable_and_norm_integral_le_kernel
        (typeISecondCOppositeIntegrand_continuous hU hV D C P (2*V*C/D) Q Y hY negativeH B') hpt
      exact hi.2.trans_eq (by ring)
    · rw [typeISecondCSameSignFullSource_eq_integral hU hV hD hC hP hQ hY hscale]
      have hpt : ∀ ξ : ℂ, ‖typeISecondCSameSignIntegrand hU hV D C P (2*V*C/D) Q Y hY negativeH B' ξ‖ ≤
          (fixedSourceCost 0 (2*V*C/D) P *
            geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ) *
          planeCauchyKernel ξ := fun ξ => by
        let d := derivativeBudget (typeISecondCSourceTest (signedSourceFrequency negativeH P (2*V*C/D)) Y hY ξ.re ξ.im)
        have hd : 0 ≤ d := derivativeBudget_nonneg _
        have hc : (∑ n ∈ DIMellin.frequencyWindow P, ‖typeISecondCHColumn P ξ n‖^2) ≤ 2*P := by
          simpa only [typeISecondCHColumn_norm, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
            using DIMellin.frequencyWindow_card hP.le
        have hb := sameSign_coprime_geometry_bound_gen hU hV hP hQ hD.le hd
          (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q) (typeISecondCHColumn P ξ)
          (typeISecondCBColumn C P Q Y B' ξ) (fun _ hn => DIMellin.frequencyWindow_pos hn)
          (fun _ hn => DIMellin.frequencyWindow_pos hn)
          (fun _ => typeISecondCSourceTest (signedSourceFrequency negativeH P (2*V*C/D)) Y hY ξ.re ξ.im)
          hY1 (fun _ => le_rfl) hscale' (fun _ hn => (DIMellin.frequencyWindow_bounds hP.le hn).2)
          (fun _ hn => (DIMellin.frequencyWindow_bounds hQ.le hn).2) hc
        simp only [typeISecondCBColumn_norm] at hb
        have he := source_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
        have hs := familyCost_abel (V := V) (Q := Q) (Cgeo := C/(2*Real.pi)) (D := D)
          (E := columnEnergy Q B') (zero_lt_one.trans hU).le hY1 hd
          (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
        have hholo : 1600*d*D*U*Real.sqrt (V*P) *
              Real.sqrt ((1 + P/(U*V))*(1 + Q/(U*V)))*Real.sqrt (columnEnergy Q B') ≤
            (MellinBudget.abelCost ξ*d)*holomorphicSourceBudget U V P Q D (columnEnergy Q B') := by
          have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ)
            (show 0 ≤ d*holomorphicSourceBudget U V P Q D (columnEnergy Q B') by unfold holomorphicSourceBudget; positivity)
          exact le_trans (le_of_eq (by unfold holomorphicSourceBudget; ring))
            (hh.trans_eq (by unfold holomorphicSourceBudget; ring))
        have hgeom : ‖typeISecondCSameSignIntegrand hU hV D C P (2*V*C/D) Q Y hY negativeH B' ξ‖ ≤
            (MellinBudget.abelCost ξ*d)*geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ := by
          apply hb.trans
          have hadd := add_le_add hholo hs
          refine hadd.trans_eq ?_
          dsimp only [geometryCost, columnEnergy]; ring
        have hbud := mul_le_mul_of_nonneg_right
          (MellinBudget.sourceTest_abel_fixed_budget hP (by positivity : 0 < 2*V*C/D) hY negativeH ξ)
          (geometryCost_nonneg (Cgeo := C/(2*Real.pi))
            (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF (columnEnergy_nonneg Q B') hZ)
        exact (hgeom.trans hbud).trans_eq (by ring)
      have hi := integrable_and_norm_integral_le_kernel
        (typeISecondCSameSignIntegrand_continuous hU hV D C P (2*V*C/D) Q Y hY negativeH B') hpt
      have hnn : 0 ≤ Real.pi^2*fixedSourceCost 0 (2*V*C/D) P *
          geometryCost U V P Q (C/(2*Real.pi)) D Y F (columnEnergy Q B') hZ :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
          (geometryCost_nonneg (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF (columnEnergy_nonneg Q B') hZ)
      linarith only [hi.2, hnn]
  refine hfull.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _)))
  exact geometryCost_mono_energy (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hZ
    (jointSignedCoefficient_energy_le U V Q negativeW B)

set_option maxHeartbeats 2600000 in
private lemma firstMassBudget_naturalGain_sq_le {δ C_init C_avg U V P F : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 1/100) (hCi : 1 ≤ C_init) (hCa : 1 ≤ C_avg)
    (hinit : ∀ {L' P' Y' : ℝ}, 1 ≤ L' → 1 ≤ P' → (hY' : 1 ≤ Y') →
      IntervalMean.intervalSup L' Y' P' (zero_lt_one.trans_le hY') ≤
        C_init*(2*L'*P'*Y')^(δ/10)*P'*(L' + P' + Y'))
    (havg : ∀ {L' P' : ℝ} (hL' : 1 ≤ L') (hP' : 1 ≤ P'), P' ≤ L' →
      IntervalMean.intervalSup L' (L'^2/P') P'
          (div_pos (pow_pos (zero_lt_one.trans_le hL') 2) (zero_lt_one.trans_le hP')) ≤
        C_avg*L'^(1 + 5*δ)*P')
    (hU : 2 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hF : 1 ≤ F)
    (hZ : 0 < (U*V)^2/P) :
    firstMassBudget U V P ((U*V)^2/P) F hZ*naturalGain (2*V) P^2 ≤
      16*(16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init) *
        F*(max (U*V) P)^(5*δ)*(U*V^2) := by
  have hU0 : 0 < U := by linarith only [hU]
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hL : 1 ≤ U*V := by nlinarith only [hU, hV]
  have hL0 : 0 < U*V := mul_pos hU0 hV0
  set M_cap : ℝ := max (U*V) P
  have hM_ge1 : 1 ≤ M_cap := hL.trans (le_max_left _ _)
  have hM_pow1 : 1 ≤ M_cap^(5*δ) := Real.one_le_rpow hM_ge1 (by positivity)
  have hFM1 : 1 ≤ F*M_cap^(5*δ) := one_le_mul_of_one_le_of_one_le hF hM_pow1
  set C_m : ℝ := 16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init
  have hCm_pos : 0 < C_m := by dsimp only [C_m]; positivity
  by_cases hPL : P ≤ U*V
  · have hZ₂ : 0 < (2*(U*V))^2/P := by positivity
    have hZ₄ : 0 < (4*(U*V))^2/P := by positivity
    have hs₂ : (U*V)^2/P ≤ (2*(U*V))^2/P :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U*V)]) hP0.le
    have hs₄ : (U*V)^2/P ≤ (4*(U*V))^2/P :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U*V)]) hP0.le
    have hi1 := havg hL hP hPL
    have hi2 := (intervalSup_mono_height (2*(U*V)) hZ hZ₂ hP0 hs₂).trans (havg (by linarith) hP (by linarith))
    have hi3 := (intervalSup_mono_height (4*(U*V)) hZ hZ₄ hP0 hs₄).trans (havg (by linarith) hP (by linarith))
    have h2p : (2*(U*V))^(1 + 5*δ) ≤ 4*(U*V)^(1 + 5*δ) := by
      rw [Real.mul_rpow (by norm_num) hL0.le]
      have h24 : (2:ℝ)^(1 + 5*δ) ≤ 4 := by
        rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_le])
      exact mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg hL0.le _)
    have h4p : (4*(U*V))^(1 + 5*δ) ≤ 16*(U*V)^(1 + 5*δ) := by
      rw [Real.mul_rpow (by norm_num) hL0.le]
      have h416 : (4:ℝ)^(1 + 5*δ) ≤ 16 := by
        rw [show (16:ℝ) = (4:ℝ)^(2:ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_le])
      exact mul_le_mul_of_nonneg_right h416 (Real.rpow_nonneg hL0.le _)
    have hLpow_M : (U*V)^(1 + 5*δ) ≤ M_cap^(5*δ)*(U*V) := by
      rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL0.le (le_max_left _ _) (by positivity)) hL0.le
    have hsum3 : IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ +
          IntervalMean.intervalSup (2*(U*V)) ((U*V)^2/P) P hZ +
          IntervalMean.intervalSup (4*(U*V)) ((U*V)^2/P) P hZ ≤
        32*C_avg*M_cap^(5*δ)*(U*V)*P := by
      have h2' : C_avg*(2*(U*V))^(1 + 5*δ)*P ≤ 4*C_avg*(U*V)^(1 + 5*δ)*P := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2p (show (0:ℝ) ≤ C_avg by positivity)) hP0.le; linarith only [this]
      have h3' : C_avg*(4*(U*V))^(1 + 5*δ)*P ≤ 16*C_avg*(U*V)^(1 + 5*δ)*P := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4p (show (0:ℝ) ≤ C_avg by positivity)) hP0.le; linarith only [this]
      have hs : C_avg*(U*V)^(1 + 5*δ)*P + 4*C_avg*(U*V)^(1 + 5*δ)*P +
          16*C_avg*(U*V)^(1 + 5*δ)*P ≤ 32*C_avg*(U*V)^(1 + 5*δ)*P := by
        have : 0 ≤ C_avg*(U*V)^(1 + 5*δ)*P := by positivity
        linarith only [this]
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow_M (show 0 ≤ 32*C_avg by positivity)) hP0.le
      linarith only [hi1, hi2, hi3, h2', h3', hs, hM]
    have hreg : 8*Real.exp (301*1000)*(1 + P/(U*V))*(U*V)*P ≤
        16*Real.exp (301*1000)*F*M_cap^(5*δ)*(U*V)*P := by
      have h1P : 1 + P/(U*V) ≤ 2 := by linarith only [(div_le_one hL0).mpr hPL]
      have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1P (show 0 ≤ 8*Real.exp (301*1000) by positivity))
        (show 0 ≤ (U*V)*P by positivity)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFM1 (show 0 ≤ 16*Real.exp (301*1000) by positivity))
        (show 0 ≤ (U*V)*P by positivity)
      exact (le_of_eq (by ring)).trans ((h0.trans_eq (by ring)).trans (h1.trans_eq (by ring)))
    have hmass_bd : firstMassBudget U V P ((U*V)^2/P) F hZ ≤ C_m*F*M_cap^(5*δ)*(U*V)*P := by
      have hfm_eq : firstMassBudget U V P ((U*V)^2/P) F hZ =
          8*Real.exp (301*1000)*(1 + P/(U*V))*(U*V)*P +
          F*(IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (2*(U*V)) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (4*(U*V)) ((U*V)^2/P) P hZ) := by
        unfold firstMassBudget; norm_num
      rw [hfm_eq]
      have hFsum := mul_le_mul_of_nonneg_left hsum3 (show (0:ℝ) ≤ F by linarith only [hF])
      have hCm_le : 16*Real.exp (301*1000) + 32*C_avg ≤ C_m := by
        dsimp only [C_m]; linarith only [show (0:ℝ) ≤ 18*(8:ℝ)^(δ/10)*C_init by positivity]
      have hcomb := mul_le_mul_of_nonneg_right hCm_le (show 0 ≤ F*M_cap^(5*δ)*(U*V)*P by positivity)
      exact (add_le_add hreg hFsum).trans ((le_of_eq (by ring)).trans (hcomb.trans_eq (by ring)))
    have hng := natural_mass (P₀ := 2*V) (by positivity) hP0
    have hm1 := mul_le_mul_of_nonneg_right hmass_bd (sq_nonneg (naturalGain (2*V) P))
    have hm2 := mul_le_mul_of_nonneg_left hng (show 0 ≤ C_m*F*M_cap^(5*δ)*(U*V) by positivity)
    have hle16 : 2*C_m*F*M_cap^(5*δ)*(U*V^2) ≤ 16*C_m*F*M_cap^(5*δ)*(U*V^2) := by
      have : 0 ≤ C_m*F*M_cap^(5*δ)*(U*V^2) := by positivity
      linarith only [this]
    exact ((hm1.trans_eq (by ring)).trans (hm2.trans_eq (by ring))).trans hle16
  · have hLP : U*V < P := lt_of_not_ge hPL
    have hZ_le_L : (U*V)^2/P ≤ U*V := by
      rw [div_le_iff₀ hP0]; nlinarith only [hLP, hL0]
    have h_each : ∀ k : ℝ, 1 ≤ k → k ≤ 4 →
        IntervalMean.intervalSup (k*(U*V)) ((U*V)^2/P) P hZ ≤
          6*(8:ℝ)^(δ/10)*C_init*M_cap^(5*δ)*P^2 := by
      intro k hk1 hk4
      have hkL : 1 ≤ k*(U*V) := one_le_mul_of_one_le_of_one_le hk1 hL
      have hstep1 := (intervalSup_mono_height (k*(U*V)) hZ hL0 hP0 hZ_le_L).trans (hinit hkL hP hL)
      have hprod : 2*(k*(U*V))*P*(U*V) ≤ 8*P^3 := by
        have h1 : k*(U*V) ≤ 4*P := by nlinarith only [hk4, hLP, hL0]
        have h2 : (U*V) ≤ P := hLP.le
        have h3 := mul_le_mul (mul_le_mul h1 le_rfl hP0.le (by positivity)) h2 hL0.le (by positivity)
        linarith only [h3, show 4*P*P*P = 4*P^3 by ring]
      have hsum : k*(U*V) + P + U*V ≤ 6*P := by nlinarith only [hk4, hLP, hL0]
      have hpow : (2*(k*(U*V))*P*(U*V))^(δ/10) ≤ (8:ℝ)^(δ/10)*M_cap^(5*δ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hprod (by positivity : 0 ≤ δ/10)
        rw [Real.mul_rpow (by norm_num) (pow_nonneg hP0.le 3), ← Real.rpow_natCast P 3,
          ← Real.rpow_mul hP0.le] at h1
        have h2 : P^(((3:ℕ):ℝ)*(δ/10)) ≤ P^(5*δ) :=
          Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith only [hδ])
        have h3 : P^(5*δ) ≤ M_cap^(5*δ) :=
          Real.rpow_le_rpow hP0.le (le_max_right _ _) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ C_init by positivity)) hsum (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 hP0.le
      exact hstep1.trans ((le_of_eq (by ring)).trans (h3.trans_eq (by ring)))
    have hi1 : IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ ≤
        6*(8:ℝ)^(δ/10)*C_init*M_cap^(5*δ)*P^2 := by
      simpa only [one_mul] using h_each 1 le_rfl (by norm_num)
    have hi2 := h_each 2 (by norm_num) (by norm_num)
    have hi3 := h_each 4 (by norm_num) le_rfl
    have hreg : 8*Real.exp (301*1000)*(1 + P/(U*V))*(U*V)*P ≤
        16*Real.exp (301*1000)*F*M_cap^(5*δ)*P^2 := by
      have h1P : (1 + P/(U*V))*(U*V) = U*V + P := by field_simp [hL0.ne']
      have h2P : (1 + P/(U*V))*(U*V)*P ≤ 2*P^2 := by
        rw [h1P]; nlinarith only [hLP, hP0]
      have h0 := mul_le_mul_of_nonneg_left h2P (show 0 ≤ 8*Real.exp (301*1000) by positivity)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFM1 (show 0 ≤ 16*Real.exp (301*1000) by positivity)) (sq_nonneg P)
      exact (le_of_eq (by ring)).trans ((h0.trans_eq (by ring)).trans (h1.trans_eq (by ring)))
    have hmass_bd : firstMassBudget U V P ((U*V)^2/P) F hZ ≤ C_m*F*M_cap^(5*δ)*P^2 := by
      have hfm_eq : firstMassBudget U V P ((U*V)^2/P) F hZ =
          8*Real.exp (301*1000)*(1 + P/(U*V))*(U*V)*P +
          F*(IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (2*(U*V)) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (4*(U*V)) ((U*V)^2/P) P hZ) := by
        unfold firstMassBudget; norm_num
      rw [hfm_eq]
      have hFsum : F*(IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (2*(U*V)) ((U*V)^2/P) P hZ +
            IntervalMean.intervalSup (4*(U*V)) ((U*V)^2/P) P hZ) ≤
          18*(8:ℝ)^(δ/10)*C_init*F*M_cap^(5*δ)*P^2 := by
        have hsum3 : IntervalMean.intervalSup (U*V) ((U*V)^2/P) P hZ +
              IntervalMean.intervalSup (2*(U*V)) ((U*V)^2/P) P hZ +
              IntervalMean.intervalSup (4*(U*V)) ((U*V)^2/P) P hZ ≤
            18*(8:ℝ)^(δ/10)*C_init*M_cap^(5*δ)*P^2 := by linarith only [hi1, hi2, hi3]
        have h3 := mul_le_mul_of_nonneg_left hsum3 (show (0:ℝ) ≤ F by linarith only [hF])
        exact h3.trans_eq (by ring)
      have hCm_le : 16*Real.exp (301*1000) + 18*(8:ℝ)^(δ/10)*C_init ≤ C_m := by
        dsimp only [C_m]; linarith only [show (0:ℝ) ≤ 32*C_avg by positivity]
      have hcomb := mul_le_mul_of_nonneg_right hCm_le (show 0 ≤ F*M_cap^(5*δ)*P^2 by positivity)
      linarith only [hreg, hFsum, hcomb]
    have h2V_le : 2*V ≤ P := (by nlinarith only [hU, hV] : 2*V ≤ U*V).trans hLP.le
    have hng : naturalGain (2*V) P = (2*V/P)^2 := by
      unfold naturalGain
      exact min_eq_right (pow_le_one₀ (by positivity) ((div_le_one hP0).mpr h2V_le))
    have hP2_ng : P^2*naturalGain (2*V) P^2 ≤ 16*(U*V^2) := by
      rw [hng]
      have heq : P^2*((2*V/P)^2)^2 = 16*V^4/P^2 := by field_simp [hP0.ne']; ring
      rw [heq]
      have hden : U^2*V^2 ≤ P^2 := by
        have := pow_le_pow_left₀ hL0.le hLP.le 2
        linarith only [this, show (U*V)^2 = U^2*V^2 by ring]
      have h1 : 16*V^4/P^2 ≤ 16*V^2/U^2 := by
        have h0 := div_le_div_of_nonneg_left (show 0 ≤ 16*V^4 by positivity) (by positivity) hden
        refine h0.trans_eq ?_; field_simp [hU0.ne', hV0.ne']
      have h2 : 16*V^2/U^2 ≤ 16*(U*V^2) := by
        rw [div_le_iff₀ (sq_pos_of_pos hU0)]
        have hU2 : 4 ≤ U^2 := by nlinarith only [hU]
        have hU3 : 1 ≤ U^3 := by nlinarith only [hU, hU2]
        nlinarith only [hU3, sq_nonneg V]
      exact h1.trans h2
    have hm1 := mul_le_mul_of_nonneg_right hmass_bd (sq_nonneg (naturalGain (2*V) P))
    have hm2 := mul_le_mul_of_nonneg_left hP2_ng (show 0 ≤ C_m*F*M_cap^(5*δ) by positivity)
    exact (hm1.trans_eq (by ring)).trans (hm2.trans_eq (by ring))

set_option maxHeartbeats 2600000 in
private lemma geometryCost_sq_R {δ C_init C_avg U V R P W Y F E : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 1/100) (hCi : 1 ≤ C_init) (hCa : 1 ≤ C_avg)
    (hinit : ∀ {L' P' Y' : ℝ}, 1 ≤ L' → 1 ≤ P' → (hY' : 1 ≤ Y') →
      IntervalMean.intervalSup L' Y' P' (zero_lt_one.trans_le hY') ≤
        C_init*(2*L'*P'*Y')^(δ/10)*P'*(L' + P' + Y'))
    (havg : ∀ {L' P' : ℝ} (hL' : 1 ≤ L') (hP' : 1 ≤ P'), P' ≤ L' →
      IntervalMean.intervalSup L' (L'^2/P') P'
          (div_pos (pow_pos (zero_lt_one.trans_le hL') 2) (zero_lt_one.trans_le hP')) ≤
        C_avg*L'^(1 + 5*δ)*P')
    (hU : 2 ≤ U) (hV : 1 ≤ V) (hR : 1 ≤ R) (hP : 1 ≤ P) (hW : 1 ≤ W) (hY : 1 ≤ Y)
    (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2*Real.pi^2*fixedSourceCost 0 (2*V*R/R) P *
      geometryCost U V P W (R/(2*Real.pi)) R Y F E (by positivity))^2 ≤
    (4*Real.pi^4*(Real.exp (1000*1000))^2 *
      (6144*10000 + 768*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8) *
        (16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init))) *
      F*(max (U*V) P)^(5*δ)*(1 + Real.log (2*Y))^2 *
      correctedKSq U V W R R*E := by
  have hU0 : 0 < U := by linarith only [hU]
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hL : 1 ≤ U*V := by nlinarith only [hU, hV]
  have hL0 : 0 < U*V := mul_pos hU0 hV0
  have hZ : 0 < (U*V)^2/P := by positivity
  have hlog : 1 ≤ 1 + Real.log (2*Y) := by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*Y by linarith only [hY])]
  have hlog2 : 1 ≤ (1 + Real.log (2*Y))^2 := by nlinarith only [hlog]
  have hP0_eq : 2*V*R/R = 2*V := mul_div_cancel_right₀ (2*V) hR0.ne'
  set M_cap : ℝ := max (U*V) P
  have hM_ge1 : 1 ≤ M_cap := hL.trans (le_max_left _ _)
  have hM_pow1 : 1 ≤ M_cap^(5*δ) := Real.one_le_rpow hM_ge1 (by positivity)
  have hFM1 : 1 ≤ F*M_cap^(5*δ) := one_le_mul_of_one_le_of_one_le hF hM_pow1
  have hG_ge1 : 1 ≤ diGain (U*V) V (R/(2*Real.pi)) W := le_max_left _ _
  have hG_le : diGain (U*V) V (R/(2*Real.pi)) W ≤ diGain (U*V) V R W := by
    unfold diGain
    apply max_le_max_left 1
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ hV0.le) (by positivity)
    have hpi : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
    exact pow_le_pow_left₀ (by positivity) (div_le_self hR0.le hpi) 2
  have hgain_K : (R^2*U^2*V^2)*(1 + W/(U*V)) *
        diGain (U*V) V (R/(2*Real.pi)) W^2 ≤
      3*correctedKSq U V W R R := by
    have h0 := diGain_sq_mul_le hU0 hV0 hW0 hR0 hR0
    have hsq := pow_le_pow_left₀ (diGain_nonneg _ _ _ _) hG_le 2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (by linarith only [h0, show R*R*U^2*V^2 = R^2*U^2*V^2 by ring])
  have hbase_K : R^2*U^2*V^2*(1 + W/(U*V)) ≤ 3*correctedKSq U V W R R := by
    have h1 : 1 ≤ diGain (U*V) V (R/(2*Real.pi)) W^2 := by nlinarith only [hG_ge1]
    exact (le_mul_of_one_le_right (by positivity) h1).trans hgain_K
  have hK_nn : 0 ≤ correctedKSq U V W R R := correctedKSq_nonneg hU0.le hV0.le hW0.le hR0.le hR0.le
  have hGsq : geometryCost U V P W (R/(2*Real.pi)) R Y F E hZ^2 ≤
      512*10000*R^2*U^2*(V*P)*((1 + P/(U*V))*(1 + W/(U*V)))*E +
      16*(Real.exp 200)^2*(1 + Real.log (2*Y))^2 *
        diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U *
        firstMassBudget U V P ((U*V)^2/P) F hZ *
        (Real.exp (301*1000) + (10:ℝ)^8)*(1 + W/(U*V))*E := by
    let H := holomorphicSourceBudget U V P W R E
    let S := familyCost U V W (R/(2*Real.pi)) R Y 1 (firstMassBudget U V P ((U*V)^2/P) F hZ) E
    have hs : (H + S)^2 ≤ 2*H^2 + 2*S^2 := by nlinarith [sq_nonneg (H - S)]
    have hmass := firstMassBudget_nonneg hU0 hV0 hP0 hZ (by linarith only [hF])
    have hHsq : 2*H^2 =
        512*10000*R^2*U^2*(V*P)*((1 + P/(U*V))*(1 + W/(U*V)))*E := by
      dsimp only [H, holomorphicSourceBudget]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hV0 hP0).le,
        Real.sq_sqrt (show 0 ≤ (1 + P/(U*V))*(1 + W/(U*V)) by positivity),
        Real.sq_sqrt hE]
      ring
    have hSsq : 2*S^2 =
        16*(Real.exp 200)^2*(1 + Real.log (2*Y))^2 *
          diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U *
          firstMassBudget U V P ((U*V)^2/P) F hZ *
          (Real.exp (301*1000) + (10:ℝ)^8)*(1 + W/(U*V))*E := by
      dsimp only [S, familyCost]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_one, mul_pow,
        Real.sq_sqrt (show 0 ≤ 2*R^2*U*firstMassBudget U V P ((U*V)^2/P) F hZ by positivity),
        Real.sq_sqrt (show 0 ≤ (Real.exp (301*1000) + (10:ℝ)^8)*(1 + W/(U*V))*E by positivity)]
      ring
    change (H + S)^2 ≤ _
    rw [← hHsq, ← hSsq]
    exact hs
  set C_m : ℝ := 16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init
  have hCm_pos : 0 < C_m := by dsimp only [C_m]; positivity
  have hP_holo : P*naturalGain (2*V) P^2*(1 + P/(U*V)) ≤ 4*V := by
    by_cases hPL : P ≤ U*V
    · have h1 : P*naturalGain (2*V) P^2 ≤ 2*V := natural_mass (by positivity) hP0
      have h2 : 1 + P/(U*V) ≤ 2 := by linarith only [(div_le_one hL0).mpr hPL]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [h3]
    · have hLP : U*V < P := lt_of_not_ge hPL
      have h2V_le : 2*V ≤ P := (by nlinarith only [hU, hV] : 2*V ≤ U*V).trans hLP.le
      have hng : naturalGain (2*V) P = (2*V/P)^2 := by
        unfold naturalGain
        exact min_eq_right (pow_le_one₀ (by positivity) ((div_le_one hP0).mpr h2V_le))
      have h1P : 1 + P/(U*V) ≤ 2*(P/(U*V)) := by
        have : 1 ≤ P/(U*V) := (one_le_div hL0).mpr hLP.le
        linarith only [this]
      rw [hng]
      have hstep : P*((2*V/P)^2)^2*(1 + P/(U*V)) ≤ 32*V^3/(U*P^2) := by
        have h0 := mul_le_mul_of_nonneg_left h1P (show 0 ≤ P*((2*V/P)^2)^2 by positivity)
        refine h0.trans_eq ?_; field_simp [hU0.ne', hV0.ne', hP0.ne']; ring
      have hden : U^2*V^2 ≤ P^2 := by
        have := pow_le_pow_left₀ hL0.le hLP.le 2
        linarith only [this, show (U*V)^2 = U^2*V^2 by ring]
      have hstep2 : 32*V^3/(U*P^2) ≤ 32*V/U^3 := by
        have h0 := div_le_div_of_nonneg_left (show 0 ≤ 32*V^3 by positivity)
          (show 0 < U*(U^2*V^2) by positivity) (mul_le_mul_of_nonneg_left hden hU0.le)
        refine h0.trans_eq ?_; field_simp [hU0.ne', hV0.ne']
      have hU2 : 4 ≤ U^2 := by nlinarith only [hU]
      have hU3 : 8 ≤ U^3 := by nlinarith only [hU, hU2]
      have hstep3 : 32*V/U^3 ≤ 4*V := by rw [div_le_iff₀ (pow_pos hU0 3)]; nlinarith only [hU3, hV0]
      exact hstep.trans (hstep2.trans hstep3)
  have hP_spec : firstMassBudget U V P ((U*V)^2/P) F hZ*naturalGain (2*V) P^2 ≤
      16*C_m*F*M_cap^(5*δ)*(U*V^2) :=
    firstMassBudget_naturalGain_sq_le hδ hδ_le hCi hCa hinit havg hU hV hP hF hZ

  have hKsrc_sq : (2*Real.pi^2*fixedSourceCost 0 (2*V*R/R) P)^2 =
      4*Real.pi^4*(Real.exp (1000*1000))^2*naturalGain (2*V) P^2 := by
    rw [hP0_eq, fixedSourceCost_zero]
    have hexp : Real.exp (1000*1000) = Real.exp (10^6) := by norm_num
    rw [hexp]; ring_nf
  rw [mul_pow, hKsrc_sq]
  refine (mul_le_mul_of_nonneg_left hGsq (by positivity)).trans ?_
  have hT1 : naturalGain (2*V) P^2 *
        (512*10000*R^2*U^2*(V*P)*((1 + P/(U*V))*(1 + W/(U*V)))*E) ≤
      (6144*10000)*F*M_cap^(5*δ)*(1 + Real.log (2*Y))^2*correctedKSq U V W R R*E := by
    have hre : naturalGain (2*V) P^2 *
          (512*10000*R^2*U^2*(V*P)*((1 + P/(U*V))*(1 + W/(U*V)))*E) =
        512*10000*(P*naturalGain (2*V) P^2*(1 + P/(U*V))) *
          (R^2*U^2*V*(1 + W/(U*V))*E) := by ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_holo (by norm_num : (0:ℝ) ≤ 512*10000))
      (show 0 ≤ R^2*U^2*V*(1 + W/(U*V))*E by positivity)
    have h2 : 512*10000*(4*V)*(R^2*U^2*V*(1 + W/(U*V))*E) =
        2048*10000*(R^2*U^2*V^2*(1 + W/(U*V)))*E := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_K (by norm_num : (0:ℝ) ≤ 2048*10000)) hE
    have h4 : 1 ≤ F*M_cap^(5*δ)*(1 + Real.log (2*Y))^2 := one_le_mul_of_one_le_of_one_le hFM1 hlog2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (6144*10000)*correctedKSq U V W R R*E by positivity)
    linarith only [h1, h3, h5]
  have hT2 : naturalGain (2*V) P^2 *
        (16*(Real.exp 200)^2*(1 + Real.log (2*Y))^2 *
          diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U *
          firstMassBudget U V P ((U*V)^2/P) F hZ *
          (Real.exp (301*1000) + (10:ℝ)^8)*(1 + W/(U*V))*E) ≤
      (768*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*C_m) *
        F*M_cap^(5*δ)*(1 + Real.log (2*Y))^2*correctedKSq U V W R R*E := by
    have hre : naturalGain (2*V) P^2 *
          (16*(Real.exp 200)^2*(1 + Real.log (2*Y))^2 *
            diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U *
            firstMassBudget U V P ((U*V)^2/P) F hZ *
            (Real.exp (301*1000) + (10:ℝ)^8)*(1 + W/(U*V))*E) =
        (16*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*(1 + Real.log (2*Y))^2 *
          diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U*(1 + W/(U*V))*E) *
          (firstMassBudget U V P ((U*V)^2/P) F hZ*naturalGain (2*V) P^2) := by ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hP_spec
      (show 0 ≤ 16*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*(1 + Real.log (2*Y))^2 *
        diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U*(1 + W/(U*V))*E by
          have := diGain_nonneg (U*V) V (R/(2*Real.pi)) W; positivity)
    have h2 : (16*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*(1 + Real.log (2*Y))^2 *
          diGain (U*V) V (R/(2*Real.pi)) W^2*R^2*U*(1 + W/(U*V))*E) *
          (16*C_m*F*M_cap^(5*δ)*(U*V^2)) =
        (256*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*C_m *
          F*M_cap^(5*δ)*(1 + Real.log (2*Y))^2*E) *
          ((R^2*U^2*V^2)*(1 + W/(U*V))*diGain (U*V) V (R/(2*Real.pi)) W^2) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hgain_K
      (show 0 ≤ 256*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8)*C_m *
        F*M_cap^(5*δ)*(1 + Real.log (2*Y))^2*E by positivity)
    exact h1.trans (h3.trans_eq (by ring))
  have hsum := add_le_add hT1 hT2
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4*Real.pi^4*(Real.exp (1000*1000))^2 by positivity)
  refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
  · ring
  · dsimp only [C_m, M_cap]; ring

set_option maxHeartbeats 2600000 in
private lemma fouvry_di_S_term {η C_init C_avg K_div x R U V W E : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1/100) (hCi1 : 1 ≤ C_init) (hCa1 : 1 ≤ C_avg) (hKdiv1 : 1 ≤ K_div)
    (hinit : ∀ {L' P' Y' : ℝ}, 1 ≤ L' → 1 ≤ P' → (hY' : 1 ≤ Y') →
      IntervalMean.intervalSup L' Y' P' (zero_lt_one.trans_le hY') ≤
        C_init*(2*L'*P'*Y')^((η/100)/10)*P'*(L' + P' + Y'))
    (havg : ∀ {L' P' : ℝ} (hL' : 1 ≤ L') (hP' : 1 ≤ P'), P' ≤ L' →
      IntervalMean.intervalSup L' (L'^2/P') P'
          (div_pos (pow_pos (zero_lt_one.trans_le hL') 2) (zero_lt_one.trans_le hP')) ≤
        C_avg*L'^(1 + 5*(η/100))*P')
    (hx_M0 : (ClassicalDI.M0:ℝ)^((1:ℝ)/4) ≤ x) (hx16 : 16 ≤ x)
    (hU : 2 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (hRX : R ≤ x^(3:ℕ)) (hUX : U ≤ x^(3:ℕ)) (hVX : V ≤ x^(3:ℕ))
    (hE : 0 ≤ E)
    (hYlo : ∀ j ∈ Finset.range (secondHRoundIndex (completionHeight spectralLoss x V R R) + 1),
      100*Real.exp 6 ≤ sourceWindowY U V R (secondHWindowScale j) W) :
    let δ : ℝ := η/100
    let C_src : ℝ := 4*Real.pi^4*(Real.exp (1000*1000))^2 *
      (6144*10000 + 768*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8) *
        (16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init))
    let K_log : ℝ := 1 + 60/η
    let C_spec : ℝ := 4*(21*K_log)^2*C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2
    let J : ℕ := secondHRoundIndex (completionHeight spectralLoss x V R R)
    let F : ℝ := K_div*x^(3*η/10)
    (2 * ∑ j ∈ Finset.range (J + 1),
      2*Real.pi^2*fixedSourceCost 0 (2*V*R/R) (secondHWindowScale j) *
        geometryCost U V (secondHWindowScale j) W (R/(2*Real.pi)) R
          (sourceWindowY U V R (secondHWindowScale j) W) F E
          (div_pos (sq_pos_of_pos (mul_pos (by linarith only [hU]) (zero_lt_one.trans_le hV)))
            (zero_lt_one.trans_le (secondHWindowScale_one_le j))))^2 ≤
      C_spec*x^η*correctedKSq U V W R R*E := by
  intro δ C_src K_log C_spec J F
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1/100 := by dsimp only [δ]; linarith only [hη_le]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hU0 : 0 < U := by linarith only [hU]
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hF1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hKdiv1 (Real.one_le_rpow hx1 (by positivity))
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogx_pow : 1 + Real.log x ≤ K_log*x^(η/60) := by
    have h0 := one_add_log_le_rpow (a := η/60) (by positivity) hx1
    have h1 : 1 + 1/(η/60) = K_log := by dsimp only [K_log]; field_simp [hη.ne']
    rwa [h1] at h0
  let fJ : ℕ → ℝ := fun j =>
    2*Real.pi^2*fixedSourceCost 0 (2*V*R/R) (secondHWindowScale j) *
      geometryCost U V (secondHWindowScale j) W (R/(2*Real.pi)) R
        (sourceWindowY U V R (secondHWindowScale j) W) F E
        (by have hp := secondHWindowScale_one_le j; positivity)
  change (2 * ∑ j ∈ Finset.range (J + 1), fJ j)^2 ≤ _
  have hJ_bd : ((J + 1:ℕ):ℝ) ≤ 21*K_log*x^(η/60) := by
    have hH_ge1 : 1 ≤ completionHeight spectralLoss x V R R :=
      (by norm_num : (1:ℝ) ≤ 2).trans (completionHeight_ge_two hx1 (by norm_num [spectralLoss]))
    have hH_le : completionHeight spectralLoss x V R R ≤ x^(10:ℕ) :=
      completionHeight_cap_M0 hx_M0 hV hR hR hVX hRX
    have h1 := secondHRoundIndex_log_bound hH_ge1
    have h2 := Real.log_le_log (zero_lt_one.trans_le hH_ge1) hH_le
    rw [Real.log_pow] at h2; push_cast at h2
    have h3 : 1 + 2*Real.log (completionHeight spectralLoss x V R R) ≤ 21*(1 + Real.log x) := by linarith only [h2, hlogx_nn]
    exact (h1.trans h3).trans ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
  have hcs : (2 * ∑ j ∈ Finset.range (J + 1), fJ j)^2 ≤ 4*((J + 1:ℕ):ℝ) * ∑ j ∈ Finset.range (J + 1), fJ j^2 := by
    have h0 := sq_sum_le_card_mul_sum_sq (s := Finset.range (J + 1)) (f := fJ)
    rw [Finset.card_range] at h0
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 4)
    linarith only [this]
  have hper_j : ∀ j ∈ Finset.range (J + 1),
      fJ j^2 ≤ C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
        x^(3*η/10 + 30*δ + 2*(η/60))*correctedKSq U V W R R*E := by
    intro j hj
    have hPj : 1 ≤ secondHWindowScale j := secondHWindowScale_one_le j
    have hYj : 1 ≤ sourceWindowY U V R (secondHWindowScale j) W :=
      typeISecondCSource_window_one (hYlo j hj)
    have hsq := geometryCost_sq_R hδ hδ_le hCi1 hCa1 hinit havg hU hV hR hPj hW hYj hF1 hE
    have hP_cap : secondHWindowScale j ≤ 15*x^(6:ℕ) := by
      have h1 := FouvryCells.window_bound hx1 hR hV j hj
      have hsp : x^spectralLoss ≤ x := by
        conv_rhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [spectralLoss])
      have h2 : x^spectralLoss*V ≤ x^(6:ℕ) := by
        have := mul_le_mul hsp hVX hV0.le hx0.le
        have hx46 : x^(4:ℕ) ≤ x^(6:ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
        linarith only [this, hx46, show x*x^(3:ℕ) = x^(4:ℕ) by ring]
      linarith only [h1, h2]
    have hUV_cap : U*V ≤ 15*x^(6:ℕ) := by
      have := mul_le_mul hUX hVX hV0.le (pow_nonneg hx0.le 3)
      linarith only [this, show x^(3:ℕ)*x^(3:ℕ) = x^(6:ℕ) by ring, pow_nonneg hx0.le 6]
    have hM_pow : (max (U*V) (secondHWindowScale j))^(5*δ) ≤ (15:ℝ)^(5*δ)*x^(30*δ) := by
      have hmax : max (U*V) (secondHWindowScale j) ≤ 15*x^(6:ℕ) := max_le hUV_cap hP_cap
      refine (Real.rpow_le_rpow (by positivity) hmax (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hx0.le 6), ← Real.rpow_natCast x 6, ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    have hY_log : (1 + Real.log (2*sourceWindowY U V R (secondHWindowScale j) W))^2 ≤
        (9*K_log)^2*x^(2*(η/60)) := by
      have hY_le : 2*sourceWindowY U V R (secondHWindowScale j) W ≤ x^(9:ℕ) := by
        unfold sourceWindowY
        have hden : 2 ≤ 2*Real.pi*Real.sqrt (secondHWindowScale j*W) := by
          have hsq1 : 1 ≤ Real.sqrt (secondHWindowScale j*W) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            nlinarith only [hPj, hW]
          nlinarith only [Real.pi_gt_three, hsq1]
        have hnum : 2*(V*R*Real.sqrt U) ≤ 2*(x^(3:ℕ)*x^(3:ℕ)*x^(2:ℕ)) := by
          have hrtU : Real.sqrt U ≤ x^(2:ℕ) := by
            rw [Real.sqrt_le_left (sq_nonneg x)]
            exact hUX.trans (by have := pow_le_pow_right₀ hx1 (show 3 ≤ 4 by norm_num); linarith only [this, show (x^(2:ℕ))^2 = x^(4:ℕ) by ring])
          have h1 := mul_le_mul (mul_le_mul hVX hRX hR0.le (pow_nonneg hx0.le 3)) hrtU (Real.sqrt_nonneg U) (by positivity)
          linarith only [h1]
        have hdiv : 2*(V*R*Real.sqrt U/(2*Real.pi*Real.sqrt (secondHWindowScale j*W))) ≤
            x^(3:ℕ)*x^(3:ℕ)*x^(2:ℕ) := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left hden (show 0 ≤ x^(3:ℕ)*x^(3:ℕ)*x^(2:ℕ) by positivity)
          linarith only [hnum, this]
        have hx89 : x^(8:ℕ) ≤ x^(9:ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
        linarith only [hdiv, hx89, show x^(3:ℕ)*x^(3:ℕ)*x^(2:ℕ) = x^(8:ℕ) by ring]
      have hl := Real.log_le_log (by positivity) hY_le
      rw [Real.log_pow] at hl; push_cast at hl
      have h1 : 1 + Real.log (2*sourceWindowY U V R (secondHWindowScale j) W) ≤ (9*K_log)*x^(η/60) :=
        (by linarith only [hl, hlogx_nn] : _ ≤ 9*(1 + Real.log x)).trans
          ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
      have h2 := pow_le_pow_left₀ (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*sourceWindowY U V R (secondHWindowScale j) W by linarith only [hYj])]) h1 2
      refine h2.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (x^(η/60)) 2, ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    have hCsrc_nn : 0 ≤ C_src := by dsimp only [C_src]; positivity
    have hprod := mul_le_mul hM_pow hY_log (sq_nonneg _) (by positivity)
    have hprod' := mul_le_mul_of_nonneg_left hprod (mul_nonneg hCsrc_nn (show (0:ℝ) ≤ F by linarith only [hF1]))
    have hprod'' := mul_le_mul_of_nonneg_right hprod'
      (mul_nonneg (correctedKSq_nonneg hU0.le hV0.le hW0.le hR0.le hR0.le) hE)
    have hxsum : x^(3*η/10)*x^(30*δ)*x^(2*(η/60)) =
        x^(3*η/10 + 30*δ + 2*(η/60)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have hrew : C_src*F*(max (U*V) (secondHWindowScale j))^(5*δ) *
          (1 + Real.log (2*sourceWindowY U V R (secondHWindowScale j) W))^2 *
          correctedKSq U V W R R*E =
        C_src*F*((max (U*V) (secondHWindowScale j))^(5*δ) *
          (1 + Real.log (2*sourceWindowY U V R (secondHWindowScale j) W))^2) *
          (correctedKSq U V W R R*E) := by ring
    refine hsq.trans (le_trans (le_of_eq hrew) (hprod''.trans_eq ?_))
    dsimp only [F]
    calc C_src*(K_div*x^(3*η/10)) *
          ((15:ℝ)^(5*δ)*x^(30*δ)*((9*K_log)^2*x^(2*(η/60)))) *
          (correctedKSq U V W R R*E)
        = C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
            (x^(3*η/10)*x^(30*δ)*x^(2*(η/60)))*correctedKSq U V W R R*E := by ring
      _ = _ := by rw [hxsum]
  have hsum_j := (Finset.sum_le_sum hper_j).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hS1 := hcs.trans (mul_le_mul_of_nonneg_left hsum_j (by positivity))
  have hJ2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_bd 2
  rw [mul_pow, ← Real.rpow_natCast (x^(η/60)) 2, ← Real.rpow_mul hx0.le] at hJ2
  have hx_tot : x^(η/60*((2:ℕ):ℝ))*x^(3*η/10 + 30*δ + 2*(η/60)) ≤ x^η := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [δ]; push_cast; linarith only [hη])
  have hS2 : 4*((J + 1:ℕ):ℝ)*(((J + 1:ℕ):ℝ) *
        (C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
          x^(3*η/10 + 30*δ + 2*(η/60))*correctedKSq U V W R R*E)) ≤
      C_spec*x^η*correctedKSq U V W R R*E := by
    have hre : 4*((J + 1:ℕ):ℝ)*(((J + 1:ℕ):ℝ) *
          (C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
            x^(3*η/10 + 30*δ + 2*(η/60))*correctedKSq U V W R R*E)) =
        ((J + 1:ℕ):ℝ)^2*(4*C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
          x^(3*η/10 + 30*δ + 2*(η/60))*correctedKSq U V W R R*E) := by ring
    rw [hre]
    have hCsrc_nn : 0 ≤ C_src := by dsimp only [C_src]; positivity
    have hKlog_nn : 0 ≤ K_log := by dsimp only [K_log]; positivity
    have hK_nn : 0 ≤ correctedKSq U V W R R := correctedKSq_nonneg hU0.le hV0.le hW0.le hR0.le hR0.le
    have hm1 := mul_le_mul_of_nonneg_right hJ2
      (show 0 ≤ 4*C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2 *
        x^(3*η/10 + 30*δ + 2*(η/60))*correctedKSq U V W R R*E by positivity)
    have hCspec_nn : 0 ≤ C_spec := by dsimp only [C_spec]; positivity
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_tot hCspec_nn) (mul_nonneg hK_nn hE)
    refine hm1.trans (le_trans (le_of_eq ?_) (hm2.trans_eq ?_))
    · dsimp only [C_spec]; ring
    · ring
  exact hS1.trans hS2

set_option maxHeartbeats 2600000 in
theorem fouvry_di_theorem12 {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1/100) :
    ∃ (X₀ C_DI:ℝ), 16 ≤ X₀ ∧ 0 < C_DI ∧
      ∀ (x R U V W:ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
        X₀ ≤ x → 2 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ R →
        R ≤ x^(3:ℕ) → U ≤ x^(3:ℕ) → V ≤ x^(3:ℕ) → W ≤ x^(3:ℕ) →
        (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight spectralLoss x V R R) + 1),
          100*Real.exp 6 ≤ sourceWindowY U V R (secondHWindowScale j) W) →
        ‖∑ u ∈ FactorRow.diNaturalWindow U,
          ∑ v ∈ FactorRow.diNaturalWindow V,
          ∑ k ∈ FactorRow.diNaturalWindow W,
            B u v (FouvryCells.diSign negative k) *
              FactorRow.diNaturalKernel (FouvryCells.spectralWeight R) R u v
                (FouvryCells.diSign negative k)‖^2 ≤
          C_DI*x^η *
            correctedKSq U V W R R *
            (∑ u ∈ FactorRow.diNaturalWindow U,
              ∑ v ∈ FactorRow.diNaturalWindow V,
              ∑ k ∈ FactorRow.diNaturalWindow W,
                ‖B u v (FouvryCells.diSign negative k)‖^2) := by
  set δ : ℝ := η/100
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1/100 := by dsimp only [δ]; linarith only [hη_le]
  obtain ⟨C_init, hCi1, hinit⟩ := interval_initial_bound_gen hδ
  obtain ⟨C_avg, hCa1, havg⟩ := interval_average_bound_gen hδ hδ_le
  obtain ⟨C_div, hCdiv_pos, hτ_bd⟩ := FactorRow.divisor_bound (η/20) (by positivity)
  set K_div : ℝ := max 1 (C_div*(4:ℝ)^(η/20))
  set C_src : ℝ := 4*Real.pi^4*(Real.exp (1000*1000))^2 *
    (6144*10000 + 768*(Real.exp 200)^2*(Real.exp (301*1000) + (10:ℝ)^8) *
      (16*Real.exp (301*1000) + 32*C_avg + 18*(8:ℝ)^(δ/10)*C_init))
  set K_log : ℝ := 1 + 60/η
  set C_zero : ℝ := 32*10000*(4*K_log)^3*(5*K_log)^3
  set C_spec : ℝ := 4*(21*K_log)^2*C_src*K_div*(15:ℝ)^(5*δ)*(9*K_log)^2
  set C_DI : ℝ := 3*(C_zero + C_spec + 1)
  set X₀ : ℝ := max 16 ((ClassicalDI.M0:ℝ)^((1:ℝ)/4))
  have hC_DI_pos : 0 < C_DI := by dsimp only [C_DI, C_zero, C_spec, C_src, K_log, K_div]; positivity
  refine ⟨X₀, C_DI, le_max_left _ _, hC_DI_pos, ?_⟩
  intro x R U V W negative B hx hU hV hW hR hRX hUX hVX hWX hYlo
  have hx_M0 : (ClassicalDI.M0:ℝ)^((1:ℝ)/4) ≤ x := (le_max_right _ _).trans hx
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hU0 : 0 < U := by linarith only [hU]
  have hU1 : 1 < U := by linarith only [hU]
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  rw [← FouvryCells.spectral_block hR0 U V W negative B,
    ← FouvryCells.spectral_mass U V W negative B]
  set J : ℕ := secondHRoundIndex (completionHeight spectralLoss x V R R)
  set E : ℝ := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negative W) (fun u v w => B u v w)
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _

  set F : ℝ := K_div*x^(3*η/10)
  have hF1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hx1 (by positivity))
  have hdiv : ∀ l : ℕ+, U*V ≤ (l:ℝ) → (l:ℝ) ≤ 4*(U*V) → ((l:ℕ).divisors.card:ℝ) ≤ F := by
    intro l _ hl_le
    have hUV_le : U*V ≤ x^(6:ℕ) := by
      have := mul_le_mul hUX hVX hV0.le (pow_nonneg hx0.le 3)
      linarith only [this, show x^(3:ℕ)*x^(3:ℕ) = x^(6:ℕ) by ring]
    have hl_x : (l:ℝ) ≤ 4*x^(6:ℕ) := hl_le.trans (by linarith only [hUV_le])
    have h0 : ((l:ℕ).divisors.card:ℝ) ≤ C_div*((l:ℕ):ℝ)^(η/20) := by
      exact hτ_bd l.val l.pos
    have h1 : ((l:ℕ):ℝ)^(η/20) ≤ (4:ℝ)^(η/20)*x^(3*η/10) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hl_x (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hx0.le 6), ← Real.rpow_natCast x 6, ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    have h2 : ((l:ℕ).divisors.card:ℝ) ≤ (C_div*(4:ℝ)^(η/20))*x^(3*η/10) :=
      h0.trans ((mul_le_mul_of_nonneg_left h1 hCdiv_pos.le).trans_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hx0.le _))

  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) : U ≤ (u:ℝ) ∧ (u:ℝ) ≤ 2*U :=
    frequencyWindow_bounds hU0.le (Finset.mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) : V ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*V :=
    frequencyWindow_bounds hV0.le (Finset.mem_subtype.mp hv)
  have ht := rounded_compact_tail_M0 hx_M0 hR hRX hR hRX hUX hVX hWX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negative hW0.le) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at ht
  have hz_sq := signed_zero_norm_sq_le DICutoff.order hR0.le hR0 hU1.le hV (show 1 ≤ 2*W by linarith only [hW])
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats R)
    (sharedShortSignedWindow negative W) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith only [hV])⟩)
    (sharedShortSignedWindow_ne_zero negative W)
    (fun w hw => (sharedShortSignedWindow_bounds negative hW0.le w hw).2) (fun u v w => B u v w)
  let Z := signedZeroBudget R U V W E
  let fJ : ℕ → ℝ := fun j =>
    2*Real.pi^2*fixedSourceCost 0 (2*V*R/R) (secondHWindowScale j) *
      geometryCost U V (secondHWindowScale j) W (R/(2*Real.pi)) R
        (sourceWindowY U V R (secondHWindowScale j) W) F E
        (by have hp := secondHWindowScale_one_le j; positivity)
  let S := 2 * ∑ j ∈ Finset.range (J + 1), fJ j
  let T := x^(-90:ℝ)*Real.sqrt E
  have hS_bd : ‖∑ negativeH : Bool, ∑ j ∈ Finset.range (J + 1),
      sharedShortJointSignedBlock R R (secondHWindowScale j) W U V negativeH negative B‖ ≤ S := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
    have h1 : ∀ negativeH : Bool, (∑ j ∈ Finset.range (J + 1),
        ‖sharedShortJointSignedBlock R R (secondHWindowScale j) W U V negativeH negative B‖) ≤
        ∑ j ∈ Finset.range (J + 1), fJ j := fun negativeH =>
      Finset.sum_le_sum fun j hj => physical_signed_source_bound_gen hU1 hV0 hR0 hR0
        (zero_lt_one.trans_le (secondHWindowScale_one_le j)) hW0 (hYlo j hj) rfl
        negativeH negative B (by linarith only [hF1]) hdiv
    refine (Finset.sum_le_sum fun b _ => h1 b).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, S]
  have hnorm_le : ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) R R (typeISecondWindowPNats U)
      (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats R) (fun u v w => B u v w)‖ ≤ Z + S + T := by
    rw [sharedShortPhysicalBlock_signed_rounded_decomposition R R W U V negative J]
    exact norm_add₃_le.trans (add_le_add (add_le_add (Real.le_sqrt_of_sq_le hz_sq) hS_bd) ht)
  have hsq3 : ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) R R (typeISecondWindowPNats U)
      (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats R) (fun u v w => B u v w)‖^2 ≤ 3*(Z^2 + S^2 + T^2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2 : (Z + S + T)^2 ≤ 3*(Z^2 + S^2 + T^2) := by
      nlinarith [sq_nonneg (Z - S), sq_nonneg (Z - T), sq_nonneg (S - T)]
    exact h1.trans h2

  have hlogx_pow : 1 + Real.log x ≤ K_log*x^(η/60) := by
    have h0 := one_add_log_le_rpow (a := η/60) (by positivity) hx1
    have h1 : 1 + 1/(η/60) = K_log := by dsimp only [K_log]; field_simp [hη.ne']
    rwa [h1] at h0
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hK_ge1 : 1 ≤ correctedKSq U V W R R := by
    unfold correctedKSq
    have hR2 : 1 ≤ R^2 := by nlinarith only [hR]
    have hRW : 1 ≤ R^2*W := by nlinarith only [hR2, hW]
    have h1 : 1 ≤ R^2*W*U := by nlinarith only [hRW, hU]
    have h2 : 0 ≤ R*V*(U*V + W)*(R + R*U) + R^2*R*V*Real.sqrt ((U*V + W)*U) := by positivity
    linarith only [h1, h2]
  have hZ_term : Z^2 ≤ C_zero*x^η*correctedKSq U V W R R*E := by
    have hz_eq : Z^2 = (16*10000)*R^2*U*(2*W)*(1 + Real.log (2*W))^3 *
        (1 + Real.log (4*V))^3*E := by
      dsimp only [Z, signedZeroBudget]
      rw [Real.sq_sqrt (by
        have := Real.log_nonneg (show (1:ℝ) ≤ 2*W by linarith only [hW])
        have := Real.log_nonneg (show (1:ℝ) ≤ 4*V by linarith only [hV])
        positivity)]
      ring
    have hlW : 1 + Real.log (2*W) ≤ 4*(1 + Real.log x) := by
      have h1 : 2*W ≤ x^(4:ℕ) := by
        have hx2 : 2 ≤ x := by linarith only [hx16]
        have := mul_le_mul hx2 hWX hW0.le hx0.le
        linarith only [this, show x*x^(3:ℕ) = x^(4:ℕ) by ring]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2]
    have hlV : 1 + Real.log (4*V) ≤ 5*(1 + Real.log x) := by
      have h1 : 4*V ≤ x^(5:ℕ) := by
        have hx4 : 4 ≤ x^(2:ℕ) := by nlinarith only [hx16]
        have := mul_le_mul hx4 hVX hV0.le (sq_nonneg x)
        linarith only [this, show x^(2:ℕ)*x^(3:ℕ) = x^(5:ℕ) by ring]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2]
    have hlog6 : (1 + Real.log (2*W))^3*(1 + Real.log (4*V))^3 ≤
        (4*K_log)^3*(5*K_log)^3*x^η := by
      have h1 : 1 + Real.log (2*W) ≤ (4*K_log)*x^(η/60) :=
        hlW.trans ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
      have h2 : 1 + Real.log (4*V) ≤ (5*K_log)*x^(η/60) :=
        hlV.trans ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
      have hp1 := pow_le_pow_left₀ (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*W by linarith only [hW])]) h1 3
      have hp2 := pow_le_pow_left₀ (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 4*V by linarith only [hV])]) h2 3
      have hm := mul_le_mul hp1 hp2 (pow_nonneg (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 4*V by linarith only [hV])]) 3) (by positivity)
      rw [mul_pow, mul_pow] at hm
      have hxpow : (x^(η/60))^3*(x^(η/60))^3 ≤ x^η := by
        rw [← Real.rpow_natCast (x^(η/60)) 3, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hη])
      have hfin := mul_le_mul_of_nonneg_left hxpow (show 0 ≤ (4*K_log)^3*(5*K_log)^3 by positivity)
      linarith only [hm, hfin]
    have hRWU : R^2*W*U ≤ correctedKSq U V W R R := by
      unfold correctedKSq
      have : 0 ≤ R*V*(U*V + W)*(R + R*U) + R^2*R*V*Real.sqrt ((U*V + W)*U) := by positivity
      linarith only [this]
    rw [hz_eq]
    have hlog6_nn : 0 ≤ (1 + Real.log (2*W))^3*(1 + Real.log (4*V))^3 :=
      mul_nonneg (pow_nonneg (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2*W by linarith only [hW])]) 3)
        (pow_nonneg (by linarith only [Real.log_nonneg (show (1:ℝ) ≤ 4*V by linarith only [hV])]) 3)
    have hm1 := mul_le_mul hRWU hlog6 hlog6_nn (by linarith only [hK_ge1])
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0:ℝ) ≤ 32*10000)) hE
    refine le_trans (le_of_eq ?_) (hm2.trans_eq ?_)
    · ring
    · dsimp only [C_zero]; ring
  have hS_term : S^2 ≤ C_spec*x^η*correctedKSq U V W R R*E :=
    fouvry_di_S_term hη hη_le hCi1 hCa1 (le_max_left _ _) hinit havg hx_M0 hx16 hU hV hW hR hRX hUX hVX hE hYlo
  have hT_term : T^2 ≤ 1*x^η*correctedKSq U V W R R*E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_natCast (x^(-90:ℝ)) 2, ← Real.rpow_mul hx0.le]
    have h1 : x^((-90:ℝ)*((2:ℕ):ℝ)) ≤ x^η :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hη])
    have h2 : x^η ≤ x^η*correctedKSq U V W R R := le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hK_ge1
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hE
    linarith only [h3]
  have htot := add_le_add (add_le_add hZ_term hS_term) hT_term
  have hfin := hsq3.trans (mul_le_mul_of_nonneg_left htot (by norm_num : (0:ℝ) ≤ 3))
  exact hfin.trans_eq (by dsimp only [C_DI]; ring)

end PropFouvryDI

end MaynardReduction.FouvryDI

namespace MaynardReduction.FactorRow

open Real Filter Finset
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound MaynardReduction.FouvryCells

/-- The exact spectral block on the physical windows, with an arbitrarily
small power loss and one common majorant for all three outer variables. -/
theorem di_physical {t : ℝ} (ht : 0 < t) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      ∃ ψ : ℕ → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
        (∀ z : ℕ, x^r ≤ (z:ℝ) → (z:ℝ) ≤ 2*x^r → ψ z = 1) ∧
        ∀ U V W : ℝ, 1 ≤ W → W ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
          (x^n)^2 ≤ 2*U → U ≤ (2*x^n)^2 → (x^n)^2 ≤ 2*V → V ≤ (2*x^n)^2 →
          ∀ B : ℕ → ℕ → ℤ → ℂ,
            ‖∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
              B u v k*diNaturalKernel ψ (x^r) u v k‖^2 ≤
              J*x^((3*t/4)/2)*spectralSize (x^r) (x^r) U V W *
                ∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
                  ‖B u v k‖^2 := by
  let η := min ((3*t/4)/2) (1/100)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨X,C,_,hC,hs⟩ := FouvryDI.fouvry_di_theorem12 hη (min_le_right _ _)
  refine ⟨C,hC.le,?_⟩
  filter_upwards [di_physical_scales ht,eventually_ge_atTop X,eventually_ge_atTop (1:ℝ)]
    with x hscale hX hx
  intro n q r hf hq hqr
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hr : 0 < x^r := by positivity
  refine ⟨spectralWeight (x^r),spectralWeight_bounds _,spectralWeight_full hr,?_⟩
  intro U V W hW hw hu hu' hv hv' B
  obtain ⟨hU,hV,hR,hRX,hUX,hVX,hWX,hY⟩ := hscale hf hq hqr hW hw hu hu' hv hv'
  have hdi := hs x (x^r) U V W false B hX hU hV hW hR hRX hUX hVX hWX
    (fun j hj => hY _ (window_bound hx hR hV j hj) (secondHWindowScale_one_le j))
  have hK : 0 ≤ spectralSize (x^r) (x^r) U V W :=
    correctedKSq_nonneg (by linarith : 0 ≤ U) (by linarith) (by linarith)
      hr.le hr.le
  apply le_trans hdi
  have he := Real.rpow_le_rpow_of_exponent_le hx
    (show η ≤ (3*t/4)/2 from min_le_left _ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hK)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end MaynardReduction.FactorRow
