import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DIUniform
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.E2Spectral

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
TripleSmoothDIPart1 and TripleSmoothDIPart2.lean, Apache-2.0. Rectangular DI for smooth triples.
Reuses the two-height inequality of the signed spectrum and the exact private
cell kernels. The interval estimate and high-order completion tolerate arbitrarily
small positive exponents. Underlying DI engine: Erdos287, 5c8d4de0, Apache-2.0.
-/

namespace MaynardReduction.TripleSmooth

open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.DICutoff
open MaynardReduction.TripleSpectrum.Pairing
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform ContDiff Classical

noncomputable section

def largePGain (V P C : ℝ) : ℝ :=
  max 1 ((C^2 * V / P^2)^(1 / 4 : ℝ))

lemma largePGain_ge_one (V P C : ℝ) : 1 ≤ largePGain V P C :=
  le_max_left _ _

lemma largePGain_nonneg (V P C : ℝ) : 0 ≤ largePGain V P C :=
  zero_le_one.trans (largePGain_ge_one V P C)

set_option maxHeartbeats 400000 in
lemma largePGain_sq_le {V P C : ℝ} (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) :
    largePGain V P C^2 ≤ 1 + C * Real.sqrt V / P := by
  have h1 : ((C^2 * V / P^2)^(1 / 4 : ℝ))^2 = C * Real.sqrt V / P := by
    have hnn : 0 ≤ C^2 * V / P^2 := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC.le, Real.sqrt_sq hP.le]
  unfold largePGain
  rcases le_total ((C^2 * V / P^2)^(1 / 4 : ℝ)) 1 with hle | hge
  · rw [max_eq_left hle, one_pow]
    have : 0 ≤ C * Real.sqrt V / P := by positivity
    linarith only [this]
  · rw [max_eq_right hge, h1]
    linarith only

lemma largePGain_pow4_ge {V P C : ℝ} (hV : 0 < V) (hP : 0 < P) (_hC : 0 ≤ C) :
    C^2 * V / P^2 ≤ largePGain V P C^4 := by
  have hnn : 0 ≤ C^2 * V / P^2 := by positivity
  have h4 : ((C^2 * V / P^2)^(1 / 4 : ℝ))^4 = C^2 * V / P^2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]
    norm_num
  rw [← h4]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (le_max_right _ _) 4

set_option maxHeartbeats 2100000 in
theorem mixed_band_bound_largeP {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hV : 0 < V) (hCgeo : 0 ≤ Cgeo)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y^2 * P * Q = Cgeo^2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0),
          r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0),
          r.val ∈ Icc (3 / 16) T)
    (same : Bool) :
    ‖CorrectedBound.mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        largePGain V P Cgeo) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) * (∑ n ∈ I, ‖a n‖^2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) P I a hn0) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) *
        (∑ n ∈ J, ‖b n‖^2)) := by
  let R : ℝ := max 1 ((u * v : ℕ) / Q)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG : 1 ≤ largePGain V P Cgeo := largePGain_ge_one V P Cgeo
  have hLP_eq : P^2 / P = P := by field_simp [hP.ne']
  have hscale_Y : Y^2 ≤ largePGain V P Cgeo^4 * (P^2 / P * R) := by
    rw [hLP_eq]
    have hYeq : Y^2 = (Cgeo^2 * V / P^2) * (P * (L / Q)) := by
      have hPQ : P * Q ≠ 0 := (mul_pos hP hQ).ne'
      have h1 : Y^2 = Cgeo^2 * V * L / (P * Q) := by
        rw [eq_div_iff hPQ]; linarith only [hscale]
      rw [h1]; field_simp [hP.ne', hQ.ne']
    have hLQ_le_R : L / Q ≤ R :=
      (div_le_div_of_nonneg_right hlevel hQ.le).trans (le_max_right _ _)
    rw [hYeq]
    exact mul_le_mul (largePGain_pow4_ge hV hP hCgeo)
      (mul_le_mul_of_nonneg_left hLQ_le_R hP.le) (by positivity) (by positivity)
  have hpair := mixed_weighted_pairing w hu hv T hT I J a b hP hQ hP hR hG hscale_Y
    g hY hn0 hm0 hnP hmQ hsupportI hsupportJ same
  rw [hLP_eq] at hpair
  apply hpair.trans
  have hfix := fixed_surface_mass_bound (Nat.mul_pos hu hv) J (fun n => conj (b n)) hQ hm0 hmQ
  have hconj_e : (∑ n ∈ J, ‖conj (b n)‖^2) = ∑ n ∈ J, ‖b n‖^2 := by
    refine sum_congr rfl fun n _ => ?_; rw [Complex.norm_conj]
  rw [hconj_e] at hfix
  have h2 :
      Real.exp 301000 * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖^2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) R J (fun n => conj (b n)) hm0 ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖^2) :=
    (add_le_add le_rfl hfix).trans_eq (by ring)
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  have hpre_nn : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
      largePGain V P Cgeo :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Real.exp_pos _).le hlog)
      (derivativeBudget_nonneg g))) (largePGain_nonneg V P Cgeo)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (mul_nonneg hpre_nn (Real.sqrt_nonneg _))
def wideFamily (U V P Q Cgeo D Y d A E : ℝ) : ℝ :=
  (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    largePGain V P Cgeo) * Real.sqrt (2 * D^2 * U * A) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E)

def wideBudget (U V P Q Cgeo D Y F E : ℝ) (hP : 0 < P) : ℝ :=
  holomorphicSourceBudget U V P Q D E +
    wideFamily U V P Q Cgeo D Y 1 (firstMassBudget U V P P F hP) E

private lemma wideBudget_nonneg {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (_hF : 0 ≤ F) (_hE : 0 ≤ E) :
    0 ≤ wideBudget U V P Q Cgeo D Y F E hP := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  unfold wideBudget holomorphicSourceBudget wideFamily
  exact add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (largePGain_nonneg V P Cgeo))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

set_option maxHeartbeats 2100000 in
private theorem family_cauchy_largeP {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hCgeo : 0 ≤ Cgeo)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      wideFamily U V P Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P P I a hn0 q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2) := by
  let A := firstFamilyEnergy (U := U) (V := V) P P I a hn0
  let B := secondFamilyEnergy Q J b
  let weights := fun q : coprimeDyadicPairs U V => D * Real.sqrt (q.val.val.1 : ℝ)
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) * largePGain V P Cgeo
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  have hA : ∀ q, 0 ≤ A q := fun q => add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg _ hP.le I a hn0)

  have hB : ∀ q, 0 ≤ B q := fun q => by dsimp only [B, secondFamilyEnergy]; positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (largePGain_nonneg V P Cgeo)
  have hs : Y^2 * P * Q = Cgeo^2 * V * (U * V) := by
    rw [hscale, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt (mul_pos hP hQ).le]
    field_simp [hP.ne', hQ.ne']
  have hpoint (q : coprimeDyadicPairs U V) :
      ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
        I J a (b q) hn0 hm0 same‖ ≤ K * Real.sqrt (A q) * Real.sqrt (B q) := by
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hh := mixed_band_bound_largeP (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T hT I J a (b q)
      hP hQ (mul_pos hU hV) hV hCgeo hlevel hs (g q) hY hn0 hm0 hnP hmQ
      (Selberg.bandCoefficientVector_selberg_support
        (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T I (fun n => conj (a n)) hn0)
      (Selberg.bandCoefficientVector_selberg_support
        (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0) same
    apply hh.trans
    have hderiv : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g q)) ≤
        2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by
      have h1 := mul_le_mul_of_nonneg_left (hg q)
        (show 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y))) by positivity)
      linarith only [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hderiv (largePGain_nonneg V P Cgeo))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := norm_weighted_sum_le weights A B
    (fun q => CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q) hn0 hm0 same)
    hK (fun q => by dsimp only [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q^2 * A q) ≤
      2 * D^2 * U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hp]
  have hsecond : (∑ q : coprimeDyadicPairs U V, B q) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hratio : Q / (q.val.val.1 * q.val.val.2 : ℕ) ≤ Q / (U * V) :=
      div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) hlevel
    have hfac : (Real.exp 301000 + 100000000) * (1 + Q / (q.val.val.1 * q.val.val.2 : ℕ)) ≤
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hratio]) (by positivity)
    dsimp only [B, secondFamilyEnergy]
    exact mul_le_mul_of_nonneg_right hfac (sum_nonneg fun _ _ => sq_nonneg _)
  apply hh.trans
  unfold wideFamily
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))

set_option maxHeartbeats 700000 in
private theorem wideFamily_abel {U V P Q Cgeo D Y d A R E : ℝ}
    (hU : 0 ≤ U) (hY : 1 ≤ Y) (hd : 0 ≤ d) (_hR : 0 ≤ R)
    (ξ : ℂ) (hA : A ≤ MellinBudget.abelCost ξ * R) :
    wideFamily U V P Q Cgeo D Y d A E ≤
      (MellinBudget.abelCost ξ * d) * wideFamily U V P Q Cgeo D Y 1 R E := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  have hab1 : 1 ≤ MellinBudget.abelCost ξ := one_le_abelCost ξ
  have hab_nn : 0 ≤ MellinBudget.abelCost ξ := zero_le_one.trans hab1
  have hsq : Real.sqrt (2 * D^2 * U * A) ≤
      MellinBudget.abelCost ξ * Real.sqrt (2 * D^2 * U * R) := by
    have h1 : 2 * D^2 * U * A ≤ MellinBudget.abelCost ξ * (2 * D^2 * U * R) := by
      have hm := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * D^2 * U by positivity)
      linarith only [hm]
    have h2 : Real.sqrt (MellinBudget.abelCost ξ) ≤ MellinBudget.abelCost ξ := by
      rw [Real.sqrt_le_iff]; exact ⟨hab_nn, by nlinarith only [hab1]⟩
    calc Real.sqrt (2 * D^2 * U * A)
        ≤ Real.sqrt (MellinBudget.abelCost ξ * (2 * D^2 * U * R)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (MellinBudget.abelCost ξ) * Real.sqrt (2 * D^2 * U * R) :=
          Real.sqrt_mul hab_nn _
      _ ≤ MellinBudget.abelCost ξ * Real.sqrt (2 * D^2 * U * R) :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  unfold wideFamily
  have hpre : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) * largePGain V P Cgeo :=
    mul_nonneg (by positivity) (largePGain_nonneg V P Cgeo)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpre)
    (Real.sqrt_nonneg ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E))).trans_eq (by ring)

set_option maxHeartbeats 2100000 in
private theorem sameSign_fullSource_bound_largeP {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCSameSignFullSource D C P Q negative B‖ ≤
      Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
        wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP := by
  rw [typeISecondCSameSignFullSource_eq_integral hU hV hD hC hP hQ hY hscale]
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hpt : ∀ ξ : ℂ,
      ‖typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ‖ ≤
        (fixedSourceCost 0 (2 * V * C / D) P *
          wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP) *
          planeCauchyKernel ξ := by
    intro ξ
    let d := derivativeBudget
      (typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
    have hd : 0 ≤ d := derivativeBudget_nonneg _
    have hY1 := typeISecondCSource_window_one hY
    have hc : (∑ n ∈ DIMellin.frequencyWindow P, ‖typeISecondCHColumn P ξ n‖^2) ≤ 2 * P := by
      simpa only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
        using frequencyWindow_card hP.le
    have hholo_raw := sameSignHolomorphicFamily_bound hU hV hP hQ hD.le hd
      (coprimeDyadicPairs U V) coprimeNormalizer (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q)
      (typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
      (fun _ hn => frequencyWindow_pos hn) (fun _ hn => frequencyWindow_pos hn)
      (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
      (fun _ => le_rfl) (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
      (fun _ hn => (frequencyWindow_bounds hQ.le hn).2) hc
    have hgeom_raw :
        ‖typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ‖ ≤
          1600 * d * D * U * Real.sqrt (V * P) *
            Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt (columnEnergy Q B) +
          wideFamily U V P Q (C / (2 * Real.pi)) D Y d
            (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P P (natCarrier (DIMellin.frequencyWindow P))
              (natCoefficient (typeISecondCHColumn P ξ))
              (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) q)
            (columnEnergy Q B) := by
      have htr := sameSign_coprime_trace (D := D) hU hV (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q)
        (typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
        (fun _ hn => frequencyWindow_pos hn) (fun _ hn => frequencyWindow_pos hn)
        (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
        hY1
      apply le_of_tendsto htr.norm
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
      have hjR : (1 / 4 : ℝ) ≤ (j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith only [h1]
      have hs := family_cauchy_largeP (zero_lt_one.trans hU) hV hP hQ (by positivity) hD.le hd
        (natCarrier (DIMellin.frequencyWindow P)) (natCarrier (DIMellin.frequencyWindow Q))
        (natCoefficient (typeISecondCHColumn P ξ))
        (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
        (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
        hY1 (fun _ => le_rfl) hscale'
        (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hP.le hn).2))
        (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
        true (j : ℝ) hjR
      simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hs hholo_raw ⊢
      exact (norm_sub_le _ _).trans (add_le_add hholo_raw hs)
    have he := source_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hP hF ξ hdiv
    have hs_abel := wideFamily_abel (V := V) (P := P) (Q := Q) (Cgeo := C / (2 * Real.pi))
      (D := D) (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
      (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hP hF) ξ he
    have hholo_abel :
        1600 * d * D * U * Real.sqrt (V * P) *
          Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt (columnEnergy Q B) ≤
        (MellinBudget.abelCost ξ * d) * holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
      have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ)
        (show 0 ≤ d * holomorphicSourceBudget U V P Q D (columnEnergy Q B) by
          unfold holomorphicSourceBudget; positivity)
      unfold holomorphicSourceBudget at hh ⊢; linarith only [hh]
    have hgeom : ‖typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ‖ ≤
        (MellinBudget.abelCost ξ * d) *
          wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP := by
      refine hgeom_raw.trans ((add_le_add hholo_abel hs_abel).trans_eq ?_)
      unfold wideBudget; ring
    have hpay := mul_le_mul_of_nonneg_right
      (MellinBudget.sourceTest_abel_fixed_budget hP (by positivity : 0 < 2 * V * C / D) hY negative ξ)
      (wideBudget_nonneg (Cgeo := C / (2 * Real.pi)) (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF
        (columnEnergy_nonneg Q B))
    exact (hgeom.trans hpay).trans_eq (by ring)
  have hi := integrable_and_norm_integral_le_kernel
    (typeISecondCSameSignIntegrand_continuous hU hV D C P (2 * V * C / D) Q Y hY negative B) hpt
  exact hi.2.trans_eq (by ring)

set_option maxHeartbeats 2100000 in
private theorem opposite_fullSource_bound_largeP {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCOppositeFullSource D C P Q negative B‖ ≤
      2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
        wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP := by
  rw [typeISecondCOppositeFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU hV hD hC hP hQ hY hscale]
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hpt : ∀ ξ : ℂ,
      ‖typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ‖ ≤
        (fixedSourceCost 0 (2 * V * C / D) P *
          (2 * wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP)) *
          planeCauchyKernel ξ := by
    intro ξ
    let d := derivativeBudget
      (typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
    have hd : 0 ≤ d := derivativeBudget_nonneg _
    have hY1 := typeISecondCSource_window_one hY
    let z : ℂ := ∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V)
          (negativeFrequencyWindow P) (natCarrier (DIMellin.frequencyWindow Q))
          (typeISecondCHColumnInt P ξ) (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
          (fun _ hn => negativeFrequencyWindow_neg hn)
          (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
          (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
          (zero_lt_one.trans_le hY1) q
    have hraw_eq :
        typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
        (Real.pi / 2 : ℝ) • z := by
      unfold typeISecondCOppositeIntegrand subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
      simp_rw [mixedOppositeRawGeometry_eq]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Complex.real_smul]; ring
    have hz_le : ‖z‖ ≤
        wideFamily U V P Q (C / (2 * Real.pi)) D Y d
          (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P P (negativeFrequencyWindow P)
            (typeISecondCHColumnInt P ξ) (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q)
          (columnEnergy Q B) := by
      have htr := opposite_coprime_trace (D := D) hU hV (negativeFrequencyWindow P) (natCarrier (DIMellin.frequencyWindow Q))
        (typeISecondCHColumnInt P ξ) (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
        (fun _ hn => negativeFrequencyWindow_neg hn)
        (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
        (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
        hY1
      apply le_of_tendsto htr.norm
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
      have hjR : (1 / 4 : ℝ) ≤ (j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith only [h1]
      have hs := family_cauchy_largeP (zero_lt_one.trans hU) hV hP hQ (by positivity) hD.le hd
        (negativeFrequencyWindow P) (natCarrier (DIMellin.frequencyWindow Q))
        (typeISecondCHColumnInt P ξ) (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
        (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
        (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im)
        hY1 (fun _ => le_rfl) hscale'
        (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
        (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
        false (j : ℝ) hjR
      simpa only [natCoefficient_energy, typeISecondCBColumn_norm, columnEnergy] using hs
    have he := source_negative_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hP hF ξ hdiv
    have hs_abel := wideFamily_abel (V := V) (P := P) (Q := Q) (Cgeo := C / (2 * Real.pi))
      (D := D) (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
      (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hP hF) ξ he
    have hholo_nn : 0 ≤ holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
      unfold holomorphicSourceBudget; positivity
    have hgeom : ‖typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ‖ ≤
        (MellinBudget.abelCost ξ * d) *
          (2 * wideBudget U V P Q (C / (2 * Real.pi)) D Y F (columnEnergy Q B) hP) := by
      rw [hraw_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      have h1 : (Real.pi / 2) * ‖z‖ ≤ 2 * ((MellinBudget.abelCost ξ * d) *
          wideFamily U V P Q (C / (2 * Real.pi)) D Y 1
            (firstMassBudget U V P P F hP) (columnEnergy Q B)) :=
        (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (norm_nonneg z)).trans
          (mul_le_mul_of_nonneg_left (hz_le.trans hs_abel) zero_le_two)
      have h2 : 0 ≤ (MellinBudget.abelCost ξ * d) * holomorphicSourceBudget U V P Q D (columnEnergy Q B) :=
        mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hd) hholo_nn
      unfold wideBudget
      linarith only [h1, h2]
    have hpay := mul_le_mul_of_nonneg_right
      (MellinBudget.sourceTest_abel_fixed_budget hP (by positivity : 0 < 2 * V * C / D) hY negative ξ)
      (mul_nonneg zero_le_two (wideBudget_nonneg (Cgeo := C / (2 * Real.pi)) (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF
        (columnEnergy_nonneg Q B)))
    exact (hgeom.trans hpay).trans_eq (by ring)
  have hi := integrable_and_norm_integral_le_kernel
    (typeISecondCOppositeIntegrand_continuous hU hV D C P (2 * V * C / D) Q Y hY negative B) hpt
  exact hi.2.trans_eq (by ring)

set_option maxHeartbeats 1300000 in
private theorem physical_signed_source_bound_largeP {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ≤
      2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
        wideBudget U V P Q (C / (2 * Real.pi)) D Y F
          (DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)) hP := by
  rw [sharedShort_joint_signed_dictionary]
  have hY1 := typeISecondCSource_window_one hY
  have hfull : ‖typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
      (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B)‖ ≤
      2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
        wideBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B)) hP := by
    unfold typeISecondCFullSwitch
    split_ifs
    · exact opposite_fullSource_bound_largeP hU hV hD hC hP hQ hY hscale negativeH
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) hF hdiv
    · have hh := sameSign_fullSource_bound_largeP hU hV hD hC hP hQ hY hscale negativeH
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) hF hdiv
      have hnn : 0 ≤ Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
          wideBudget U V P Q (C / (2 * Real.pi)) D Y F
            (columnEnergy Q (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B)) hP :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
          (wideBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD.le hY1 hF
            (columnEnergy_nonneg Q _))
      linarith only [hh, hnn]
  apply hfull.trans
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  have hE := jointSignedCoefficient_energy_le U V Q negativeW B
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY1])]
  unfold wideBudget holomorphicSourceBudget wideFamily
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity)))
      (mul_nonneg (mul_nonneg (by positivity) (largePGain_nonneg V P (C / (2 * Real.pi))))
        (Real.sqrt_nonneg _)))

set_option maxHeartbeats 700000 in
private lemma one_add_log_pow_le_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t → (1 + Real.log t)^k ≤ C * t^a := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, le_rfl, fun ht => by
      simpa only [pow_zero, one_mul] using Real.one_le_rpow ht ha.le⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    let c : ℝ := a / (k : ℝ)
    have hc_pos : 0 < c := div_pos ha hk_pos
    have hC1 : 1 ≤ (1 + 1 / c)^k :=
      one_le_pow₀ (by linarith only [div_pos zero_lt_one hc_pos])
    refine ⟨(1 + 1 / c)^k, hC1, ?_⟩
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have htc_pos : 0 < t^c := Real.rpow_pos_of_pos ht_pos c
    have htc1 : 1 ≤ t^c := Real.one_le_rpow ht hc_pos.le
    have hlog_tc : Real.log (t^c) ≤ t^c :=
      (Real.log_le_sub_one_of_pos htc_pos).trans (by linarith only)
    rw [Real.log_rpow ht_pos] at hlog_tc
    have hlog_le : Real.log t ≤ (1 / c) * t^c := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc_pos]; linarith only [hlog_tc]
    have hbase : 1 + Real.log t ≤ (1 + 1 / c) * t^c := by nlinarith only [htc1, hlog_le]
    have hlog_nn : 0 ≤ 1 + Real.log t := by linarith only [Real.log_nonneg ht]
    calc (1 + Real.log t)^k
        ≤ ((1 + 1 / c) * t^c)^k := pow_le_pow_left₀ hlog_nn hbase k
      _ = (1 + 1 / c)^k * (t^c)^k := mul_pow _ _ _
      _ = (1 + 1 / c)^k * t^a := by
          congr 1
          rw [← Real.rpow_natCast (t^c) k, ← Real.rpow_mul ht_pos.le]
          congr 1; dsimp only [c]; field_simp [hk_pos.ne']

private lemma divisor_card_rpow_le {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^w := by
  obtain ⟨C, _, h⟩ := FactorRow.divisor_bound w hw
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro n hn
  exact (h n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

set_option maxHeartbeats 400000 in
private lemma divisorMaximum_rpow_le {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : ℕ}, 1 ≤ K → (IntervalMean.divisorMaximum K : ℝ) ≤ C * (K : ℝ)^w := by
  obtain ⟨C, hC1, hC⟩ := divisor_card_rpow_le hw
  refine ⟨C, hC1, ?_⟩
  intro K hK
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  obtain ⟨n, hnI, hneq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 K) hne (fun m => m.divisors.card)
  change (IntervalMean.divisorMaximum K : ℝ) ≤ C * (K : ℝ)^w
  have hdm : IntervalMean.divisorMaximum K = n.divisors.card := hneq
  rw [hdm]
  have hn1 : 0 < n := (mem_Icc.mp hnI).1
  have hnK : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast (mem_Icc.mp hnI).2
  exact (hC hn1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hnK hw.le) (by linarith only [hC1]))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval_initial_bound_eps {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C_init : ℝ, 1 ≤ C_init ∧
      ∀ {L P Y : ℝ}, 1 ≤ L → 1 ≤ P → ∀ (hY : 1 ≤ Y),
        IntervalMean.intervalSup L Y P (zero_lt_one.trans_le hY) ≤
          C_init * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := by
  let w : ℝ := ε₀ / 6
  have hw : 0 < w := by positivity
  obtain ⟨C_d, hCd1, hCd⟩ := divisorMaximum_rpow_le hw
  obtain ⟨C_l2, hCl2_1, hCl2⟩ := one_add_log_pow_le_rpow hw 2
  obtain ⟨C_l1, hCl1_1, hCl1⟩ := one_add_log_pow_le_rpow hε₀ 1
  let C_src : ℝ := (10 : ℝ)^15 * 4 * C_d * (C_d * 5^w) * C_l2 * (2000000 : ℝ)^ε₀ * 2000000
  let C_ord : ℝ := 32 * (10 : ℝ)^15 * Real.exp 301200 * C_l1
  let C_init : ℝ := 16 * C_src + C_ord
  have hCsrc_nn : 0 ≤ C_src := by dsimp only [C_src]; positivity
  have hCord_ge1 : 1 ≤ C_ord := by
    dsimp only [C_ord]
    have h1 : (1 : ℝ) ≤ Real.exp 301200 := Real.one_le_exp (by norm_num)
    nlinarith only [h1, hCl1_1]
  have hCinit_ge1 : 1 ≤ C_init := by dsimp only [C_init]; linarith only [hCsrc_nn, hCord_ge1]
  refine ⟨C_init, hCinit_ge1, ?_⟩
  intro L P Y hL hP hY
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  apply IntervalMean.intervalSup_le L Y hY0 hP0
  intro I hI hIP
  have hn (n : ℤ) (hnI : n ∈ I) : 0 < n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n ∈ I) : (n.natAbs : ℝ) ≤ 2 * P := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hsrc : ‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      C_src * (2 * L * P * Y)^ε₀ * P * (P + Y) := by
    obtain ⟨A, B, rfl⟩ := hI
    by_cases hab : A ≤ B
    · let M := (Finset.Icc A B).card
      let K := IntervalMean.initialModulus P Y
      have hK_pos : 0 < K := IntervalMean.initialModulus_pos hP hY
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have hK_le : (K : ℝ) ≤ 2000000 * (P * Y) := by
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ 1000000 * (P * Y) by positivity)
        have hPY1 : 1 ≤ P * Y := one_le_mul_of_one_le_of_one_le hP hY
        change ((⌈1000000 * (P * Y)⌉₊ : ℕ) : ℝ) ≤ 2000000 * (P * Y)
        linarith only [hceil, hPY1]
      have hbox := IntervalMean.Icc_rectangle_dyadic hP0 hab hIP
      have hm := IntervalMean.complete_smooth_rectangle_mean hY0 hK_pos hbox.1 hbox.1 M M hbox.2 hbox.2
      have hg := IntervalMean.norm_sourceGeometry_le_product_divisors hL0 hP0 hY (Finset.Icc A B) hn hIP
      simp only [IntervalMean.physicalRectangle_Icc_eq_smoothRectangle] at hg
      have hstart : ‖IntervalMean.sourceGeometry hY L (Finset.Icc A B) (fun _ => 1)
          (fun n hnI => (hn n hnI).ne')‖ ≤
          (10 : ℝ)^15 * (4 * (IntervalMean.divisorMaximum K : ℝ) *
            (IntervalMean.divisorMaximum (5 * K^2) : ℝ) *
            ((M : ℝ) * M + K) * (1 + Real.log K)^2) :=
        (hg.trans hm).trans (mul_le_mul_of_nonneg_left (IntervalMean.rectangleBudget_bound hK_pos M M) (by positivity))
      have hM : (M : ℝ) ≤ 2 * P := IntervalMean.interval_card_le hP ⟨A, B, rfl⟩ hIP
      have hMK : (M : ℝ) * M + K ≤ 2000000 * P * (P + Y) := by
        have hM2 : (M : ℝ) * M ≤ 4 * P^2 := by nlinarith only [hM, (Nat.cast_nonneg M : (0 : ℝ) ≤ M), hP0]
        nlinarith only [hM2, hK_le, hP0, hY0]
      have hd1 : (IntervalMean.divisorMaximum K : ℝ) ≤ C_d * (K : ℝ)^w := hCd hK_pos
      have hd2 : (IntervalMean.divisorMaximum (5 * K^2) : ℝ) ≤ (C_d * 5^w) * (K : ℝ)^(2 * w) := by
        have h5K1 : 1 ≤ 5 * K^2 := by nlinarith only [hK_pos]
        have h := hCd h5K1
        have hcast : ((5 * K^2 : ℕ) : ℝ) = 5 * (K : ℝ)^(2 : ℕ) := by push_cast; ring
        rw [hcast, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (by positivity)] at h
        refine h.trans_eq ?_
        have h2w : ((2 : ℕ) : ℝ) * w = 2 * w := by norm_num
        rw [h2w]; ring
      have hl2 : (1 + Real.log (K : ℝ))^2 ≤ C_l2 * (K : ℝ)^w := hCl2 hK1
      have hK_pow : (K : ℝ)^(4 * w) ≤ (2000000 : ℝ)^ε₀ * (2 * L * P * Y)^ε₀ := by
        have h4w : 4 * w ≤ ε₀ := by dsimp only [w]; linarith only [hε₀]
        have hK_ub : (K : ℝ) ≤ 2000000 * (2 * L * P * Y) := by
          have hPY_le : P * Y ≤ 2 * L * P * Y := by
            have h1 : (1 : ℝ) ≤ 2 * L := by linarith only [hL]
            calc P * Y = 1 * (P * Y) := (one_mul _).symm
              _ ≤ (2 * L) * (P * Y) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 2 * L * P * Y := by ring
          linarith only [hK_le, hPY_le]
        calc (K : ℝ)^(4 * w) ≤ (K : ℝ)^ε₀ := Real.rpow_le_rpow_of_exponent_le hK1 h4w
          _ ≤ (2000000 * (2 * L * P * Y))^ε₀ := Real.rpow_le_rpow (by positivity) hK_ub hε₀.le
          _ = (2000000 : ℝ)^ε₀ * (2 * L * P * Y)^ε₀ := Real.mul_rpow (by norm_num) (by positivity)
      have hK_combine : (K : ℝ)^w * (K : ℝ)^(2 * w) * (K : ℝ)^w = (K : ℝ)^(4 * w) := by
        have hK0 : (0 : ℝ) < (K : ℝ) := by linarith only [hK1]
        rw [← Real.rpow_add hK0, ← Real.rpow_add hK0]; congr 1; ring
      refine hstart.trans ?_
      have hprod1 :
          4 * (IntervalMean.divisorMaximum K : ℝ) * (IntervalMean.divisorMaximum (5 * K^2) : ℝ) *
            ((M : ℝ) * M + K) * (1 + Real.log K)^2 ≤
          4 * (C_d * (K : ℝ)^w) * ((C_d * 5^w) * (K : ℝ)^(2 * w)) *
            (2000000 * P * (P + Y)) * (C_l2 * (K : ℝ)^w) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by norm_num))
          hd2 (Nat.cast_nonneg _) (by positivity)) hMK (by positivity) (by positivity))
          hl2 (sq_nonneg _) (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_left hprod1 (show 0 ≤ (10 : ℝ)^15 by positivity)
      refine hprod2.trans ?_
      have hrearr :
          (10 : ℝ)^15 * (4 * (C_d * (K : ℝ)^w) * ((C_d * 5^w) * (K : ℝ)^(2 * w)) *
            (2000000 * P * (P + Y)) * (C_l2 * (K : ℝ)^w)) =
          ((10 : ℝ)^15 * 4 * C_d * (C_d * 5^w) * C_l2 * 2000000 * P * (P + Y)) *
            ((K : ℝ)^w * (K : ℝ)^(2 * w) * (K : ℝ)^w) := by ring
      rw [hrearr, hK_combine]
      refine (mul_le_mul_of_nonneg_left hK_pow (by positivity)).trans_eq ?_
      dsimp only [C_src]; ring
    · have hz : IntervalMean.sourceGeometry hY L (Finset.Icc A B) (fun _ => 1)
          (fun n hnI => (hn n hnI).ne') = 0 := by
        unfold IntervalMean.sourceGeometry IntervalMean.physicalBilinear
        refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => ?_)
        have hh := Finset.mem_Icc.mp n.property; omega
      rw [hz, norm_zero]; positivity
  have hm := IntervalMean.mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hA_le : ExchangeBudget.coefficientMass I (fun _ => 1) ≤ 2 * P :=
    IntervalMean.interval_coefficientMass_le hP hI hIP
  have hlog2Y : 1 + Real.log (2 * Y) ≤ C_l1 * (2 * L * P * Y)^ε₀ := by
    have h2Y1 : 1 ≤ 2 * Y := by linarith only [hY]
    have h2Y_le : 2 * Y ≤ 2 * L * P * Y := by
      have hLP : 1 ≤ L * P := one_le_mul_of_one_le_of_one_le hL hP
      nlinarith only [hLP, hY0]
    have h1 := hCl1 h2Y1; rw [pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2Y_le hε₀.le) (by linarith only [hCl1_1]))
  have hord : 16 * (1000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) *
      ExchangeBudget.coefficientMass I (fun _ => 1)) ≤
      C_ord * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := by
    have hLP_le : L + P ≤ L + P + Y := by linarith only [hY0]
    have hmul : (1 + Real.log (2 * Y)) * (L + P) * ExchangeBudget.coefficientMass I (fun _ => 1) ≤
        (C_l1 * (2 * L * P * Y)^ε₀) * (L + P + Y) * (2 * P) := by
      have hlog_nn : 0 ≤ 1 + Real.log (2 * Y) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
      exact mul_le_mul (mul_le_mul hlog2Y hLP_le (by positivity) (by positivity)) hA_le
        (ExchangeBudget.coefficientMass_nonneg I _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 16 * (1000000000000000 * Real.exp 301200) by positivity)
    refine (by ring : _ = _).trans_le (h2.trans_eq ?_)
    dsimp only [C_ord]; ring
  have hgeo : 16 * ‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      16 * C_src * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := by
    have h1 := mul_le_mul_of_nonneg_left hsrc (by norm_num : (0 : ℝ) ≤ 16)
    have h2 : 16 * (C_src * (2 * L * P * Y)^ε₀ * P * (P + Y)) ≤
        16 * C_src * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := by
      have hPY : P + Y ≤ L + P + Y := by linarith only [hL0]
      have hm2 := mul_le_mul_of_nonneg_left hPY (show 0 ≤ 16 * C_src * (2 * L * P * Y)^ε₀ * P by positivity)
      linarith only [hm2]
    exact h1.trans h2
  calc IntervalMean.mean L Y I (fun _ => 1) (IntervalMean.nonzero_of_inWindow hP0 hIP)
      ≤ 16 * (1000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) *
          ExchangeBudget.coefficientMass I (fun _ => 1)) +
        16 * ‖IntervalMean.sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ := by
        simpa only [mul_add] using hm
    _ ≤ C_ord * (2 * L * P * Y)^ε₀ * P * (L + P + Y) +
        16 * C_src * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := add_le_add hord hgeo
    _ = C_init * (2 * L * P * Y)^ε₀ * P * (L + P + Y) := by dsimp only [C_init]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem interval_average_bound_param {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀_le : d₀ ≤ 1 / 10) :
    ∃ C_avg : ℝ, 1 ≤ C_avg ∧
      ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
        IntervalMean.intervalSup L (L^(2 : ℕ) / P) P
          (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
          C_avg * L^(1 + 5 * d₀) * P := by
  let ε₀ : ℝ := d₀ / 10
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨C_init, hCinit1, hinit⟩ := interval_initial_bound_eps hε₀
  obtain ⟨C_lg, hClg1, hClg⟩ := one_add_log_pow_le_rpow (by positivity : 0 < 5 * d₀^2) 1
  let B_thr : ℝ := max ((2 : ℝ)^(18 : ℕ)) (18 * IntervalMean.exchangeConstant * C_lg * (2 : ℝ)^(17 : ℕ))
  have hB_218 : (2 : ℝ)^(18 : ℕ) ≤ B_thr := le_max_left _ _
  have hB_exch : 18 * IntervalMean.exchangeConstant * C_lg * (2 : ℝ)^(17 : ℕ) ≤ B_thr := le_max_right _ _
  have hB_ge2 : 2 ≤ B_thr := (by norm_num : (2 : ℝ) ≤ (2 : ℝ)^(18 : ℕ)).trans hB_218
  have hB_pos : 0 < B_thr := by linarith only [hB_ge2]
  let L_thr : ℝ := B_thr^(1 / (5 * d₀^2))
  have hexp_ge1 : 1 ≤ 1 / (5 * d₀^2) := by
    rw [one_le_div (by positivity)]; nlinarith only [hd₀, hd₀_le]
  have hLthr_geB : B_thr ≤ L_thr := by
    dsimp only [L_thr]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB_ge2]) hexp_ge1
  have hLthr_ge2 : 2 ≤ L_thr := hB_ge2.trans hLthr_geB
  have hLthr_pos : 0 < L_thr := by linarith only [hLthr_ge2]
  have hLthr_pow : L_thr^(5 * d₀^2) = B_thr := by
    dsimp only [L_thr]
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by positivity : 5 * d₀^2 ≠ 0), Real.rpow_one]
  let C_avg : ℝ := max (3 * C_init * (2 : ℝ)^ε₀) (3 * C_init * (2 * L_thr^(4 : ℕ))^ε₀ * L_thr)
  have hCavg1 : 1 ≤ C_avg := by
    have h1 : 1 ≤ 3 * C_init * (2 : ℝ)^ε₀ := by
      have h2 : 1 ≤ (2 : ℝ)^ε₀ := Real.one_le_rpow (by norm_num) hε₀.le
      nlinarith only [hCinit1, h2]
    exact h1.trans (le_max_left _ _)

  have hprelim : ∀ (n : ℕ) {L P : ℝ}, ⌈L⌉₊ = n → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      IntervalMean.intervalSup L (L^(2 - 2 * d₀) / P) P
        (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        C_avg * L^(1 + 4 * d₀) * P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L P hceil hL hP hPL
      have hL0 : 0 < L := zero_lt_one.trans_le hL
      have hP0 : 0 < P := zero_lt_one.trans_le hP
      let Y : ℝ := L^(2 - 2 * d₀) / P
      have hY_ge1 : 1 ≤ Y := by
        dsimp only [Y]; rw [one_le_div hP0]
        exact hPL.trans (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hd₀_le] : (1 : ℝ) ≤ 2 - 2 * d₀))
      have hY_le_L2 : Y ≤ L^(2 : ℕ) := by
        dsimp only [Y]
        refine (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans ?_
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hd₀] : 2 - 2 * d₀ ≤ 2)

      by_cases hsmall : L < L_thr
      · have hib := hinit hL hP hY_ge1
        have harg : 2 * L * P * Y ≤ 2 * L_thr^(4 : ℕ) := by
          have h1 : L * P ≤ L_thr^(2 : ℕ) := by nlinarith only [hsmall, hPL, hL0, hP0]
          have h2 : Y ≤ L_thr^(2 : ℕ) := hY_le_L2.trans (pow_le_pow_left₀ hL0.le hsmall.le 2)
          have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith only [hm, show (2 : ℝ) * L * P * Y = 2 * ((L * P) * Y) by ring,
            show (2 : ℝ) * L_thr^(4 : ℕ) = 2 * (L_thr^(2 : ℕ) * L_thr^(2 : ℕ)) by ring]
        have hsum : L + P + Y ≤ 3 * L_thr * L := by
          have hY1 : Y ≤ L_thr * L := by
            refine hY_le_L2.trans ?_; rw [sq]; exact mul_le_mul_of_nonneg_right hsmall.le hL0.le
          have hL_le : L ≤ L_thr * L := le_mul_of_one_le_left hL0.le (by linarith only [hLthr_ge2])
          have hP_le : P ≤ L_thr * L := hPL.trans hL_le
          linarith only [hY1, hL_le, hP_le]
        have hL_pow : L ≤ L^(1 + 4 * d₀) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hd₀] : (1 : ℝ) ≤ 1 + 4 * d₀)
        have hrp : (2 * L * P * Y)^ε₀ ≤ (2 * L_thr^(4 : ℕ))^ε₀ :=
          Real.rpow_le_rpow (by positivity) harg hε₀.le
        have hC_le : 3 * C_init * (2 * L_thr^(4 : ℕ))^ε₀ * L_thr ≤ C_avg := le_max_right _ _
        refine hib.trans ?_
        calc C_init * (2 * L * P * Y)^ε₀ * P * (L + P + Y)
            ≤ C_init * (2 * L_thr^(4 : ℕ))^ε₀ * P * (3 * L_thr * L) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by linarith only [hCinit1])) hP0.le)
                hsum (by positivity) (by positivity)
          _ = (3 * C_init * (2 * L_thr^(4 : ℕ))^ε₀ * L_thr) * L * P := by ring
          _ ≤ C_avg * L^(1 + 4 * d₀) * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul hC_le hL_pow hL0.le (by linarith only [hCavg1])) hP0.le

      push Not at hsmall

      by_cases hhigh : L^(1 - 2 * d₀) < P
      · have hib := hinit hL hP hY_ge1
        have hY_le_L : Y ≤ L := by
          dsimp only [Y]; rw [div_le_iff₀ hP0]
          have h1 : L^(2 - 2 * d₀) = L * L^(1 - 2 * d₀) := by
            conv_rhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hL0]; congr 1; ring
          rw [h1]; exact mul_le_mul_of_nonneg_left hhigh.le hL0.le
        have harg : 2 * L * P * Y ≤ 2 * L^(3 : ℕ) := by
          have h1 : P * Y ≤ L * L := mul_le_mul hPL hY_le_L (by positivity) hL0.le
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
          linarith only [h2, show (2 : ℝ) * L * (L * L) = 2 * L^(3 : ℕ) by ring]
        have hrp : (2 * L * P * Y)^ε₀ ≤ (2 : ℝ)^ε₀ * L^(4 * d₀) := by
          calc (2 * L * P * Y)^ε₀ ≤ (2 * L^(3 : ℕ))^ε₀ := Real.rpow_le_rpow (by positivity) harg hε₀.le
            _ = (2 : ℝ)^ε₀ * (L^(3 : ℕ))^ε₀ := Real.mul_rpow (by norm_num) (by positivity)
            _ = (2 : ℝ)^ε₀ * L^(3 * ε₀) := by
                congr 1; rw [← Real.rpow_natCast L 3, ← Real.rpow_mul hL0.le]; congr 1
            _ ≤ (2 : ℝ)^ε₀ * L^(4 * d₀) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hL (by dsimp only [ε₀]; linarith only [hd₀])) (by positivity)
        have hsum : L + P + Y ≤ 3 * L := by linarith only [hPL, hY_le_L]
        have hC_le : 3 * C_init * (2 : ℝ)^ε₀ ≤ C_avg := le_max_left _ _
        refine hib.trans ?_
        calc C_init * (2 * L * P * Y)^ε₀ * P * (L + P + Y)
            ≤ C_init * ((2 : ℝ)^ε₀ * L^(4 * d₀)) * P * (3 * L) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by linarith only [hCinit1])) hP0.le)
                hsum (by positivity) (by positivity)
          _ = (3 * C_init * (2 : ℝ)^ε₀) * (L * L^(4 * d₀)) * P := by ring
          _ = (3 * C_init * (2 : ℝ)^ε₀) * L^(1 + 4 * d₀) * P := by
              congr 2; conv_lhs => arg 1; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL0]
          _ ≤ C_avg * L^(1 + 4 * d₀) * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hL0.le _)) hP0.le

      push Not at hhigh
      have hB_le_L : B_thr ≤ L^(5 * d₀^2) := by
        rw [← hLthr_pow]; exact Real.rpow_le_rpow hLthr_pos.le hsmall (by positivity)
      have hC_eq : P * Y / L = L^(1 - 2 * d₀) := by
        dsimp only [Y]
        have h1 : L^(2 - 2 * d₀) = L * L^(1 - 2 * d₀) := by
          conv_rhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL0]; congr 1; ring
        rw [h1]; field_simp [hP0.ne', hL0.ne']
      have hlogY_le : 1 + Real.log (2 * Y) ≤ 3 * C_lg * L^(5 * d₀^2) := by
        have h1 := Real.log_le_log (by positivity : 0 < 2 * Y) (mul_le_mul_of_nonneg_left hY_le_L2 zero_le_two)
        rw [Real.log_mul (by norm_num) (pow_pos hL0 2).ne', Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlogL : 1 + Real.log L ≤ C_lg * L^(5 * d₀^2) := by simpa only [pow_one] using hClg hL
        have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL
        norm_num only [Nat.cast_ofNat] at h1
        linarith only [h1, hlog2, hlogL, hlogL_nn]
      have hexch := IntervalMean.interval_once_exchange hL hP hY_ge1
      rw [hC_eq] at hexch
      have hC_le_L : L^(1 - 2 * d₀) ≤ L := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hd₀] : 1 - 2 * d₀ ≤ 1)
      have hterm1 : IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) * ((L + P + L^(1 - 2 * d₀)) * P) ≤
          (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) := by
        have hsum3 : L + P + L^(1 - 2 * d₀) ≤ 3 * L := by linarith only [hPL, hC_le_L]
        have hcoeff : IntervalMean.exchangeConstant * (3 * C_lg) * 3 ≤ B_thr / 2 := by
          have h217 : (1 : ℝ) ≤ (2 : ℝ)^(17 : ℕ) := one_le_pow₀ (by norm_num)
          have hnn : 0 ≤ IntervalMean.exchangeConstant * C_lg := mul_nonneg IntervalMean.exchangeConstant_pos.le (by linarith only [hClg1])
          nlinarith only [hB_exch, h217, hnn]
        have hL_10 : L^(10 * d₀^2) ≤ L^(4 * d₀) :=
          Real.rpow_le_rpow_of_exponent_le hL (by nlinarith only [hd₀, hd₀_le])
        have hexch_nn : 0 ≤ IntervalMean.exchangeConstant := IntervalMean.exchangeConstant_pos.le
        calc IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) * ((L + P + L^(1 - 2 * d₀)) * P)
            ≤ IntervalMean.exchangeConstant * (3 * C_lg * L^(5 * d₀^2)) * (3 * L * P) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogY_le hexch_nn)
                (mul_le_mul_of_nonneg_right hsum3 hP0.le) (by positivity)
                (mul_nonneg hexch_nn (by positivity))
          _ = (IntervalMean.exchangeConstant * (3 * C_lg) * 3) * L^(5 * d₀^2) * L * P := by ring
          _ ≤ (B_thr / 2) * L^(5 * d₀^2) * L * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hL0.le _)) hL0.le) hP0.le
          _ ≤ (L^(5 * d₀^2) / 2) * L^(5 * d₀^2) * L * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith only [hB_le_L]) (Real.rpow_nonneg hL0.le _)) hL0.le) hP0.le
          _ = (1 / 2 : ℝ) * ((L * L^(10 * d₀^2)) * P) := by
              have hsq : L^(5 * d₀^2) * L^(5 * d₀^2) = L^(10 * d₀^2) := by
                rw [← Real.rpow_add hL0]; congr 1; ring
              calc (L^(5 * d₀^2) / 2) * L^(5 * d₀^2) * L * P
                  = (1 / 2 : ℝ) * (L * (L^(5 * d₀^2) * L^(5 * d₀^2)) * P) := by ring
                _ = (1 / 2 : ℝ) * ((L * L^(10 * d₀^2)) * P) := by rw [hsq]
          _ ≤ (1 / 2 : ℝ) * ((L * L^(4 * d₀)) * P) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_10 hL0.le) hP0.le) (by norm_num)
          _ = (1 / 2 : ℝ) * (L^(1 + 4 * d₀) * P) := by
              congr 2; (conv_lhs => arg 1; rw [← Real.rpow_one L]); rw [← Real.rpow_add hL0]
          _ ≤ (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left (Real.rpow_nonneg hL0.le _) hCavg1) hP0.le) (by norm_num)
      have hterm2_sup : IntervalMean.exchangeIntervalSup (L^(1 - 2 * d₀)) Y P (zero_lt_one.trans_le hY_ge1) ≤
          (2 : ℝ)^(17 : ℕ) * L^(-(10 * d₀^2)) * (C_avg * L^(1 + 4 * d₀) * P) := by
        unfold IntervalMean.exchangeIntervalSup
        refine Finset.sup'_le _ _ fun i _ => ?_
        let Li : ℝ := (2 : ℝ)^i.val * L^(1 - 2 * d₀)
        have h2i_ge1 : (1 : ℝ) ≤ (2 : ℝ)^i.val := one_le_pow₀ (by norm_num)
        have h2i_le : (2 : ℝ)^i.val ≤ (2 : ℝ)^(17 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hPLi : P ≤ Li := hhigh.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL0.le _) h2i_ge1)
        have hLi1 : 1 ≤ Li := hP.trans hPLi
        have hLi0 : 0 < Li := zero_lt_one.trans_le hLi1
        have hLi_half : Li ≤ L / 2 := by
          have h218_le : (2 : ℝ)^(18 : ℕ) ≤ L^(2 * d₀) :=
            hB_218.trans (hB_le_L.trans (Real.rpow_le_rpow_of_exponent_le hL (by nlinarith only [hd₀, hd₀_le])))
          have he : L^(2 * d₀) * L^(1 - 2 * d₀) = L := by
            rw [← Real.rpow_add hL0]; simp only [show 2 * d₀ + (1 - 2 * d₀) = (1 : ℝ) by ring, Real.rpow_one]
          have hm := mul_le_mul_of_nonneg_right h218_le (Real.rpow_nonneg hL0.le (1 - 2 * d₀))
          rw [he] at hm
          have h218_eq : (2 : ℝ)^(18 : ℕ) = 2 * (2 : ℝ)^(17 : ℕ) := by norm_num
          have hli_le2 := mul_le_mul_of_nonneg_right h2i_le (Real.rpow_nonneg hL0.le (1 - 2 * d₀))
          dsimp only [Li]; linarith only [hm, h218_eq, hli_le2]
        have hrank : ⌈Li⌉₊ < n := by
          rw [← hceil]
          exact IntervalMean.ceil_rank_decreases (hLthr_ge2.trans hsmall) hLi0.le hLi_half
        let Yi : ℝ := Li^(2 - 2 * d₀) / P
        have hYi0 : 0 < Yi := div_pos (Real.rpow_pos_of_pos hLi0 _) hP0
        have hYi_le_Y : Yi ≤ Y := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hLi0.le (by linarith only [hLi_half, hL0]) (by linarith only [hd₀_le])) hP0.le
        have hih := ih ⌈Li⌉₊ hrank rfl hLi1 hP hPLi
        have hsc := IntervalMean.intervalSup_scale_of_le Li hP0 hYi0 hYi_le_Y
        have hratio_id : (Y / Yi)^(1 / 2 : ℝ) * Li^(1 + 4 * d₀) = L^(1 + 4 * d₀) * (Li / L)^(5 * d₀) := by
          have hq : Y / Yi = (L / Li)^(2 - 2 * d₀) := by
            dsimp only [Y, Yi]; rw [Real.div_rpow hL0.le hLi0.le]; field_simp [hP0.ne', hLi0.ne']
          rw [hq, ← Real.rpow_mul (div_nonneg hL0.le hLi0.le),
            show (2 - 2 * d₀) * (1 / 2 : ℝ) = 1 - d₀ by ring,
            Real.div_rpow hL0.le hLi0.le, Real.div_rpow hLi0.le hL0.le]
          have heL : L^(1 + 4 * d₀) = L^(1 - d₀) * L^(5 * d₀) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
          have heLi : Li^(1 + 4 * d₀) = Li^(1 - d₀) * Li^(5 * d₀) := by
            rw [← Real.rpow_add hLi0]; congr 1; ring
          rw [heL, heLi]; field_simp
        have hLi_div_L : Li / L = (2 : ℝ)^i.val * L^(-(2 * d₀)) := by
          dsimp only [Li]
          have h1 : L^(1 - 2 * d₀) / L = L^(-(2 * d₀)) := by
            rw [div_eq_iff hL0.ne']
            conv_rhs => arg 2; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hL0]; congr 1; ring
          rw [mul_div_assoc, h1]
        have h5d_le : (Li / L)^(5 * d₀) ≤ (2 : ℝ)^(17 : ℕ) * L^(-(10 * d₀^2)) := by
          rw [hLi_div_L, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL0.le _),
            ← Real.rpow_mul hL0.le, show -(2 * d₀) * (5 * d₀) = -(10 * d₀^2) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
          have h1 : ((2 : ℝ)^i.val)^(5 * d₀) ≤ ((2 : ℝ)^i.val)^(1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2i_ge1 (by linarith only [hd₀_le])
          rw [Real.rpow_one] at h1; exact h1.trans h2i_le
        calc IntervalMean.intervalSup Li Y P (zero_lt_one.trans_le hY_ge1)
            ≤ (Y / Yi)^(1 / 2 : ℝ) * IntervalMean.intervalSup Li Yi P hYi0 := hsc
          _ ≤ (Y / Yi)^(1 / 2 : ℝ) * (C_avg * Li^(1 + 4 * d₀) * P) :=
              mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg (div_nonneg (by positivity) hYi0.le) _)
          _ = C_avg * ((Y / Yi)^(1 / 2 : ℝ) * Li^(1 + 4 * d₀)) * P := by ring
          _ = (Li / L)^(5 * d₀) * (C_avg * L^(1 + 4 * d₀) * P) := by rw [hratio_id]; ring
          _ ≤ (2 : ℝ)^(17 : ℕ) * L^(-(10 * d₀^2)) * (C_avg * L^(1 + 4 * d₀) * P) :=
              mul_le_mul_of_nonneg_right h5d_le (by positivity)
      have hterm2 : IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) *
          IntervalMean.exchangeIntervalSup (L^(1 - 2 * d₀)) Y P (zero_lt_one.trans_le hY_ge1) ≤
          (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) := by
        have hB_inv : L^(-(5 * d₀^2)) ≤ 1 / B_thr := by
          rw [Real.rpow_neg hL0.le, ← one_div]
          exact one_div_le_one_div_of_le hB_pos hB_le_L
        have hpow_comb : L^(5 * d₀^2) * L^(-(10 * d₀^2)) = L^(-(5 * d₀^2)) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        have hexch_nn : 0 ≤ IntervalMean.exchangeConstant := IntervalMean.exchangeConstant_pos.le
        have hcoeff : IntervalMean.exchangeConstant * (3 * C_lg) * (2 : ℝ)^(17 : ℕ) ≤ B_thr / 2 := by
          have hnn : 0 ≤ IntervalMean.exchangeConstant * C_lg * (2 : ℝ)^(17 : ℕ) :=
            mul_nonneg (mul_nonneg hexch_nn (by linarith only [hClg1])) (by positivity)
          linarith only [hB_exch, hnn]
        calc IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) *
              IntervalMean.exchangeIntervalSup (L^(1 - 2 * d₀)) Y P (zero_lt_one.trans_le hY_ge1)
            ≤ (IntervalMean.exchangeConstant * (3 * C_lg * L^(5 * d₀^2))) *
              ((2 : ℝ)^(17 : ℕ) * L^(-(10 * d₀^2)) * (C_avg * L^(1 + 4 * d₀) * P)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogY_le hexch_nn)
                hterm2_sup (IntervalMean.exchangeIntervalSup_nonneg _ _ _ _)
                (mul_nonneg hexch_nn (by positivity))
          _ = (IntervalMean.exchangeConstant * (3 * C_lg) * (2 : ℝ)^(17 : ℕ)) *
              (L^(5 * d₀^2) * L^(-(10 * d₀^2))) * (C_avg * L^(1 + 4 * d₀) * P) := by ring
          _ = (IntervalMean.exchangeConstant * (3 * C_lg) * (2 : ℝ)^(17 : ℕ)) *
              L^(-(5 * d₀^2)) * (C_avg * L^(1 + 4 * d₀) * P) := by rw [hpow_comb]
          _ ≤ (B_thr / 2) * (1 / B_thr) * (C_avg * L^(1 + 4 * d₀) * P) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hB_inv (Real.rpow_nonneg hL0.le _) (by positivity)) (by positivity)
          _ = (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) := by field_simp [hB_pos.ne']
      calc IntervalMean.intervalSup L Y P (zero_lt_one.trans_le hY_ge1)
          ≤ IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) * ((L + P + L^(1 - 2 * d₀)) * P) +
            IntervalMean.exchangeConstant * (1 + Real.log (2 * Y)) *
              IntervalMean.exchangeIntervalSup (L^(1 - 2 * d₀)) Y P (zero_lt_one.trans_le hY_ge1) := by
            simpa only [mul_add] using hexch
        _ ≤ (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) + (1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) := add_le_add hterm1 hterm2

        _ = C_avg * L^(1 + 4 * d₀) * P := by ring

  refine ⟨C_avg, hCavg1, ?_⟩
  intro L P hL hP hPL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < L^(2 - 2 * d₀) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hYle : L^(2 - 2 * d₀) / P ≤ L^(2 : ℕ) / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hd₀] : 2 - 2 * d₀ ≤ 2)
  have hratio : (L^(2 : ℕ) / P) / (L^(2 - 2 * d₀) / P) = L^(2 * d₀) := by
    have hpow : L^(2 : ℕ) = L^(2 - 2 * d₀) * L^(2 * d₀) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]; congr 1; norm_num
    rw [hpow]; field_simp [hP0.ne']
  have hsqrt : ((L^(2 : ℕ) / P) / (L^(2 - 2 * d₀) / P))^(1 / 2 : ℝ) = L^d₀ := by
    rw [hratio, ← Real.rpow_mul hL0.le, show 2 * d₀ * (1 / 2 : ℝ) = d₀ by ring]
  calc IntervalMean.intervalSup L (L^(2 : ℕ) / P) P (by positivity)
      ≤ ((L^(2 : ℕ) / P) / (L^(2 - 2 * d₀) / P))^(1 / 2 : ℝ) *
          IntervalMean.intervalSup L (L^(2 - 2 * d₀) / P) P hY0 :=
        IntervalMean.intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ ((L^(2 : ℕ) / P) / (L^(2 - 2 * d₀) / P))^(1 / 2 : ℝ) * (C_avg * L^(1 + 4 * d₀) * P) :=
        mul_le_mul_of_nonneg_left (hprelim ⌈L⌉₊ rfl hL hP hPL) (Real.rpow_nonneg (by positivity) _)
    _ = C_avg * (L^d₀ * L^(1 + 4 * d₀)) * P := by rw [hsqrt]; ring
    _ = C_avg * L^(1 + 5 * d₀) * P := by rw [← Real.rpow_add hL0]; congr 2; ring

set_option maxHeartbeats 700000 in
private lemma schwartzPhi_fourier_decay_any (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {t : ℝ}, t ≠ 0 → ‖𝓕 (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t‖ ≤ C_j / |t|^j := by
  let φ := DICutoff.schwartzPhi DICutoff.order
  let C_j : ℝ := ∫ x : ℝ, ‖iteratedDeriv j (φ : ℝ → ℂ) x‖
  refine ⟨C_j, integral_nonneg fun _ => norm_nonneg _, ?_⟩
  intro t ht
  have htj : 0 < |t|^j := pow_pos (abs_pos.mpr ht) j
  rw [le_div_iff₀ htj, mul_comm]
  have hder : (2 * Real.pi * |t|)^j * ‖𝓕 (φ : ℝ → ℂ) t‖ =
      ‖𝓕 (iteratedDeriv j (φ : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (φ.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n _ => DICutoff.schwartzPhi_derivative_integrable DICutoff.order n) (by simp),
      norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc]
  have h2pi : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  calc |t|^j * ‖𝓕 (φ : ℝ → ℂ) t‖
      ≤ (2 * Real.pi * |t|)^j * ‖𝓕 (φ : ℝ → ℂ) t‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) (by nlinarith only [h2pi, abs_nonneg t]) j)
          (norm_nonneg _)
    _ = ‖𝓕 (iteratedDeriv j (φ : ℝ → ℂ)) t‖ := hder
    _ ≤ C_j := Real.norm_fourier_le_integral_norm _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem rounded_compact_tail_eps {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ x_tail : ℝ, 100000 ≤ x_tail ∧
      ∀ {x D C U V W : ℝ},
        x_tail ≤ x →
        1 ≤ D → D ≤ x^(3 : ℕ) →
        1 ≤ C → C ≤ x^(3 : ℕ) →
        U ≤ x^(3 : ℕ) → V ≤ x^(3 : ℕ) → W ≤ x^(3 : ℕ) →
        ∀ (Us Vs : Finset ℕ+) (F : Finset ℤ),
          (∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U) →
          (∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V) →
          (F.card : ℝ) ≤ 2 * W →
          ∀ (B : ℕ+ → ℕ+ → ℤ → ℂ),
            ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
                (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
              ∑ h ∈ DIPoisson.finiteFrequencies
                (secondHRoundHeight (completionHeight δ x V C D)),
                DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
                  (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
              x^(-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  let j : ℕ := ⌈(120 : ℝ) / δ⌉₊ + 2
  have hj2 : 2 ≤ j := Nat.le_add_left 2 _
  have hδj : 120 ≤ δ * (j : ℝ) := by
    have h1 : (120 : ℝ) / δ ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    have h2 := (div_le_iff₀ hδ).mp h1; linarith only [h2]
  obtain ⟨C_j, hCj_nn, hCj⟩ := schwartzPhi_fourier_decay_any j
  let x_tail : ℝ := max 100000 (1800 * C_j + 1)
  refine ⟨x_tail, le_max_left _ _, ?_⟩
  intro x D C U V W hx hD hDX hC hCX hUX hVX hWX Us Vs F hUs hVs hF B
  have hx100k : (100000 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxCj : 1800 * C_j + 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx100k]
  have hxpos : 0 < x := by linarith only [hx1]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let Cs := activeCompactModuli C
  rw [← blockCount_active_moduli _ hC0]
  have hfreq_eq :
      (∑ h ∈ DIPoisson.finiteFrequencies (secondHRoundHeight (completionHeight δ x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h) =
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHRoundHeight (completionHeight δ x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h :=
    sum_congr rfl fun h _ => (blockFrequency_active_moduli _ hC0 Us Vs F B h).symm
  rw [hfreq_eq]
  let Hn : ℕ := secondHRoundHeight (completionHeight δ x V C D)
  let H : ℝ := (Hn : ℝ)
  have hYc2 : 2 ≤ completionHeight δ x V C D := completionHeight_ge_two hx1 hδ.le
  have hHb := secondHRoundHeight_bounds (by linarith only [hYc2] : 1 ≤ completionHeight δ x V C D)
  have hH2 : 2 ≤ H := hYc2.trans hHb.1
  have hH0 : 0 < H := by linarith only [hH2]
  let Y : ℝ := x^(-δ)
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg hxpos.le _
  have hqD (v : ℕ+) (hv : v ∈ Vs) (c : ℕ+) (hc : c ∈ Cs) :
      (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y := by
    have h1 := modulus_div_le_completionHeight (ε := δ) hx1 hD0 v c (hVs v hv) (mem_filter.mp hc).2
    exact h1.trans (mul_le_mul_of_nonneg_right hHb.1 hY_nn)

  let K : ℝ := D * C_j * Y^j * H^2 * DITail.cellL1 Us Vs F Cs B
  have hL1_nn : 0 ≤ DITail.cellL1 Us Vs F Cs B := sum_nonneg fun _ _ => norm_nonneg _
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ)^2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt hH0.le).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    have ht0 : (h.val : ℝ) ≠ 0 := abs_pos.mp (hH0.trans hh)
    have hta : 0 < |(h.val : ℝ)| := abs_pos.mpr ht0
    unfold DIPoisson.blockFrequency
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ a ∈ DIPoisson.blockCells Us Vs F Cs,
        ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ ≤
        ‖B a.1.1 a.1.2 a.2.1‖ * (D * C_j * Y^j * H^2 * ((h.val : ℝ)^2)⁻¹) := by
      intro a ha
      have ha' := mem_product.mp ha
      have hav := (mem_product.mp ha'.1).2
      have hac := (mem_product.mp ha'.2).2
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hcf := DITail.cellFrequency_norm_le DICutoff.order hD0.le C a.1.1 a.1.2 a.2.2 a.2.1 h.val
      refine hcf.trans ?_
      have hq0 : (0 : ℝ) < (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ) := by
        exact_mod_cast NeZero.pos (DIPoisson.cellModulus a.1.2 a.2.2)
      have hs0 : (D / (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ)) * (h.val : ℝ) ≠ 0 :=
        mul_ne_zero (div_ne_zero hD0.ne' hq0.ne') ht0
      have hdec := hCj hs0
      have hab : |(D / (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ)) * (h.val : ℝ)| =
          (D / (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ)) * |(h.val : ℝ)| := by
        rw [abs_mul, abs_of_pos (div_pos hD0 hq0)]
      have hinv_eq : C_j / |(D / (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ)) * (h.val : ℝ)|^j =
          C_j * (((DIPoisson.cellModulus a.1.2 a.2.2 : ℝ) / D) / |(h.val : ℝ)|)^j := by
        rw [hab, mul_pow, div_pow, div_pow, div_pow]; field_simp [hD0.ne', hq0.ne', hta.ne']
      rw [hinv_eq] at hdec
      have hratio : H / |(h.val : ℝ)| ≤ 1 := (div_le_one hta).mpr hh.le
      have hpow2 : (H / |(h.val : ℝ)|)^j ≤ (H / |(h.val : ℝ)|)^2 :=
        pow_le_pow_of_le_one (div_nonneg hH0.le hta.le) hratio hj2
      have hbound : ‖𝓕 (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ)
          ((D / (DIPoisson.cellModulus a.1.2 a.2.2 : ℝ)) * (h.val : ℝ))‖ ≤
          C_j * Y^j * H^2 * ((h.val : ℝ)^2)⁻¹ := by
        calc _ ≤ C_j * (((DIPoisson.cellModulus a.1.2 a.2.2 : ℝ) / D) / |(h.val : ℝ)|)^j := hdec
          _ ≤ C_j * ((H * Y) / |(h.val : ℝ)|)^j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (hqD _ hav _ hac) hta.le) j) hCj_nn
          _ = C_j * Y^j * (H / |(h.val : ℝ)|)^j := by rw [mul_div_right_comm, mul_pow]; ring
          _ ≤ C_j * Y^j * (H / |(h.val : ℝ)|)^2 := mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = C_j * Y^j * H^2 * ((h.val : ℝ)^2)⁻¹ := by rw [div_pow, sq_abs]; ring
      exact (mul_le_mul_of_nonneg_left hbound hD0.le).trans_eq (by ring)
    exact (sum_le_sum hcell).trans_eq (by rw [← sum_mul]; dsimp only [K, DITail.cellL1]; ring)
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} => ((h.val : ℝ)^2)⁻¹) := by
    have hh : Summable (fun h : ℤ => ((h : ℝ)^2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
    exact hh.subtype _
  have hraw :
      ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B -
        ∑ h ∈ DIPoisson.finiteFrequencies Hn,
          DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
            (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h‖ ≤
      4 * D * C_j * Y^j * H * DITail.cellL1 Us Vs F Cs B := by
    have hfl : ⌊H⌋₊ = Hn := Nat.floor_natCast Hn
    rw [← hfl]
    calc _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
            ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
              (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h.val‖ :=
          DIPoisson.blockCount_truncation_norm_le _ _ hD0 C Us Vs F Cs B ⌊H⌋₊
      _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ)^2)⁻¹ :=
          (DIPoisson.summable_norm_blockFrequency _ _ hD0 C Us Vs F Cs B |>.subtype _).tsum_le_tsum
            hpoint (hs.mul_left K)
      _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ)^2)⁻¹) := tsum_mul_left
      _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (DITail.real_square_reciprocal_tail hH2) hK_nn
      _ = 4 * D * C_j * Y^j * H * DITail.cellL1 Us Vs F Cs B := by dsimp only [K]; field_simp [hH0.ne']

  have hYj : Y^j ≤ x^(-120 : ℝ) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast (x^(-δ)) j, ← Real.rpow_mul hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδj])
  have hH_ub : H ≤ 30 * x^(7 : ℕ) := by
    have hxδ : x^δ ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hδ1
    have hVC : V * C / D ≤ x^(6 : ℕ) := by
      by_cases hVnn : 0 ≤ V
      · refine (div_le_self (mul_nonneg hVnn hC0.le) hD).trans ?_
        exact (mul_le_mul hVX hCX hC0.le (by positivity)).trans_eq (by ring)
      · push Not at hVnn
        have hneg : V * C / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hVnn.le hC0.le) hD0.le
        exact hneg.trans (by positivity)
    have hmax : max 1 (V * C / D) ≤ x^(6 : ℕ) := max_le (one_le_pow₀ hx1) hVC
    refine hHb.2.trans ?_
    unfold completionHeight
    calc 3 * (10 * x^δ * max 1 (V * C / D))
        = 30 * (x^δ * max 1 (V * C / D)) := by ring
      _ ≤ 30 * (x * x^(6 : ℕ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hxδ hmax (le_trans zero_le_one (le_max_left _ _)) hxpos.le) (by norm_num)
      _ = 30 * x^(7 : ℕ) := by ring
  have hcard_pnat (S : Finset ℕ+) {T : ℝ} (hT : 0 ≤ T) (hS : ∀ n ∈ S, ((n : ℕ) : ℝ) ≤ T) :
      (S.card : ℝ) ≤ T := by
    have hsub : S.image (fun n : ℕ+ => (n : ℕ)) ⊆ Finset.Icc 1 ⌊T⌋₊ := by
      intro m hm
      obtain ⟨n, hnS, rfl⟩ := mem_image.mp hm
      exact mem_Icc.mpr ⟨n.pos, Nat.le_floor (hS n hnS)⟩
    have hcard : S.card ≤ ⌊T⌋₊ := by
      calc S.card = (S.image (fun n : ℕ+ => (n : ℕ))).card := (Finset.card_image_of_injective S PNat.coe_injective).symm
        _ ≤ (Finset.Icc 1 ⌊T⌋₊).card := card_le_card hsub
        _ = ⌊T⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hT)
  have hCs_card : (Cs.card : ℝ) ≤ 5 * x^(3 : ℕ) :=
    (hcard_pnat Cs (by positivity : 0 ≤ 5 * C) (fun c hc => (mem_filter.mp hc).2)).trans
      (mul_le_mul_of_nonneg_left hCX (by norm_num))
  have hUs_card : (Us.card : ℝ) ≤ 2 * x^(3 : ℕ) := by
    by_cases hU0 : 0 ≤ U
    · exact (hcard_pnat Us (by positivity) hUs).trans (mul_le_mul_of_nonneg_left hUX zero_le_two)
    · push Not at hU0
      have hemp : Us = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
        have h1 := hUs u hu; have h2 : (0 : ℝ) < (u : ℕ) := by exact_mod_cast u.pos
        linarith only [h1, h2, hU0]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hVs_card : (Vs.card : ℝ) ≤ 2 * x^(3 : ℕ) := by
    by_cases hV0 : 0 ≤ V
    · exact (hcard_pnat Vs (by positivity) hVs).trans (mul_le_mul_of_nonneg_left hVX zero_le_two)
    · push Not at hV0
      have hemp : Vs = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        have h1 := hVs v hv; have h2 : (0 : ℝ) < (v : ℕ) := by exact_mod_cast v.pos
        linarith only [h1, h2, hV0]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hF_card : (F.card : ℝ) ≤ 2 * x^(3 : ℕ) := hF.trans (mul_le_mul_of_nonneg_left hWX zero_le_two)
  have hcellL1_le : DITail.cellL1 Us Vs F Cs B ≤ 15 * x^(8 : ℕ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
    rw [DITail.cellL1_eq]
    have hcoeff : DITail.coefficientL1 Us Vs F B ≤
        Real.sqrt ((Us.card : ℝ) * (Vs.card : ℝ) * (F.card : ℝ)) *
          Real.sqrt (DITail.coefficientMass Us Vs F B) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Us ×ˢ Vs) ×ˢ F) (fun _ => (1 : ℝ))
        (fun a => ‖B a.1.1 a.1.2 a.2‖)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul,
        Finset.sum_product] at hcs
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs
    have hcard_prod : ((Us.card : ℝ) * (Vs.card : ℝ) * (F.card : ℝ)) ≤ 9 * x^(10 : ℕ) := by
      have h1 : (Us.card : ℝ) * (Vs.card : ℝ) * (F.card : ℝ) ≤ (2 * x^(3 : ℕ)) * (2 * x^(3 : ℕ)) * (2 * x^(3 : ℕ)) :=
        mul_le_mul (mul_le_mul hUs_card hVs_card (Nat.cast_nonneg _) (by positivity))
          hF_card (Nat.cast_nonneg _) (by positivity)
      have h2 : 8 * x^(9 : ℕ) ≤ 9 * x^(10 : ℕ) := by
        have hx9 : x^(9 : ℕ) ≤ x^(10 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
        nlinarith only [hx9, show 0 ≤ x^(9 : ℕ) by positivity]
      linarith only [h1, h2, show (2 * x^(3 : ℕ)) * (2 * x^(3 : ℕ)) * (2 * x^(3 : ℕ)) = 8 * x^(9 : ℕ) by ring]
    have hsq : Real.sqrt ((Us.card : ℝ) * (Vs.card : ℝ) * (F.card : ℝ)) ≤ 3 * x^(5 : ℕ) := by
      calc _ ≤ Real.sqrt (9 * x^(10 : ℕ)) := Real.sqrt_le_sqrt hcard_prod
        _ = Real.sqrt ((3 * x^(5 : ℕ))^2) := by congr 1; ring
        _ = 3 * x^(5 : ℕ) := Real.sqrt_sq (by positivity)
    have hl1_nn : 0 ≤ DITail.coefficientL1 Us Vs F B :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    calc (Cs.card : ℝ) * DITail.coefficientL1 Us Vs F B
        ≤ (5 * x^(3 : ℕ)) * (Real.sqrt ((Us.card : ℝ) * (Vs.card : ℝ) * (F.card : ℝ)) *
            Real.sqrt (DITail.coefficientMass Us Vs F B)) :=
          mul_le_mul hCs_card hcoeff hl1_nn (by positivity)
      _ ≤ (5 * x^(3 : ℕ)) * ((3 * x^(5 : ℕ)) * Real.sqrt (DITail.coefficientMass Us Vs F B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) (by positivity)
      _ = 15 * x^(8 : ℕ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by ring
  refine hraw.trans ?_
  have hpre : 4 * D * C_j * Y^j * H * (15 * x^(8 : ℕ)) ≤ x^(-90 : ℝ) := by
    have h1 : 4 * D * C_j * Y^j * H * (15 * x^(8 : ℕ)) ≤
        4 * x^(3 : ℕ) * C_j * x^(-120 : ℝ) * (30 * x^(7 : ℕ)) * (15 * x^(8 : ℕ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDX (by norm_num)) hCj_nn)
            hYj (pow_nonneg hY_nn j) (by positivity))
          hH_ub hH0.le (by positivity)) (by positivity)
    have h2 : 4 * x^(3 : ℕ) * C_j * x^(-120 : ℝ) * (30 * x^(7 : ℕ)) * (15 * x^(8 : ℕ)) =
        (1800 * C_j) * (x^(18 : ℕ) * x^(-120 : ℝ)) := by ring
    have h3 : (1800 * C_j) * (x^(18 : ℕ) * x^(-120 : ℝ)) ≤ x * (x^(18 : ℕ) * x^(-120 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hxCj]) (by positivity)
    have h4 : x * (x^(18 : ℕ) * x^(-120 : ℝ)) = x^(-101 : ℝ) := by
      rw [← Real.rpow_natCast x 18, ← Real.rpow_add hxpos]
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]; congr 1; norm_num
    exact h1.trans (h2.trans_le (h3.trans (h4.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))))
  calc 4 * D * C_j * Y^j * H * DITail.cellL1 Us Vs F Cs B
      ≤ 4 * D * C_j * Y^j * H * (15 * x^(8 : ℕ) * Real.sqrt (DITail.coefficientMass Us Vs F B)) :=
        mul_le_mul_of_nonneg_left hcellL1_le (by positivity)
    _ = (4 * D * C_j * Y^j * H * (15 * x^(8 : ℕ))) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by ring
    _ ≤ x^(-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) :=
        mul_le_mul_of_nonneg_right hpre (Real.sqrt_nonneg _)

set_option maxHeartbeats 1300000 in
private theorem largeP_firstMassBudget_le_eps {C_init ε₀ U V P F : ℝ}
    (hCinit : 1 ≤ C_init) (hε₀ : 0 < ε₀)
    (hinit : ∀ {L P' Y : ℝ}, 1 ≤ L → 1 ≤ P' → ∀ (hY : 1 ≤ Y),
      IntervalMean.intervalSup L Y P' (zero_lt_one.trans_le hY) ≤
        C_init * (2 * L * P' * Y)^ε₀ * P' * (L + P' + Y))
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hPL : U * V < P) (hF : 1 ≤ F) :
    let hP : 0 < P := lt_trans (lt_of_lt_of_le zero_lt_one hL) hPL
    firstMassBudget U V P P F hP ≤
      (16 * Real.exp 301000 + 18 * C_init) * F * (8 * P^3)^ε₀ * P^2 := by
  intro hP
  have hP1 : 1 ≤ P := hL.trans hPL.le
  have hUV_pos : 0 < U * V := mul_pos hU hV
  have h8P3_ge1 : 1 ≤ 8 * P^3 := by have h1 : 1 ≤ P^3 := one_le_pow₀ hP1; linarith only [h1]
  have hrpow_ge1 : 1 ≤ (8 * P^3)^ε₀ := Real.one_le_rpow h8P3_ge1 hε₀.le
  have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
      16 * Real.exp 301000 * F * (8 * P^3)^ε₀ * P^2 := by
    have h1 : (1 + P / (U * V)) * (U * V) = U * V + P := by field_simp [hUV_pos.ne']
    have h2 : (1 + P / (U * V)) * (U * V) * P ≤ 2 * P^2 := by rw [h1]; nlinarith only [hPL, hP]
    have h3 : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤ 16 * Real.exp 301000 * P^2 := by
      have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * Real.exp 301000 by positivity); linarith only [hm]
    have hF1 : 1 ≤ F * (8 * P^3)^ε₀ := one_le_mul_of_one_le_of_one_le hF hrpow_ge1
    refine h3.trans ?_
    have hm := mul_le_mul_of_nonneg_right hF1 (show 0 ≤ 16 * Real.exp 301000 * P^2 by positivity)
    linarith only [hm]
  have hint_k (k : ℝ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      IntervalMean.intervalSup (k * (U * V)) P P hP ≤ 6 * C_init * (8 * P^3)^ε₀ * P^2 := by
    have hkL : 1 ≤ k * (U * V) := one_le_mul_of_one_le_of_one_le hk1 hL
    have hib := hinit hkL hP1 hP1
    have harg : 2 * (k * (U * V)) * P * P ≤ 8 * P^3 := by
      have h1 : k * (U * V) ≤ 4 * P := by nlinarith only [hk4, hPL, hUV_pos]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (sq_nonneg P)
      linarith only [h2]
    have hrp : (2 * (k * (U * V)) * P * P)^ε₀ ≤ (8 * P^3)^ε₀ := Real.rpow_le_rpow (by positivity) harg hε₀.le
    have hsum_le : k * (U * V) + P + P ≤ 6 * P := by nlinarith only [hk4, hPL, hUV_pos]
    refine hib.trans ?_
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hrp (by linarith only [hCinit]))
      (mul_le_mul_of_nonneg_left hsum_le hP.le) (by positivity) (by positivity)
    linarith only [hm]
  have h1 := hint_k 1 le_rfl (by norm_num); rw [one_mul] at h1
  have h2 := hint_k 2 (by norm_num) (by norm_num)
  have h4 := hint_k 4 (by norm_num) le_rfl
  unfold firstMassBudget
  have h3sum : F * (IntervalMean.intervalSup (U * V) P P hP +
      IntervalMean.intervalSup (2 * (U * V)) P P hP +
      IntervalMean.intervalSup (4 * (U * V)) P P hP) ≤
      18 * C_init * F * (8 * P^3)^ε₀ * P^2 := by
    have hs := add_le_add (add_le_add h1 h2) h4
    have hm := mul_le_mul_of_nonneg_left hs (by linarith only [hF] : 0 ≤ F)
    linarith only [hm]
  linarith only [hreg, h3sum]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem largeP_source_square_bound_eps {C_init ε₀ U V D C P Q Y F E : ℝ}
    (hCinit : 1 ≤ C_init) (hε₀ : 0 < ε₀)
    (hinit : ∀ {L P' Y' : ℝ}, 1 ≤ L → 1 ≤ P' → ∀ (hY' : 1 ≤ Y'),
      IntervalMean.intervalSup L Y' P' (zero_lt_one.trans_le hY') ≤
        C_init * (2 * L * P' * Y')^ε₀ * P' * (L + P' + Y'))
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hPL : U * V < P) (hQ : 0 < Q) (hQL : Q ≤ U * V) (hY : 1 ≤ Y) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    let hP : 0 < P := lt_trans (lt_of_lt_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hU.le hV)) hPL
    (2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
      wideBudget U V P Q (C / (2 * Real.pi)) D Y F E hP)^2 ≤
      (4 * Real.pi^4 * (Real.exp 1000000)^2 *
        (20480000 + 32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) *
          (16 * Real.exp 301000 + 18 * C_init))) *
        F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 *
        (6 * correctedKSq U V Q C D) * E := by
  intro hP
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hUV1 : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU.le hV
  have hUV0 : 0 < U * V := mul_pos hU0 hV0
  have hP1 : 1 ≤ P := hUV1.trans hPL.le
  have hlog1 : 1 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  have hlog2 : 1 ≤ (1 + Real.log (2 * Y))^2 := by nlinarith only [hlog1]
  have hrpow1 : 1 ≤ (8 * P^3)^ε₀ :=
    Real.one_le_rpow (by have := one_le_pow₀ hP1 (n := 3); linarith only [this]) hε₀.le
  have hFR1 : 1 ≤ F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hrpow1) hlog2
  have hq2 : 1 + Q / (U * V) ≤ 2 := by
    have := (div_le_one hUV0).mpr hQL; linarith only [this]
  have hp2 : 1 + P / (U * V) ≤ 2 * (P / (U * V)) := by
    have : 1 ≤ P / (U * V) := (one_le_div hUV0).mpr hPL.le
    linarith only [this]
  have hsq_ab : wideBudget U V P Q (C / (2 * Real.pi)) D Y F E hP^2 ≤
      2 * holomorphicSourceBudget U V P Q D E^2 +
      2 * wideFamily U V P Q (C / (2 * Real.pi)) D Y 1
        (firstMassBudget U V P P F hP) E^2 := by
    unfold wideBudget
    nlinarith only [sq_nonneg (holomorphicSourceBudget U V P Q D E -
      wideFamily U V P Q (C / (2 * Real.pi)) D Y 1 (firstMassBudget U V P P F hP) E)]
  have hholo_sq : 2 * holomorphicSourceBudget U V P Q D E^2 ≤
      20480000 * D^2 * U * P^2 * E := by
    unfold holomorphicSourceBudget
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_pos hV0 hP).le, Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
    have hprod : (1 + P / (U * V)) * (1 + Q / (U * V)) ≤ 4 * (P / (U * V)) := by
      have hm := mul_le_mul hp2 hq2 (by positivity) (by positivity); linarith only [hm]
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * (1600^2 * D^2 * U^2 * (V * P) * E) by positivity)
    have hrhs : 2 * (1600^2 * D^2 * U^2 * (V * P) * E) * (4 * (P / (U * V))) =
        20480000 * D^2 * U * P^2 * E := by field_simp [hU0.ne', hV0.ne']; ring
    linarith only [hmul, hrhs]
  let M_c : ℝ := 16 * Real.exp 301000 + 18 * C_init
  have hMc_nn : 0 ≤ M_c := by dsimp only [M_c]; positivity
  have hmass := largeP_firstMassBudget_le_eps hCinit hε₀ hinit hU0 hV0 hUV1 hPL hF
  have hspec_sq :
      2 * wideFamily U V P Q (C / (2 * Real.pi)) D Y 1
        (firstMassBudget U V P P F hP) E^2 ≤
      (32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) * M_c) *
        F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 *
        (largePGain V P (C / (2 * Real.pi))^2 * D^2 * U * P^2) * E := by
    unfold wideFamily
    have hA_nn : 0 ≤ firstMassBudget U V P P F hP := firstMassBudget_nonneg hU0 hV0 hP hP (by linarith only [hF])
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hstep1 : firstMassBudget U V P P F hP * (1 + Q / (U * V)) ≤ (M_c * F * (8 * P^3)^ε₀ * P^2) * 2 :=
      mul_le_mul hmass hq2 (by positivity) (by positivity)
    have hpre_nn : 0 ≤ 2 * (2^2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * 1)^2 *
        largePGain V P (C / (2 * Real.pi))^2 * (2 * D^2 * U) *
        (Real.exp 301000 + 100000000) * E) := by positivity
    have hm := mul_le_mul_of_nonneg_left hstep1 hpre_nn
    refine (by ring : _ = _).trans_le (hm.trans_eq ?_); ring
  let P₀ : ℝ := 2 * V * C / D
  have hP0_pos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hnat_P2 : P^2 * naturalGain P₀ P^2 ≤ P₀^2 := by
    unfold naturalGain
    by_cases hle : P ≤ P₀
    · have h1 : min 1 ((P₀ / P)^2) ≤ 1 := min_le_left _ _
      have h2 : min 1 ((P₀ / P)^2)^2 ≤ 1 := by
        have hnn : 0 ≤ min 1 ((P₀ / P)^2) := le_min zero_le_one (sq_nonneg _)
        nlinarith only [hnn, h1]
      calc P^2 * min 1 ((P₀ / P)^2)^2 ≤ P^2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg P)
        _ = P^2 := mul_one _
        _ ≤ P₀^2 := pow_le_pow_left₀ hP.le hle 2
    · push Not at hle
      have h1 : min 1 ((P₀ / P)^2) ≤ (P₀ / P)^2 := min_le_right _ _
      have hnn : 0 ≤ min 1 ((P₀ / P)^2) := le_min zero_le_one (sq_nonneg _)
      have h2 : min 1 ((P₀ / P)^2)^2 ≤ ((P₀ / P)^2)^2 := pow_le_pow_left₀ hnn h1 2
      have h3 : (P₀ / P)^2 ≤ 1 := by
        have hlt : P₀ / P ≤ 1 := (div_le_one hP).mpr hle.le
        have hnn2 : 0 ≤ P₀ / P := div_nonneg hP0_pos.le hP.le
        nlinarith only [hnn2, hlt]
      calc P^2 * min 1 ((P₀ / P)^2)^2 ≤ P^2 * ((P₀ / P)^2)^2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg P)
        _ = P₀^2 * (P₀ / P)^2 := by field_simp [hP.ne']
        _ ≤ P₀^2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg P₀)
        _ = P₀^2 := mul_one _
  have hnat_P1 : P * naturalGain P₀ P^2 ≤ P₀ := natural_mass hP0_pos hP
  have hC_div : C / (2 * Real.pi) ≤ C :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
      (le_mul_of_one_le_right hC.le (by linarith only [Real.pi_gt_three]))
  have hG_sq : largePGain V P (C / (2 * Real.pi))^2 ≤ 1 + C * Real.sqrt V / P :=
    (largePGain_sq_le hV0 hP (by positivity)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_div (Real.sqrt_nonneg V)) hP.le))
  have hK_term1 : C^2 * V^2 * U ≤ correctedKSq U V Q C D := by
    unfold correctedKSq
    have h1 : C^2 * V^2 * U ≤ C * V * (U * V + Q) * (C + D * U) := by
      have hm := mul_le_mul (by linarith only [hQ] : U * V ≤ U * V + Q)
        (by have : 0 ≤ D * U := mul_nonneg hD.le hU0.le; linarith only [this] : C ≤ C + D * U) hC.le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm (mul_nonneg hC.le hV0.le)
      linarith only [hm2]
    have h2 : 0 ≤ C^2 * D * V * Real.sqrt ((U * V + Q) * U) + D^2 * Q * U := by positivity
    linarith only [h1, h2]
  have hK_term2 : C^2 * D * U * V * Real.sqrt V ≤ correctedKSq U V Q C D := by
    unfold correctedKSq
    have hsq : U * Real.sqrt V ≤ Real.sqrt ((U * V + Q) * U) := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt hV0.le]; nlinarith only [hU0, hQ]
    have h2 : C^2 * D * U * V * Real.sqrt V ≤ C^2 * D * V * Real.sqrt ((U * V + Q) * U) := by
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C^2 * D * V by positivity); linarith only [hm]
    have h1 : 0 ≤ C * V * (U * V + Q) * (C + D * U) := by positivity
    have h3 : 0 ≤ D^2 * Q * U := by positivity
    linarith only [h1, h2, h3]
  have hcore1 : D^2 * U * P^2 * naturalGain P₀ P^2 ≤ 4 * correctedKSq U V Q C D := by
    calc D^2 * U * P^2 * naturalGain P₀ P^2 = D^2 * U * (P^2 * naturalGain P₀ P^2) := by ring
      _ ≤ D^2 * U * P₀^2 := mul_le_mul_of_nonneg_left hnat_P2 (by positivity)
      _ = 4 * (C^2 * V^2 * U) := by dsimp only [P₀]; field_simp [hD.ne']; norm_num
      _ ≤ 4 * correctedKSq U V Q C D := mul_le_mul_of_nonneg_left hK_term1 (by norm_num)
  have hcore2 : largePGain V P (C / (2 * Real.pi))^2 * D^2 * U * P^2 * naturalGain P₀ P^2 ≤
      6 * correctedKSq U V Q C D := by
    have h1 : (1 + C * Real.sqrt V / P) * (D^2 * U * P^2 * naturalGain P₀ P^2) =
        D^2 * U * (P^2 * naturalGain P₀ P^2) + C * Real.sqrt V * D^2 * U * (P * naturalGain P₀ P^2) := by
      field_simp [hP.ne']
    calc largePGain V P (C / (2 * Real.pi))^2 * D^2 * U * P^2 * naturalGain P₀ P^2
        = largePGain V P (C / (2 * Real.pi))^2 * (D^2 * U * P^2 * naturalGain P₀ P^2) := by ring
      _ ≤ (1 + C * Real.sqrt V / P) * (D^2 * U * P^2 * naturalGain P₀ P^2) :=
          mul_le_mul_of_nonneg_right hG_sq (by positivity)
      _ = D^2 * U * (P^2 * naturalGain P₀ P^2) + C * Real.sqrt V * D^2 * U * (P * naturalGain P₀ P^2) := h1
      _ ≤ D^2 * U * P₀^2 + C * Real.sqrt V * D^2 * U * P₀ := add_le_add (mul_le_mul_of_nonneg_left hnat_P2 (by positivity))

            (mul_le_mul_of_nonneg_left hnat_P1 (by positivity))
      _ = 4 * (C^2 * V^2 * U) + 2 * (C^2 * D * U * V * Real.sqrt V) := by
          dsimp only [P₀]; field_simp [hD.ne']; ring
      _ ≤ 6 * correctedKSq U V Q C D := by linarith only [hK_term1, hK_term2]
  have hKnn : 0 ≤ correctedKSq U V Q C D := correctedKSq_nonneg hU0.le hV0.le hQ.le hC.le hD.le
  have hcore1_6 : D^2 * U * P^2 * naturalGain P₀ P^2 ≤ 6 * correctedKSq U V Q C D :=
    hcore1.trans (by linarith only [hKnn])
  have hfixed_sq : (2 * Real.pi^2 * fixedSourceCost 0 P₀ P)^2 =
      4 * Real.pi^4 * (Real.exp 1000000)^2 * naturalGain P₀ P^2 := by rw [fixedSourceCost_zero]; ring
  rw [mul_pow, hfixed_sq]
  have hS_nn : 0 ≤ 4 * Real.pi^4 * (Real.exp 1000000)^2 := by positivity
  have htermA : naturalGain P₀ P^2 * (2 * holomorphicSourceBudget U V P Q D E^2) ≤
      20480000 * F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * (6 * correctedKSq U V Q C D) * E := by
    have h1 := mul_le_mul_of_nonneg_left hholo_sq (sq_nonneg (naturalGain P₀ P))
    have h2 : naturalGain P₀ P^2 * (20480000 * D^2 * U * P^2 * E) =
        20480000 * (D^2 * U * P^2 * naturalGain P₀ P^2) * E := by ring
    have h3 : 20480000 * (D^2 * U * P^2 * naturalGain P₀ P^2) * E ≤
        20480000 * (6 * correctedKSq U V Q C D) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore1_6 (by norm_num)) hE
    have h4 : 20480000 * (6 * correctedKSq U V Q C D) * E ≤
        20480000 * (F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2) * (6 * correctedKSq U V Q C D) * E := by
      have hm := mul_le_mul_of_nonneg_right hFR1 (show 0 ≤ 20480000 * (6 * correctedKSq U V Q C D) * E by positivity)
      linarith only [hm]
    exact (h1.trans_eq h2).trans (h3.trans (h4.trans_eq (by ring)))
  have htermB : naturalGain P₀ P^2 *
        (2 * wideFamily U V P Q (C / (2 * Real.pi)) D Y 1 (firstMassBudget U V P P F hP) E^2) ≤
      (32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) * M_c) *
        F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * (6 * correctedKSq U V Q C D) * E := by
    have h1 := mul_le_mul_of_nonneg_left hspec_sq (sq_nonneg (naturalGain P₀ P))
    have h2 : naturalGain P₀ P^2 * ((32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) * M_c) *
          F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 *
          (largePGain V P (C / (2 * Real.pi))^2 * D^2 * U * P^2) * E) =
        ((32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) * M_c) *
          F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * E) *
          (largePGain V P (C / (2 * Real.pi))^2 * D^2 * U * P^2 * naturalGain P₀ P^2) := by ring
    have h3 := mul_le_mul_of_nonneg_left hcore2 (show 0 ≤ (32 * (Real.exp 200)^2 *
        (Real.exp 301000 + 100000000) * M_c) * F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * E by positivity)
    exact (h1.trans_eq h2).trans (h3.trans_eq (by ring))
  calc 4 * Real.pi^4 * (Real.exp 1000000)^2 * naturalGain P₀ P^2 *
        wideBudget U V P Q (C / (2 * Real.pi)) D Y F E hP^2
      = (4 * Real.pi^4 * (Real.exp 1000000)^2) *
          (naturalGain P₀ P^2 * wideBudget U V P Q (C / (2 * Real.pi)) D Y F E hP^2) := by ring
    _ ≤ (4 * Real.pi^4 * (Real.exp 1000000)^2) *
          (naturalGain P₀ P^2 * (2 * holomorphicSourceBudget U V P Q D E^2) +
           naturalGain P₀ P^2 * (2 * wideFamily U V P Q (C / (2 * Real.pi)) D Y 1
             (firstMassBudget U V P P F hP) E^2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hS_nn
        have hm := mul_le_mul_of_nonneg_left hsq_ab (sq_nonneg (naturalGain P₀ P)); linarith only [hm]
    _ ≤ (4 * Real.pi^4 * (Real.exp 1000000)^2) *
          (20480000 * F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * (6 * correctedKSq U V Q C D) * E +
           (32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) * M_c) *
              F * (8 * P^3)^ε₀ * (1 + Real.log (2 * Y))^2 * (6 * correctedKSq U V Q C D) * E) :=
        mul_le_mul_of_nonneg_left (add_le_add htermA htermB) hS_nn
    _ = _ := by dsimp only [M_c]; ring

set_option maxHeartbeats 700000 in
lemma sharedShortPhysicalBlock_eq_double_sum {D C : ℝ} (hD : 0 < D) (_hC : 0 < C)
    (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) D C
      (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats C) (fun u v w => B u v w) =
    ∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow V,
      ∑ k ∈ FactorRow.diNaturalWindow W,
        B u v (FouvryCells.diSign negative k) *
          ∑ c ∈ Finset.Icc 1 ⌈5 * C⌉₊, ∑ d ∈ Finset.Icc 1 ⌈5 * D⌉₊,
            if Nat.Coprime (d * u) (c * v) then
              (FouvryCells.spectralWeight C c : ℂ) * (FouvryCells.spectralWeight D d : ℂ) *
                FactorRow.diNaturalPhase (d * u) (c * v) (FouvryCells.diSign negative k)
            else 0 := by
  unfold sharedShortPhysicalBlock
  refine FouvryCells.sumDiWindow U _ _ fun u => ?_
  refine FouvryCells.sumDiWindow V _ _ fun v => ?_
  rw [sharedShortSignedWindow_sum]
  refine sum_congr rfl fun k _ => congrArg (B u.val v.val (FouvryCells.diSign negative k) * ·) ?_
  unfold typeISecondCompactPNats
  refine FouvryCells.sumPNats _ (fun n hn => (mem_Icc.mp hn).1) _ _ fun c => ?_
  rw [FouvryCells.spectralWeight_tsum hD, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [FouvryCells.integralReciprocal_cell, schwartzPhi_apply]
  change ((FouvryCells.spectralWeight C c.val : ℂ) * _) = _
  have hsign : typeIFirstSignedFrequency negative k = FouvryCells.diSign negative k := by
    unfold typeIFirstSignedFrequency FouvryCells.diSign; split_ifs <;> rfl
  rw [hsign]; split_ifs <;> ring

def diCompletionLoss (η : ℝ) : ℝ := min (1 / (10 : ℝ)^12) (η / 200)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem physical_classical_bound_unrestricted_eps {η : ℝ} (hη : 0 < η) :
    ∃ C_DI x_DI : ℝ, 1 ≤ C_DI ∧ 100000 ≤ x_DI ∧
      ∀ {x U V D C Q : ℝ},
        x_DI ≤ x →
        1 < U → 1 ≤ V → 1 ≤ Q → Q ≤ U * V →
        1 ≤ D → D ≤ x^(3 : ℕ) →
        1 ≤ C → C ≤ x^(3 : ℕ) →
        U ≤ x^(3 : ℕ) → V ≤ x^(3 : ℕ) → Q ≤ x^(3 : ℕ) →
        4 * (U * V) ≤ x^(3 : ℕ) →
        ∀ (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ),
          (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss η) x V C D) + 1),
            100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) →
          (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss η) x V C D) + 1),
            sourceWindowY U V C (secondHWindowScale j) Q ≤ x^(3 : ℕ)) →
          ‖∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow V,
              ∑ k ∈ FactorRow.diNaturalWindow Q,
                B u v (FouvryCells.diSign negativeW k) *
                  ∑ c ∈ Finset.Icc 1 ⌈5 * C⌉₊, ∑ d ∈ Finset.Icc 1 ⌈5 * D⌉₊,
                    if Nat.Coprime (d * u) (c * v) then
                      (FouvryCells.spectralWeight C c : ℂ) *
                        (FouvryCells.spectralWeight D d : ℂ) *
                        FactorRow.diNaturalPhase (d * u) (c * v) (FouvryCells.diSign negativeW k)
                    else 0‖^2 ≤
            C_DI * x^η *
              correctedKSq U V Q C D *
              (∑ u ∈ FactorRow.diNaturalWindow U, ∑ v ∈ FactorRow.diNaturalWindow V,
                ∑ k ∈ FactorRow.diNaturalWindow Q,
                  ‖B u v (FouvryCells.diSign negativeW k)‖^2) := by
  let δ_sp : ℝ := diCompletionLoss η
  have hδ_pos : 0 < δ_sp := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ_sp ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  let d₀ : ℝ := min (1 / 10 : ℝ) (η / 100)
  have hd₀_pos : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀_le : d₀ ≤ 1 / 10 := min_le_left _ _
  let ε₀ : ℝ := d₀ / 10
  have hε₀_pos : 0 < ε₀ := by positivity
  let ω₀ : ℝ := η / 20
  have hω₀_pos : 0 < ω₀ := by positivity
  obtain ⟨C_init, hCinit1, hinit⟩ := interval_initial_bound_eps hε₀_pos
  obtain ⟨C_avg, hCavg1, havg⟩ := interval_average_bound_param hd₀_pos hd₀_le
  obtain ⟨C_div, hCdiv1, hdiv_bd⟩ := divisor_card_rpow_le hω₀_pos
  obtain ⟨x_tail, hxtail_ge, htail_eps⟩ := rounded_compact_tail_eps hδ_pos (hδ_le1.trans (by norm_num))
  obtain ⟨C_lg4, hClg4_1, hClg4⟩ := one_add_log_pow_le_rpow (by positivity : 0 < η / 10) 4
  obtain ⟨C_lg6, hClg6_1, hClg6⟩ := one_add_log_pow_le_rpow hη 6
  let C_mass : ℝ := 16 * Real.exp 301000 + 32 * C_avg
  have hCmass_ge1 : 1 ≤ C_mass := by dsimp only [C_mass]; linarith only [hCavg1, Real.exp_pos 301000]
  let C_small : ℝ := fullSourceSquareConstant * C_mass
  let C_large : ℝ :=
    6 * (4 * Real.pi^4 * (Real.exp 1000000)^2 *
      (20480000 + 32 * (Real.exp 200)^2 * (Real.exp 301000 + 100000000) *
        (16 * Real.exp 301000 + 18 * C_init)))
  let C_uni : ℝ := max (max C_small C_large) 1
  have hCuni_ge1 : 1 ≤ C_uni := le_max_right _ _
  have hCsm_le : C_small ≤ C_uni := (le_max_left _ _).trans (le_max_left _ _)
  have hClg_le : C_large ≤ C_uni := (le_max_right _ _).trans (le_max_left _ _)
  let C_z : ℝ := 320000 * 64 * 64 * C_lg6
  let C_s : ℝ := 4 * 900 * 16 * C_uni * C_div * C_lg4
  let C_DI : ℝ := 3 * (C_z + C_s + 1)
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; linarith only [hCuni_ge1, hCdiv1, hClg4_1, show (0 : ℝ) ≤ 4 * 900 * 16 by norm_num, mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 * 900 * 16 by norm_num) (by linarith only [hCuni_ge1])) (by linarith only [hCdiv1])) (by linarith only [hClg4_1])]
  refine ⟨C_DI, x_tail, by dsimp only [C_DI]; linarith only [hCz_nn, hCs_nn], hxtail_ge, ?_⟩
  intro x U V D C Q hx hU hV hQ hQL hD hDX hC hCX hUX hVX hQX hlevel negativeW B hYlo hYhi
  have hx100k : (100000 : ℝ) ≤ x := hxtail_ge.trans hx
  have hx1 : 1 ≤ x := by linarith only [hx100k]
  have hxpos : 0 < x := by linarith only [hx1]
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hUV1 : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU.le hV
  have hUV0 : 0 < U * V := mul_pos hU0 hV0
  let Yc : ℝ := completionHeight δ_sp x V C D
  let J : ℕ := secondHRoundIndex Yc
  let F : ℝ := C_div * x^(3 * ω₀)
  let Ycap : ℝ := x^(3 : ℕ)
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  have hF1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hCdiv1 (Real.one_le_rpow hx1 (by positivity))
  have hYcap1 : 1 ≤ Ycap := one_le_pow₀ hx1
  have hE_nn : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hK_nn : 0 ≤ correctedKSq U V Q C D := correctedKSq_nonneg hU0.le hV0.le hQ0.le hC0.le hD0.le
  have hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F := by
    intro l _ hl
    have hl_le : ((l : ℕ) : ℝ) ≤ x^(3 : ℕ) := hl.trans hlevel
    calc ((l : ℕ).divisors.card : ℝ) ≤ C_div * ((l : ℕ) : ℝ)^ω₀ := hdiv_bd l.pos
      _ ≤ C_div * (x^(3 : ℕ))^ω₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hl_le hω₀_pos.le) (by linarith only [hCdiv1])
      _ = F := by dsimp only [F]; congr 1; rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hxpos.le]; congr 1

  have hYc2 : 2 ≤ Yc := completionHeight_ge_two hx1 hδ_pos.le
  have hYc_ub : Yc ≤ x^(7 : ℕ) := by
    have hmax_le : max 1 (V * C / D) ≤ x^(6 : ℕ) :=
      max_le (one_le_pow₀ hx1) ((div_le_self (mul_pos hV0 hC0).le hD).trans
        ((mul_le_mul hVX hCX hC0.le (by positivity)).trans_eq (by ring)))
    have h10x : 10 * x^δ_sp ≤ x := by
      have h1 : x^δ_sp ≤ x^(1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hδ_le1
      have h2 : 10 ≤ x^(1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hxpos.le]; linarith only [hx100k]
      calc 10 * x^δ_sp ≤ x^(1 / 2 : ℝ) * x^(1 / 2 : ℝ) :=
            mul_le_mul h2 h1 (Real.rpow_nonneg hxpos.le _) (by positivity)
        _ = x := by rw [← Real.rpow_add hxpos]; norm_num
    dsimp only [Yc]; unfold completionHeight
    calc 10 * x^δ_sp * max 1 (V * C / D) ≤ x * x^(6 : ℕ) :=
          mul_le_mul h10x hmax_le (le_trans zero_le_one (le_max_left _ _)) hxpos.le
      _ = x^(7 : ℕ) := by ring
  have hP_ub (j : ℕ) (hj : j ∈ Finset.range (J + 1)) : secondHWindowScale j ≤ x^(8 : ℕ) := by
    have hj' : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    have hend : secondHWindowEnd j ≤ secondHRoundHeight Yc :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
    have h3Y : (secondHWindowEnd j : ℝ) ≤ 3 * Yc :=
      (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds (by linarith only [hYc2])).2
    have hsc : secondHWindowScale j ≤ 3 / 2 * Yc := by unfold secondHWindowScale; linarith only [h3Y]
    calc secondHWindowScale j ≤ 3 / 2 * x^(7 : ℕ) := hsc.trans (mul_le_mul_of_nonneg_left hYc_ub (by norm_num))
      _ ≤ x * x^(7 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx100k]) (by positivity)
      _ = x^(8 : ℕ) := by ring
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 30 * (1 + Real.log x) := by
    have h3J : (secondHRoundHeight Yc : ℝ) ≤ 3 * Yc := (secondHRoundHeight_bounds (by linarith only [hYc2])).2
    have hdef : 3 * 2^J - 1 = secondHRoundHeight Yc := rfl
    have h2J_le : (2 : ℝ)^J ≤ 2 * Yc := by
      have hnat : 3 * 2^J ≤ secondHRoundHeight Yc + 1 := by omega
      have hreal : (3 : ℝ) * (2 : ℝ)^J ≤ (secondHRoundHeight Yc : ℝ) + 1 := by exact_mod_cast hnat
      linarith only [hreal, h3J, hYc2]
    have h2J_x : (2 : ℝ)^J ≤ x^(8 : ℕ) := by
      calc (2 : ℝ)^J ≤ 2 * x^(7 : ℕ) := h2J_le.trans (mul_le_mul_of_nonneg_left hYc_ub zero_le_two)
        _ ≤ x * x^(7 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx100k]) (by positivity)
        _ = x^(8 : ℕ) := by ring
    have hlog := Real.log_le_log (pow_pos (by norm_num) J) h2J_x
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith only [this]
    have hJ_log : (J : ℝ) ≤ 16 * Real.log x := by
      have h1 : (J : ℝ) * (1 / 2 : ℝ) ≤ (J : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg J)
      norm_num only [Nat.cast_ofNat] at hlog
      linarith only [h1, hlog]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    push_cast; linarith only [hJ_log, hlog_nn]

  have havg_mass {P : ℝ} (hP1 : 1 ≤ P) (hPL : P ≤ U * V) :
      firstMassBudget U V P ((U * V)^2 / P) F (by positivity) ≤
        (C_mass * F * (U * V)^(5 * d₀)) * (U * V) * P := by
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hZ : 0 < (U * V)^2 / P := by positivity
    have hZ2 : 0 < (2 * (U * V))^2 / P := by positivity
    have hZ4 : 0 < (4 * (U * V))^2 / P := by positivity
    have h1 := havg hUV1 hP1 hPL
    have h2 : IntervalMean.intervalSup (2 * (U * V)) ((U * V)^2 / P) P hZ ≤
        C_avg * (2 * (U * V))^(1 + 5 * d₀) * P :=
      (intervalSup_mono_height (2 * (U * V)) hZ hZ2 hP0
        (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (U * V)]) hP0.le)).trans
        (havg (by linarith only [hUV1]) hP1 (by linarith only [hPL, hUV1]))
    have h4 : IntervalMean.intervalSup (4 * (U * V)) ((U * V)^2 / P) P hZ ≤
        C_avg * (4 * (U * V))^(1 + 5 * d₀) * P :=
      (intervalSup_mono_height (4 * (U * V)) hZ hZ4 hP0
        (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (U * V)]) hP0.le)).trans
        (havg (by linarith only [hUV1]) hP1 (by linarith only [hPL, hUV1]))
    have hsc_k (k : ℝ) (hk : 1 ≤ k) : (k * (U * V))^(1 + 5 * d₀) ≤ k^(2 : ℕ) * (U * V)^(1 + 5 * d₀) := by
      rw [Real.mul_rpow (by linarith only [hk]) hUV0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hUV0.le _)
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hk (by linarith only [hd₀_le] : 1 + 5 * d₀ ≤ 2)
    have hLP : U * V ≤ (U * V)^(1 + 5 * d₀) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hUV1 (by linarith only [hd₀_pos] : (1 : ℝ) ≤ 1 + 5 * d₀)
    have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
        16 * Real.exp 301000 * F * (U * V)^(1 + 5 * d₀) * P := by
      have hr : 1 + P / (U * V) ≤ 2 := by have := (div_le_one hUV0).mpr hPL; linarith only [this]
      have hstep1 : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤ 16 * Real.exp 301000 * (U * V) * P := by
        have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8 * Real.exp 301000 * (U * V) * P by positivity)
        linarith only [hm]
      have hFLP : U * V ≤ F * (U * V)^(1 + 5 * d₀) :=
        hLP.trans (le_mul_of_one_le_left (Real.rpow_nonneg hUV0.le _) hF1)
      refine hstep1.trans ?_
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFLP (show 0 ≤ 16 * Real.exp 301000 by positivity)) hP0.le
      linarith only [hm]
    have hsum3 : IntervalMean.intervalSup (U * V) ((U * V)^2 / P) P hZ +
        IntervalMean.intervalSup (2 * (U * V)) ((U * V)^2 / P) P hZ +
        IntervalMean.intervalSup (4 * (U * V)) ((U * V)^2 / P) P hZ ≤
        32 * C_avg * (U * V)^(1 + 5 * d₀) * P := by
      have h2' := h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsc_k 2 (by norm_num)) (by linarith only [hCavg1])) hP0.le)
      have h4' := h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsc_k 4 (by norm_num)) (by linarith only [hCavg1])) hP0.le)
      have hnn : 0 ≤ C_avg * (U * V)^(1 + 5 * d₀) * P := by positivity
      linarith only [h1, h2', h4', hnn,
        show C_avg * ((2 : ℝ)^(2 : ℕ) * (U * V)^(1 + 5 * d₀)) * P = 4 * (C_avg * (U * V)^(1 + 5 * d₀) * P) by ring,
        show C_avg * ((4 : ℝ)^(2 : ℕ) * (U * V)^(1 + 5 * d₀)) * P = 16 * (C_avg * (U * V)^(1 + 5 * d₀) * P) by ring]
    have htot := add_le_add hreg (mul_le_mul_of_nonneg_left hsum3 (by linarith only [hF1] : 0 ≤ F))
    unfold firstMassBudget
    refine htot.trans_eq ?_
    rw [Real.rpow_add hUV0, Real.rpow_one]; dsimp only [C_mass]; ring

  let X_exp : ℝ := 30 * d₀
  let A_per : ℝ :=
    C_uni * F * x^X_exp * (1 + Real.log (2 * Ycap))^2 * correctedKSq U V Q C D * E
  have hA_per_nn : 0 ≤ A_per := by
    dsimp only [A_per]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [hCuni_ge1]) (by linarith only [hF1]))
      (Real.rpow_nonneg hxpos.le _)) (sq_nonneg _)) hK_nn) hE_nn
  have hper_block (negH : Bool) (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negH negativeW B‖^2 ≤ A_per := by
    let P := secondHWindowScale j
    have hP1 : 1 ≤ P := secondHWindowScale_one_le j
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hY1 : 1 ≤ sourceWindowY U V C P Q := typeISecondCSource_window_one (hYlo j hj)
    have hlog_le : (1 + Real.log (2 * sourceWindowY U V C P Q))^2 ≤ (1 + Real.log (2 * Ycap))^2 := by
      have h1 := Real.log_le_log (by linarith only [hY1] : 0 < 2 * sourceWindowY U V C P Q)
        (mul_le_mul_of_nonneg_left (hYhi j hj) zero_le_two)
      have hnn : 0 ≤ 1 + Real.log (2 * sourceWindowY U V C P Q) := by
        linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * sourceWindowY U V C P Q by linarith only [hY1])]
      exact pow_le_pow_left₀ hnn (add_le_add le_rfl h1) 2
    by_cases hPL : P ≤ U * V
    · have hnorm := physical_signed_source_bound hU hV0 hD0 hC0 hP0 hQ0 (hYlo j hj) rfl
        negH negativeW B (by linarith only [hF1]) hdiv
      have hsq1 : ‖sharedShortJointSignedBlock D C P Q U V negH negativeW B‖^2 ≤
          (2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
            sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D (sourceWindowY U V C P Q) F E
              (by positivity))^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      let R : ℝ := C_mass * F * (U * V)^(5 * d₀)
      have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hCmass_ge1 hF1) (Real.one_le_rpow hUV1 (by positivity))
      have hcls := finiteSourceBudget_square_from_mass hU0 hV0 hD0 hC0 hP0 hQ0 hY1 (by linarith only [hF1])
        hE_nn hPL hQL hR1 (havg_mass hP1 hPL)
      have hNZ_le : nonzeroKSq U V C D ≤ correctedKSq U V Q C D :=
        (le_add_of_nonneg_right (by positivity)).trans (nonzeroKSq_add_correction_le hU0.le hV0.le hQ0.le hC0.le hD0.le)
      have hUV_pow : (U * V)^(5 * d₀) ≤ x^X_exp := by
        have hUV6 : U * V ≤ x^(6 : ℕ) := (mul_le_mul hUX hVX hV0.le (by positivity)).trans_eq (by ring)
        calc (U * V)^(5 * d₀) ≤ (x^(6 : ℕ))^(5 * d₀) := Real.rpow_le_rpow hUV0.le hUV6 (by positivity)
          _ = x^X_exp := by dsimp only [X_exp]; rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hxpos.le]; congr 1; ring
      have hcls' : fullSourceSquareConstant * R * (1 + Real.log (2 * sourceWindowY U V C P Q))^2 *
            nonzeroKSq U V C D * E =
          C_small * F * (U * V)^(5 * d₀) * (1 + Real.log (2 * sourceWindowY U V C P Q))^2 *
            nonzeroKSq U V C D * E := by dsimp only [R, C_small]; ring
      refine (hsq1.trans (hcls.trans_eq hcls')).trans ?_
      dsimp only [A_per]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hCsm_le (by linarith only [hF1]))
              hUV_pow (Real.rpow_nonneg hUV0.le _) (mul_nonneg (by linarith only [hCuni_ge1]) (by linarith only [hF1])))
            hlog_le (sq_nonneg _) (mul_nonneg (mul_nonneg (by linarith only [hCuni_ge1]) (by linarith only [hF1]))
              (Real.rpow_nonneg hxpos.le _)))
          hNZ_le (by unfold nonzeroKSq; positivity) (by positivity)) hE_nn
    · push Not at hPL
      have hnorm := physical_signed_source_bound_largeP hU hV0 hD0 hC0 hP0 hQ0 (hYlo j hj) rfl
        negH negativeW B (by linarith only [hF1]) hdiv
      have hsq1 : ‖sharedShortJointSignedBlock D C P Q U V negH negativeW B‖^2 ≤
          (2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
            wideBudget U V P Q (C / (2 * Real.pi)) D (sourceWindowY U V C P Q) F E hP0)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hlg := largeP_source_square_bound_eps hCinit1 hε₀_pos hinit hU hV hD0 hC0 hPL hQ0 hQL hY1 hF1 hE_nn
      have h8P_pow : (8 * P^3)^ε₀ ≤ x^X_exp := by
        have hP8 : P ≤ x^(8 : ℕ) := hP_ub j hj
        have h8x : 8 * P^3 ≤ x^(25 : ℕ) := by
          calc 8 * P^3 ≤ 8 * (x^(8 : ℕ))^3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0.le hP8 3) (by norm_num)
            _ = 8 * x^(24 : ℕ) := by ring
            _ ≤ x * x^(24 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx100k]) (by positivity)
            _ = x^(25 : ℕ) := by ring
        calc (8 * P^3)^ε₀ ≤ (x^(25 : ℕ))^ε₀ := Real.rpow_le_rpow (by positivity) h8x hε₀_pos.le
          _ = x^(25 * ε₀) := by rw [← Real.rpow_natCast x 25, ← Real.rpow_mul hxpos.le]; congr 1
          _ ≤ x^X_exp := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [X_exp, ε₀]; linarith only [hd₀_pos])
      have hlg' :
          (2 * Real.pi^2 * fixedSourceCost 0 (2 * V * C / D) P *
            wideBudget U V P Q (C / (2 * Real.pi)) D (sourceWindowY U V C P Q) F E hP0)^2 ≤
          C_large * F * (8 * P^3)^ε₀ *
            (1 + Real.log (2 * sourceWindowY U V C P Q))^2 * correctedKSq U V Q C D * E := by
        refine hlg.trans_eq ?_; dsimp only [C_large]; ring
      refine (hsq1.trans hlg').trans ?_
      dsimp only [A_per]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hClg_le (by linarith only [hF1]))
              h8P_pow (Real.rpow_nonneg (by positivity) _) (by positivity))
            hlog_le (sq_nonneg _) (by positivity))
          hK_nn) hE_nn

  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) : U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds hU0.le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) : V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds hV0.le (mem_subtype.mp hv)
  have htail := htail_eps hx hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW hQ0.le) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at htail
  have hzero := signed_zero_norm_sq_le DICutoff.order hD0.le hC0 hU.le hV (by linarith only [hQ])
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith only [hV])⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW hQ0.le w hw).2) (fun u v w => B u v w)
  have hspec_sum_sq :
      ‖∑ negativeH : Bool, ∑ j ∈ Finset.range (J + 1),
        sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖^2 ≤
      4 * ((J + 1 : ℕ) : ℝ)^2 * A_per := by
    have htri : ‖∑ negativeH : Bool, ∑ j ∈ Finset.range (J + 1),
        sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
        ∑ negativeH : Bool, ∑ j ∈ Finset.range (J + 1),
          ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    have hcs_j (b : Bool) :
        (∑ j ∈ Finset.range (J + 1),
          ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V b negativeW B‖)^2 ≤
        ((J + 1 : ℕ) : ℝ)^2 * A_per := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (J + 1)) (fun _ => (1 : ℝ))
        (fun j => ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V b negativeW B‖)
      simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
      have hsum_le : (∑ j ∈ Finset.range (J + 1),
          ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V b negativeW B‖^2) ≤
          ((J + 1 : ℕ) : ℝ) * A_per := by
        calc _ ≤ ∑ _j ∈ Finset.range (J + 1), A_per := sum_le_sum fun j hj => hper_block b j hj
          _ = ((J + 1 : ℕ) : ℝ) * A_per := by rw [sum_const, card_range, nsmul_eq_mul]
      calc _ ≤ ((J + 1 : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) * A_per) :=
            hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
        _ = ((J + 1 : ℕ) : ℝ)^2 * A_per := by ring
    have hbool : (∑ b : Bool, ∑ j ∈ Finset.range (J + 1),
        ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V b negativeW B‖)^2 ≤
        4 * ((J + 1 : ℕ) : ℝ)^2 * A_per := by
      rw [Fintype.sum_bool]
      set s1 := ∑ j ∈ Finset.range (J + 1),
        ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V true negativeW B‖
      set s2 := ∑ j ∈ Finset.range (J + 1),
        ‖sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V false negativeW B‖
      nlinarith only [sq_nonneg (s1 - s2), hcs_j true, hcs_j false]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hbool
  have hsq3 : ∀ a b c : ℝ, (a + b + c)^2 ≤ 3 * (a^2 + b^2 + c^2) := fun a b c => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hblk_sq :
      ‖sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) D C
        (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖^2 ≤
      3 * (160000 * D^2 * U * (2 * Q) * (1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3 * E +
        4 * ((J + 1 : ℕ) : ℝ)^2 * A_per + x^(-180 : ℝ) * E) := by
    have hdecomp := sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J (B := B)
    have htri3 : ‖sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) D C
        (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
        Real.sqrt (160000 * D^2 * U * (2 * Q) * (1 + Real.log (2 * Q))^3 *
          (1 + Real.log (4 * V))^3 * E) +
        ‖∑ negativeH : Bool, ∑ j ∈ Finset.range (J + 1),
          sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ +
        x^(-90 : ℝ) * Real.sqrt E := by
      rw [hdecomp]
      exact norm_add₃_le.trans (add_le_add (add_le_add (Real.le_sqrt_of_sq_le hzero) le_rfl) htail)
    have htail_sq : (x^(-90 : ℝ) * Real.sqrt E)^2 = x^(-180 : ℝ) * E := by
      rw [mul_pow, Real.sq_sqrt hE_nn, ← Real.rpow_natCast (x^(-90 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
      congr 1; norm_num
    have hlogQ_nn : 0 ≤ 1 + Real.log (2 * Q) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Q by linarith only [hQ])]
    have hlogV_nn : 0 ≤ 1 + Real.log (4 * V) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * V by linarith only [hV])]
    refine (pow_le_pow_left₀ (norm_nonneg _) htri3 2).trans ((hsq3 _ _ _).trans ?_)
    rw [Real.sq_sqrt (by positivity), htail_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hspec_sum_sq) le_rfl) (by norm_num)

  have hZ_le : D^2 * Q * U ≤ correctedKSq U V Q C D :=
    (le_add_of_nonneg_left (by unfold nonzeroKSq; positivity)).trans
      (nonzeroKSq_add_correction_le hU0.le hV0.le hQ0.le hC0.le hD0.le)
  have hK1 : 1 ≤ correctedKSq U V Q C D :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hQ) hU.le).trans hZ_le
  have hlog_4x3 : ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ x^(3 : ℕ) → 1 + Real.log (4 * Z) ≤ 4 * (1 + Real.log x) := by
    intro Z hZ1 hZX
    have h4Z : 4 * Z ≤ x^(4 : ℕ) := by
      calc 4 * Z ≤ 4 * x^(3 : ℕ) := mul_le_mul_of_nonneg_left hZX (by norm_num)
        _ ≤ x * x^(3 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx100k]) (by positivity)
        _ = x^(4 : ℕ) := by ring
    have h1 := Real.log_le_log (by linarith only [hZ1] : 0 < 4 * Z) h4Z
    rw [Real.log_pow] at h1; norm_num only [Nat.cast_ofNat] at h1; linarith only [h1]
  have hlog2Q : 1 + Real.log (2 * Q) ≤ 4 * (1 + Real.log x) :=
    (add_le_add le_rfl (Real.log_le_log (by linarith only [hQ]) (by linarith only [hQ]))).trans (hlog_4x3 hQ hQX)
  have hlog4V : 1 + Real.log (4 * V) ≤ 4 * (1 + Real.log x) := hlog_4x3 hV hVX
  have hlog2Y : 1 + Real.log (2 * Ycap) ≤ 4 * (1 + Real.log x) :=
    (add_le_add le_rfl (Real.log_le_log (by linarith only [hYcap1]) (by linarith only [hYcap1]))).trans (hlog_4x3 hYcap1 le_rfl)
  have hzero_fin :
      160000 * D^2 * U * (2 * Q) * (1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3 * E ≤
      C_z * x^η * correctedKSq U V Q C D * E := by
    have hlogQ_nn : 0 ≤ 1 + Real.log (2 * Q) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Q by linarith only [hQ])]
    have hlogV_nn : 0 ≤ 1 + Real.log (4 * V) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * V by linarith only [hV])]
    have h1 : (1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3 ≤
        64 * 64 * (1 + Real.log x)^6 := by
      have hQ3 : (1 + Real.log (2 * Q))^3 ≤ 64 * (1 + Real.log x)^3 :=
        (pow_le_pow_left₀ hlogQ_nn hlog2Q 3).trans_eq (by ring)
      have hV3 : (1 + Real.log (4 * V))^3 ≤ 64 * (1 + Real.log x)^3 :=
        (pow_le_pow_left₀ hlogV_nn hlog4V 3).trans_eq (by ring)
      have hlogx_nn : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx1]
      exact (mul_le_mul hQ3 hV3 (pow_nonneg hlogV_nn 3) (by positivity)).trans_eq (by ring)
    have h2 : 320000 * ((1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3) ≤ C_z * x^η := by
      calc _ ≤ 320000 * (64 * 64 * (1 + Real.log x)^6) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 320000 * (64 * 64 * (C_lg6 * x^η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hClg6 hx1) (by norm_num)) (by norm_num)
        _ = C_z * x^η := by dsimp only [C_z]; ring
    calc 160000 * D^2 * U * (2 * Q) * (1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3 * E
        = (320000 * ((1 + Real.log (2 * Q))^3 * (1 + Real.log (4 * V))^3)) * (D^2 * Q * U) * E := by ring
      _ ≤ (C_z * x^η) * correctedKSq U V Q C D * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hZ_le (by positivity) (by positivity)) hE_nn
  have hspec_fin :
      4 * ((J + 1 : ℕ) : ℝ)^2 * A_per ≤ C_s * x^η * correctedKSq U V Q C D * E := by
    have hlogY_nn : 0 ≤ 1 + Real.log (2 * Ycap) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Ycap by linarith only [hYcap1])]
    have hJ2 : ((J + 1 : ℕ) : ℝ)^2 ≤ 900 * (1 + Real.log x)^2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_le 2).trans_eq (by ring)
    have hY2 : (1 + Real.log (2 * Ycap))^2 ≤ 16 * (1 + Real.log x)^2 :=
      (pow_le_pow_left₀ hlogY_nn hlog2Y 2).trans_eq (by ring)
    have hJY4 : ((J + 1 : ℕ) : ℝ)^2 * (1 + Real.log (2 * Ycap))^2 ≤ 900 * 16 * (C_lg4 * x^(η / 10)) := by
      calc _ ≤ (900 * (1 + Real.log x)^2) * (16 * (1 + Real.log x)^2) :=
            mul_le_mul hJ2 hY2 (sq_nonneg _) (by positivity)
        _ = 900 * 16 * (1 + Real.log x)^4 := by ring
        _ ≤ 900 * 16 * (C_lg4 * x^(η / 10)) := mul_le_mul_of_nonneg_left (hClg4 hx1) (by norm_num)
    have hexp_le : 3 * ω₀ + X_exp + η / 10 ≤ η := by
      have hd_eta : d₀ ≤ η / 100 := min_le_right _ _
      dsimp only [ω₀, X_exp]; linarith only [hd_eta, hη]
    have hx_comb : x^(3 * ω₀) * x^X_exp * x^(η / 10) ≤ x^η := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    dsimp only [A_per, F]
    calc 4 * ((J + 1 : ℕ) : ℝ)^2 * (C_uni * (C_div * x^(3 * ω₀)) * x^X_exp *
            (1 + Real.log (2 * Ycap))^2 * correctedKSq U V Q C D * E)
        = (4 * C_uni * C_div * (x^(3 * ω₀) * x^X_exp) *
            (((J + 1 : ℕ) : ℝ)^2 * (1 + Real.log (2 * Ycap))^2)) * correctedKSq U V Q C D * E := by ring
      _ ≤ (4 * C_uni * C_div * (x^(3 * ω₀) * x^X_exp) * (900 * 16 * (C_lg4 * x^(η / 10)))) *
            correctedKSq U V Q C D * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJY4 (by positivity)) hK_nn) hE_nn
      _ = (C_s * (x^(3 * ω₀) * x^X_exp * x^(η / 10))) * correctedKSq U V Q C D * E := by
          dsimp only [C_s]; ring
      _ ≤ C_s * x^η * correctedKSq U V Q C D * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_comb hCs_nn) hK_nn) hE_nn
  have htail_fin : x^(-180 : ℝ) * E ≤ 1 * x^η * correctedKSq U V Q C D * E := by
    have h1 : x^(-180 : ℝ) ≤ x^η := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
    have h2 : x^η ≤ 1 * x^η * correctedKSq U V Q C D := by
      rw [one_mul]; exact le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hK1
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hE_nn
  rw [← sharedShortPhysicalBlock_eq_double_sum hD0 hC0 U V Q negativeW B,
    ← FouvryCells.spectral_mass U V Q negativeW B]
  refine hblk_sq.trans ?_
  have hsum3 := add_le_add (add_le_add hzero_fin hspec_fin) htail_fin
  have hmul3 := mul_le_mul_of_nonneg_left hsum3 (by norm_num : (0 : ℝ) ≤ 3)
  exact hmul3.trans_eq (by dsimp only [C_DI]; ring)

end
end MaynardReduction.TripleSmooth
