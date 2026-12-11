import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AlpogeOddCenterRealTail : (by
  classical
  exact
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    ∀ d a K : ℕ, 1 ≤ a → 2*a < d → 0 < K →
      Summable (fun k : ℕ => delta d k a) ∧
        0 ≤ (∑' k : ℕ, delta d (k+K) a) - correction d K a ∧
        (∑' k : ℕ, delta d (k+K) a) - correction d K a ≤ delta d K a) := by
  intro delta correction d a K ha h2ad hK
  have had : a ≤ d := by omega
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha)
  have hda_pos : (0 : ℝ) < ((d - a : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - a by omega)
  have hdiff_pos : (0 : ℝ) < (d : ℝ) - 2 * (a : ℝ) := by
    have h : 2 * a < d := h2ad
    have hr : (2 * (a : ℝ)) < (d : ℝ) := by exact_mod_cast h
    linarith
  have hda_cast : ((d - a : ℕ) : ℝ) = (d : ℝ) - (a : ℝ) := by
    exact Nat.cast_sub had
  let f : ℝ → ℝ := fun t =>
    (Real.sqrt (t * (d : ℝ) + (a : ℝ)))⁻¹ -
    (Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))⁻¹
  let G : ℝ → ℝ := fun t =>
    ((2 : ℝ) / (d : ℝ)) *
      (Real.sqrt (t * (d : ℝ) + (a : ℝ)) - Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))
  let corrR : ℝ → ℝ := fun t => -G t
  have hA_pos : ∀ t : ℝ, 0 ≤ t → 0 < t * (d : ℝ) + (a : ℝ) := fun t ht => by positivity
  have hB_pos : ∀ t : ℝ, 0 ≤ t → 0 < t * (d : ℝ) + ((d - a : ℕ) : ℝ) := fun t ht => by positivity
  have hf_eq : ∀ t : ℝ, 0 ≤ t →
      f t = ((d : ℝ) - 2 * (a : ℝ)) /
        (Real.sqrt (t * (d : ℝ) + (a : ℝ)) *
         Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) *
         (Real.sqrt (t * (d : ℝ) + (a : ℝ)) + Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))) := by
    intro t ht
    have hAp := hA_pos t ht
    have hBp := hB_pos t ht
    have hsA : 0 < Real.sqrt (t * (d : ℝ) + (a : ℝ)) := Real.sqrt_pos.mpr hAp
    have hsB : 0 < Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) := Real.sqrt_pos.mpr hBp
    have hsum : Real.sqrt (t * (d : ℝ) + (a : ℝ)) +
        Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) ≠ 0 := by positivity
    have hsA_ne : Real.sqrt (t * (d : ℝ) + (a : ℝ)) ≠ 0 := ne_of_gt hsA
    have hsB_ne : Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) ≠ 0 := ne_of_gt hsB
    change (Real.sqrt (t * (d : ℝ) + (a : ℝ)))⁻¹ -
        (Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))⁻¹ = _
    rw [inv_eq_one_div, inv_eq_one_div]
    field_simp
    have hsqA : Real.sqrt (t * (d : ℝ) + (a : ℝ)) ^ 2 = t * (d : ℝ) + (a : ℝ) :=
      Real.sq_sqrt (le_of_lt hAp)
    have hsqB : Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) ^ 2 =
        t * (d : ℝ) + ((d - a : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hBp)
    have hdiff_sq :
        Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) ^ 2 -
        Real.sqrt (t * (d : ℝ) + (a : ℝ)) ^ 2 = (d : ℝ) - 2 * (a : ℝ) := by
      rw [hsqA, hsqB, hda_cast]
      ring
    nlinarith
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro t ht
    rw [hf_eq t ht]
    have hAp := hA_pos t ht
    have hBp := hB_pos t ht
    positivity
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    intro s hs t ht hst
    rw [hf_eq s hs, hf_eq t ht]
    have hAs_pos := hA_pos s hs
    have hBs_pos := hB_pos s hs
    have hAt_pos := hA_pos t ht
    have hBt_pos := hB_pos t ht
    have hAs_le : s * (d : ℝ) + (a : ℝ) ≤ t * (d : ℝ) + (a : ℝ) := by gcongr
    have hBs_le : s * (d : ℝ) + ((d - a : ℕ) : ℝ) ≤ t * (d : ℝ) + ((d - a : ℕ) : ℝ) := by gcongr
    have hsA_le : Real.sqrt (s * (d : ℝ) + (a : ℝ)) ≤ Real.sqrt (t * (d : ℝ) + (a : ℝ)) :=
      Real.sqrt_le_sqrt hAs_le
    have hsB_le : Real.sqrt (s * (d : ℝ) + ((d - a : ℕ) : ℝ)) ≤
        Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) := Real.sqrt_le_sqrt hBs_le
    refine div_le_div_of_nonneg_left (le_of_lt hdiff_pos) (by positivity) ?_
    gcongr
  have hsqrt_deriv : ∀ c : ℝ, 0 < c → ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun u => Real.sqrt (u * (d : ℝ) + c))
        ((d : ℝ) / (2 * Real.sqrt (t * (d : ℝ) + c))) t := by
    intro c hc t ht
    have hpos : 0 < t * (d : ℝ) + c := by positivity
    have hlin : HasDerivAt (fun u => u * (d : ℝ) + c) (d : ℝ) t := by
      simpa using ((hasDerivAt_id' t).mul_const (d : ℝ)).add_const c
    have hrpow : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * (t * (d : ℝ) + c) ^ ((1 : ℝ) / 2 - 1)) (t * (d : ℝ) + c) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := hrpow.comp t hlin
    have heq_fun : (fun u => (u * (d : ℝ) + c) ^ ((1 : ℝ) / 2)) =
        (fun u => Real.sqrt (u * (d : ℝ) + c)) := by
      ext u
      exact (Real.sqrt_eq_rpow _).symm
    have hval : ((1 : ℝ) / 2) * (t * (d : ℝ) + c) ^ ((1 : ℝ) / 2 - 1) * (d : ℝ) =
        (d : ℝ) / (2 * Real.sqrt (t * (d : ℝ) + c)) := by
      have hexp : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by ring
      rw [hexp, Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
      have hs_ne : Real.sqrt (t * (d : ℝ) + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
    dsimp only [Function.comp_def] at hcomp
    rw [heq_fun, hval] at hcomp
    exact hcomp
  have hG_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt G (f t) t := by
    intro t ht
    have h1 := hsqrt_deriv (a : ℝ) ha_pos t ht
    have h2 := hsqrt_deriv ((d - a : ℕ) : ℝ) hda_pos t ht
    have h3 := (h1.sub h2).const_mul ((2 : ℝ) / (d : ℝ))
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hval : ((2 : ℝ) / (d : ℝ)) *
        ((d : ℝ) / (2 * Real.sqrt (t * (d : ℝ) + (a : ℝ))) -
         (d : ℝ) / (2 * Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))) = f t := by
      change ((2 : ℝ) / (d : ℝ)) * _ =
        (Real.sqrt (t * (d : ℝ) + (a : ℝ)))⁻¹ -
        (Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)))⁻¹
      rw [inv_eq_one_div, inv_eq_one_div]
      have hsA_ne : Real.sqrt (t * (d : ℝ) + (a : ℝ)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hA_pos t ht))
      have hsB_ne : Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hB_pos t ht))
      field_simp
    rw [hval] at h3
    exact h3
  have hf_cont : ∀ N M : ℕ, ContinuousOn f (Set.uIcc (N : ℝ) ((N : ℝ) + (M : ℝ))) := by
    intro N M
    have hle : (N : ℝ) ≤ (N : ℝ) + (M : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg M)
    rw [Set.uIcc_of_le hle]
    have hA_cont : ContinuousOn (fun t : ℝ => t * (d : ℝ) + (a : ℝ)) (Set.Icc (N : ℝ) ((N : ℝ) + M)) :=
      (continuousOn_id.mul continuousOn_const).add continuousOn_const
    have hB_cont : ContinuousOn (fun t : ℝ => t * (d : ℝ) + ((d - a : ℕ) : ℝ))
        (Set.Icc (N : ℝ) ((N : ℝ) + M)) :=
      (continuousOn_id.mul continuousOn_const).add continuousOn_const
    refine ContinuousOn.sub ?_ ?_
    · refine (hA_cont.sqrt).inv₀ ?_
      intro t ht
      exact ne_of_gt (Real.sqrt_pos.mpr (hA_pos t (le_trans (Nat.cast_nonneg N) ht.1)))
    · refine (hB_cont.sqrt).inv₀ ?_
      intro t ht
      exact ne_of_gt (Real.sqrt_pos.mpr (hB_pos t (le_trans (Nat.cast_nonneg N) ht.1)))
  have hint_eq : ∀ N M : ℕ,
      ∫ t in (N : ℝ)..(N : ℝ) + (M : ℝ), f t = corrR (N : ℝ) - corrR ((N : ℝ) + (M : ℝ)) := by
    intro N M
    have hle : (N : ℝ) ≤ (N : ℝ) + (M : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg M)
    have hderiv : ∀ t ∈ Set.uIcc (N : ℝ) ((N : ℝ) + (M : ℝ)), HasDerivAt G (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      exact hG_deriv t (le_trans (Nat.cast_nonneg N) ht.1)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont N M).intervalIntegrable
    dsimp only [corrR]
    linarith
  have hdelta_eq : ∀ k : ℕ, delta d k a = f (k : ℝ) := by
    intro k
    dsimp only [delta, f]
    push_cast
    rfl
  have hcorr_eq : ∀ N : ℕ, correction d N a = corrR (N : ℝ) := by
    intro N
    dsimp only [correction, corrR, G]
    push_cast
    ring
  have hcorr_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ corrR t := by
    intro t ht
    dsimp only [corrR, G]
    have hle : t * (d : ℝ) + (a : ℝ) ≤ t * (d : ℝ) + ((d - a : ℕ) : ℝ) := by
      rw [hda_cast]
      linarith
    have hs := Real.sqrt_le_sqrt hle
    have hsub : 0 ≤ Real.sqrt (t * (d : ℝ) + ((d - a : ℕ) : ℝ)) - Real.sqrt (t * (d : ℝ) + (a : ℝ)) :=
      sub_nonneg.mpr hs
    have hd2 : 0 ≤ (2 : ℝ) / (d : ℝ) := by positivity
    nlinarith
  have hcorr_bound : ∀ N M : ℕ, 1 ≤ M →
      corrR ((N : ℝ) + (M : ℝ)) ≤ (2 * ((d : ℝ) - 2 * (a : ℝ)) / (d : ℝ)) / Real.sqrt (M : ℝ) := by
    intro N M hM
    have hpos : 0 ≤ (N : ℝ) + (M : ℝ) := by positivity
    have hAp := hA_pos ((N : ℝ) + (M : ℝ)) hpos
    have hBp := hB_pos ((N : ℝ) + (M : ℝ)) hpos
    have hsA_pos : 0 < Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)) := Real.sqrt_pos.mpr hAp
    have hsB_pos : 0 < Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr hBp
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hge_M : (M : ℝ) ≤ ((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hs_ge : Real.sqrt (M : ℝ) ≤
        Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) +
        Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hge_M
      linarith
    have hprod_eq :
        (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) -
         Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ))) *
        (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) +
         Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ))) = (d : ℝ) - 2 * (a : ℝ) := by
      have hsq1 := Real.sq_sqrt (le_of_lt hAp)
      have hsq2 := Real.sq_sqrt (le_of_lt hBp)
      calc (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) -
            Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ))) *
           (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) +
            Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)))
          = Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) ^ 2 -
            Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)) ^ 2 := by ring
        _ = (d : ℝ) - 2 * (a : ℝ) := by
            rw [hsq1, hsq2, hda_cast]
            ring
    have hsub_le :
        Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) -
        Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)) ≤
        ((d : ℝ) - 2 * (a : ℝ)) / Real.sqrt (M : ℝ) := by
      rw [le_div_iff₀ hsM_pos]
      have hnn := sub_nonneg.mpr (Real.sqrt_le_sqrt (show ((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ) ≤
          ((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ) by rw [hda_cast]; linarith))
      have h1 := mul_le_mul_of_nonneg_left hs_ge hnn
      linarith
    dsimp only [corrR, G]
    have heq_rhs : (2 * ((d : ℝ) - 2 * (a : ℝ)) / (d : ℝ)) / Real.sqrt (M : ℝ) =
        ((2 : ℝ) / (d : ℝ)) * (((d : ℝ) - 2 * (a : ℝ)) / Real.sqrt (M : ℝ)) := by ring
    rw [heq_rhs]
    have hneg_eq :
        -((2 : ℝ) / (d : ℝ) *
          (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ)) -
           Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)))) =
        ((2 : ℝ) / (d : ℝ)) *
          (Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + ((d - a : ℕ) : ℝ)) -
           Real.sqrt (((N : ℝ) + (M : ℝ)) * (d : ℝ) + (a : ℝ))) := by ring
    rw [hneg_eq]
    exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have hcorr_tendsto : ∀ N : ℕ,
      Filter.Tendsto (fun M : ℕ => corrR ((N : ℝ) + (M : ℝ))) Filter.atTop (nhds 0) := by
    intro N
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := 2 * ((d : ℝ) - 2 * (a : ℝ)) / (d : ℝ)
    have hC_pos : 0 < C := by positivity
    refine ⟨Nat.ceil ((C / ε) ^ 2) + 1, ?_⟩
    intro M hM
    have hM1 : 1 ≤ M := by omega
    have hM_gt : (C / ε) ^ 2 < (M : ℝ) := by
      have h1 : (C / ε) ^ 2 ≤ (Nat.ceil ((C / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((C / ε) ^ 2) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hsq_gt : C / ε < Real.sqrt (M : ℝ) := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg (C / ε)) hM_gt
      rwa [Real.sqrt_sq (by positivity)] at h
    have hdiv_lt : C / Real.sqrt (M : ℝ) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hM1))]
      rw [div_lt_iff₀ hε] at hsq_gt
      linarith
    have hnn := hcorr_nonneg ((N : ℝ) + (M : ℝ)) (by positivity)
    have hbd := hcorr_bound N M hM1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hbd hdiv_lt
  have hsum : Summable (fun k : ℕ => delta d k a) := by
    refine summable_of_sum_range_le (c := f 0 + corrR 0)
      (fun k => by rw [hdelta_eq k]; exact hf_nonneg k (Nat.cast_nonneg k)) ?_
    intro M
    cases M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 := hf_nonneg 0 le_rfl
      have hc0 := hcorr_nonneg 0 le_rfl
      linarith
    | succ m =>
      have hsum_split :
          ∑ i ∈ Finset.range (m + 1), delta d i a =
          f 0 + ∑ i ∈ Finset.range m, f ((0 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']
        have hcongr : ∑ i ∈ Finset.range m, delta d (i + 1) a =
            ∑ i ∈ Finset.range m, f ((0 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hdelta_eq, zero_add]
        rw [hdelta_eq 0, Nat.cast_zero, hcongr]
        ring
      have hcomp :
          ∑ i ∈ Finset.range m, f ((0 : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
          ∫ t in (0 : ℝ)..(0 : ℝ) + (m : ℝ), f t := by
        refine AntitoneOn.sum_le_integral (f := f) (x₀ := 0) (a := m) ?_
        exact hf_anti.mono (fun t ht => ht.1)
      have hint0 := hint_eq 0 m
      rw [Nat.cast_zero] at hint0
      have hcm := hcorr_nonneg ((0 : ℝ) + (m : ℝ)) (by positivity)
      linarith
  have hsumK : Summable (fun k : ℕ => delta d (k + K) a) :=
    (summable_nat_add_iff K).mpr hsum
  have htsum_tendsto :
      Filter.Tendsto (fun M : ℕ => ∑ i ∈ Finset.range M, delta d (i + K) a)
        Filter.atTop (nhds (∑' k : ℕ, delta d (k + K) a)) :=
    hsumK.hasSum.tendsto_sum_nat
  have hlower : correction d K a ≤ ∑' k : ℕ, delta d (k + K) a := by
    have hlim :
        Filter.Tendsto (fun M : ℕ => corrR (K : ℝ) - corrR ((K : ℝ) + (M : ℝ)))
          Filter.atTop (nhds (corrR (K : ℝ))) := by
      simpa using tendsto_const_nhds.sub (hcorr_tendsto K)
    have hle_ev : ∀ M : ℕ,
        corrR (K : ℝ) - corrR ((K : ℝ) + (M : ℝ)) ≤
        ∑ i ∈ Finset.range M, delta d (i + K) a := by
      intro M
      have hcomp :
          ∫ t in (K : ℝ)..(K : ℝ) + (M : ℝ), f t ≤
          ∑ i ∈ Finset.range M, f ((K : ℝ) + (i : ℝ)) := by
        refine AntitoneOn.integral_le_sum (f := f) (x₀ := (K : ℝ)) (a := M) ?_
        exact hf_anti.mono (fun t ht => le_trans (Nat.cast_nonneg K) ht.1)
      have hcongr :
          ∑ i ∈ Finset.range M, f ((K : ℝ) + (i : ℝ)) =
          ∑ i ∈ Finset.range M, delta d (i + K) a := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hdelta_eq (i + K)]
        congr 1
        push_cast
        ring
      rw [hint_eq K M, hcongr] at hcomp
      exact hcomp
    have hres := le_of_tendsto_of_tendsto hlim htsum_tendsto (Filter.Eventually.of_forall hle_ev)
    rwa [hcorr_eq K]
  have hupper : ∑' k : ℕ, delta d (k + K) a ≤ delta d K a + correction d K a := by
    refine hsumK.tsum_le_of_sum_range_le ?_
    intro M
    cases M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 := hf_nonneg (K : ℝ) (Nat.cast_nonneg K)
      have hcK := hcorr_nonneg (K : ℝ) (Nat.cast_nonneg K)
      rw [hdelta_eq K, hcorr_eq K]
      linarith
    | succ m =>
      have hsum_split :
          ∑ i ∈ Finset.range (m + 1), delta d (i + K) a =
          delta d K a + ∑ i ∈ Finset.range m, f ((K : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']
        have hcongr :
            ∑ i ∈ Finset.range m, delta d (i + 1 + K) a =
            ∑ i ∈ Finset.range m, f ((K : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hdelta_eq (i + 1 + K)]
          congr 1
          push_cast
          ring
        rw [zero_add, hcongr]
        ring
      have hcomp :
          ∑ i ∈ Finset.range m, f ((K : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
          ∫ t in (K : ℝ)..(K : ℝ) + (m : ℝ), f t := by
        refine AntitoneOn.sum_le_integral (f := f) (x₀ := (K : ℝ)) (a := m) ?_
        exact hf_anti.mono (fun t ht => le_trans (Nat.cast_nonneg K) ht.1)
      have hintK := hint_eq K m
      have hcm := hcorr_nonneg ((K : ℝ) + (m : ℝ)) (by positivity)
      rw [hcorr_eq K]
      linarith
  exact ⟨hsum, sub_nonneg.mpr hlower, by linarith⟩
