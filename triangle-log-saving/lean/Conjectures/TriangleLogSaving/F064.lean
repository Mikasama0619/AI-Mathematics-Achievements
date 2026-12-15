import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped BigOperators

/-- At width less than one, at most one integer is seen. Bound its total contribution
by summing the lengths of the individual intervals of visibility. -/
theorem Conjectures.TriangleLogSaving.F064 : (∃ C : ℝ, 0 < C ∧
  ∀ (X H d : ℕ),
    2 ≤ X → 1 ≤ H → H ≤ X → H < d →
    Real.sqrt ((1 / (X : ℝ)) * ∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)),
      ((∑ _q ∈ (Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
          y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ) ∧ Squarefree q), (1 : ℝ))
        - 6 * (H : ℝ) / (Real.pi ^ 2 * (d : ℝ))) ^ 2)
      ≤ C * Real.sqrt ((H : ℝ) / (d : ℝ))) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro X H d hX hH hHX hHd
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hHdR : (H : ℝ) < (d : ℝ) := by exact_mod_cast hHd
  have hHXR : (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hHX
  let h : ℝ := (H : ℝ) / d
  let z : ℝ := 6 * (H : ℝ) / (Real.pi ^ 2 * (d : ℝ))
  have h0 : 0 ≤ h := div_nonneg hh.le hd.le
  have h1 : h ≤ 1 := (div_le_one hd).2 hHdR.le
  have hz0 : 0 ≤ z := by dsimp only [z]; positivity
  have hzle : z ≤ h := by
    have hp : 6 ≤ Real.pi ^ 2 := by
      nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    have hcoef : 6 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hp
    calc
      z = (6 / Real.pi ^ 2) * h := by dsimp only [z, h]; ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hcoef h0
      _ = h := one_mul _
  have hz2 : z ^ 2 ≤ h := by
    have hz2h := (sq_le_sq₀ hz0 h0).2 hzle
    nlinarith only [hz2h, mul_nonneg h0 (sub_nonneg.mpr h1)]
  let W : Set ℝ := Set.Icc (X : ℝ) (2 * (X : ℝ))
  have hW : MeasurableSet W := measurableSet_Icc
  have hWtop : volume W ≠ ⊤ := by
    dsimp only [W]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hWvol : volume.real W = (X : ℝ) := by
    dsimp only [W]
    rw [Real.volume_real_Icc_of_le (by linarith only [hx])]
    ring
  let Wset : ℝ → Finset ℕ := fun y =>
    (Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
      y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ) ∧ Squarefree q)
  let S : ℝ → ℝ := fun y => ∑ _q ∈ Wset y, (1 : ℝ)
  have hS (y : ℝ) : S y = ((Wset y).card : ℝ) := by
    simp [S]
  have hS0 (y : ℝ) : 0 ≤ S y := by rw [hS]; positivity
  have hS1 (y : ℝ) : S y ≤ 1 := by
    rw [hS]
    have hcard : (Wset y).card ≤ 1 := by
      have hno (a b : ℕ) (ha : a ∈ Wset y) (hb : b ∈ Wset y) (hab : a < b) : False := by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have haL := (div_lt_iff₀ hd).1 ha'.1
        have hbU := (le_div_iff₀ hd).1 hb'.2.1
        have hGap : (a : ℝ) + 1 ≤ (b : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hab)
        have hGapD := mul_le_mul_of_nonneg_right hGap hd.le
        linarith only [haL, hbU, hGapD, hHdR]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rcases lt_trichotomy a b with ab | ab | ba
      · exact (hno a b ha hb ab).elim
      · exact ab
      · exact (hno b a hb ha ba).elim
    exact_mod_cast hcard
  have hpoint (y : ℝ) : (S y - z) ^ 2 ≤ S y + h := by
    nlinarith only [hz2, mul_nonneg (hS0 y) (sub_nonneg.mpr (hS1 y)), mul_nonneg (hS0 y) hz0]
  let U : ℕ := (2 * X + H) / d
  let Q : Finset ℕ := (Finset.Icc 1 U).filter Squarefree
  let J : ℕ → Set ℝ := fun q => Set.Ico ((q : ℝ) * d - H) ((q : ℝ) * d)
  let f : ℕ → ℝ → ℝ := fun q => (J q).indicator (fun _ => 1)
  let R : ℝ → ℝ := fun y => ∑ q ∈ Q, f q y
  have hJR (q : ℕ) : volume.real (J q) = (H : ℝ) := by
    dsimp only [J]
    rw [Real.volume_real_Ico_of_le (by linarith only [hh])]
    ring
  have hJtop (q : ℕ) : volume (J q) ≠ ⊤ := by
    dsimp only [J]
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hf (q : ℕ) : IntegrableOn (f q) W volume := by
    have hi : Integrable (f q) volume :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (hJtop q))
    exact hi.integrableOn
  have heq (y : ℝ) (hy : y ∈ W) : S y = R y := by
    have hE : Wset y = Q.filter (fun q => y ∈ J q) := by
      ext q
      simp only [Wset, Q, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hq1, _⟩, hql, hqu, hsq⟩
        have hqM := (le_div_iff₀ hd).1 hqu
        have hyU : y ≤ 2 * (X : ℝ) := hy.2
        have hqNat : q * d ≤ 2 * X + H := by
          exact_mod_cast (show (q : ℝ) * (d : ℝ) ≤ 2 * (X : ℝ) + (H : ℝ) by
            linarith only [hqM, hyU])
        have hqU : q ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < d)).2 hqNat
        exact ⟨⟨⟨hq1, hqU⟩, hsq⟩, ⟨by linarith only [hqM], (div_lt_iff₀ hd).1 hql⟩⟩
      · rintro ⟨⟨⟨hq1, hqU⟩, hsq⟩, hj⟩
        have hqBound := hqU.trans (Nat.div_le_self (2 * X + H) d)
        exact ⟨⟨hq1, hqBound⟩, (div_lt_iff₀ hd).2 hj.2,
          (le_div_iff₀ hd).2 (by linarith only [hj.1]), hsq⟩
    dsimp only [S, R]
    rw [hE, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hmem : y ∈ J q <;> simp [f, hmem]
  have hIntR : IntegrableOn R W volume := integrable_finsetSum Q (fun q _ => hf q)
  have hQC : Q.card ≤ U := by
    simpa [Q] using (Finset.card_filter_le (Finset.Icc 1 U) Squarefree)
  have hUreal : (U : ℝ) ≤ (2 * (X : ℝ) + (H : ℝ)) / d := by
    apply (le_div_iff₀ hd).2
    exact_mod_cast (Nat.div_mul_le_self (2 * X + H) d)
  have hRbound : (∫ y in W, R y) ≤ 3 * (X : ℝ) * h := by
    calc
      (∫ y in W, R y) = ∑ q ∈ Q, ∫ y in W, f q y :=
        integral_finsetSum Q (fun q _ => hf q)
      _ ≤ ∑ _q ∈ Q, (H : ℝ) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        dsimp only [f]
        rw [setIntegral_indicator (show MeasurableSet (J q) from measurableSet_Ico), setIntegral_const]
        simp only [smul_eq_mul, mul_one]
        exact (measureReal_mono Set.inter_subset_right (hJtop q)).trans_eq (hJR q)
      _ = (Q.card : ℝ) * (H : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ (U : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hQC) hh.le
      _ ≤ ((2 * (X : ℝ) + (H : ℝ)) / d) * (H : ℝ) :=
        mul_le_mul_of_nonneg_right hUreal hh.le
      _ ≤ ((3 * (X : ℝ)) / d) * (H : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hHXR]) hd.le) hh.le
      _ = 3 * (X : ℝ) * h := by dsimp only [h]; ring
  have hConst : IntegrableOn (fun _ : ℝ => h) W volume := integrableOn_const hWtop
  have hMajor : (∫ y in W, (S y - z) ^ 2) ≤ ∫ y in W, R y + h := by
    apply integral_mono_of_nonneg (ae_of_all _ (fun y => sq_nonneg (S y - z))) (hIntR.add hConst)
    filter_upwards [ae_restrict_mem hW] with y hy
    change (S y - z) ^ 2 ≤ R y + h
    rw [← heq y hy]
    exact hpoint y
  have hConstVal : (∫ _y in W, h) = (X : ℝ) * h := by
    simp only [setIntegral_const, hWvol, smul_eq_mul]
  have hSqu : (∫ y in W, (S y - z) ^ 2) ≤ 4 * (X : ℝ) * h := by
    rw [integral_add hIntR hConst, hConstVal] at hMajor
    linarith only [hMajor, hRbound]
  change Real.sqrt ((1 / (X : ℝ)) * ∫ y in W, (S y - z) ^ 2) ≤ 2 * Real.sqrt h
  calc
    _ ≤ Real.sqrt (4 * h) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (1 / (X : ℝ)) * (4 * (X : ℝ) * h) :=
          mul_le_mul_of_nonneg_left hSqu (by positivity)
        _ = _ := by field_simp [hx.ne']
    _ = 2 * Real.sqrt h := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
