import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

private theorem f063_normalize (X d : ℝ) (hX : 0 < X) (hd : 0 < d) (f : ℝ → ℝ) :
    (1 / X) * (∫ y in Set.Icc X (2 * X), f (y / d)) =
      (1 / (X / d)) * (∫ z in Set.Icc (X / d) (2 * (X / d)), f z) := by
  have hx : X ≤ 2 * X := by linarith only [hX]
  have hY : 0 ≤ X / d := div_nonneg hX.le hd.le
  have hy : X / d ≤ 2 * (X / d) := by linarith only [hY]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_div f hd.ne',
    show 2 * X / d = 2 * (X / d) by ring,
    intervalIntegral.integral_of_le hy, ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  field_simp

theorem Conjectures.TriangleLogSaving.F063 :
∀ (ε τ : ℝ), 0 < ε → ε < 1 → 0 < τ →
  (∀ (ε' lam : ℝ), 0 < ε' → ε' < 1 / 100 → 0 < lam →
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ (Y h : ℝ), 1 ≤ Y → 1 ≤ h → h ≤ Real.rpow Y (1 - ε') →
        (1 / Y) * (∫ z in Set.Icc Y (2 * Y),
          ((∑ _q ∈ (Finset.Icc 1 (⌊2 * Y + h⌋₊ + 1)).filter
              (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ z + h ∧ Squarefree q), (1 : ℝ))
            - 6 * h / Real.pi ^ 2) ^ 2)
          ≤ C0 * Real.rpow h (1 / 2 + lam)) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H d : ℕ),
      2 ≤ X → 1 ≤ H → (H : ℝ) ≤ Real.rpow (X : ℝ) (1 - ε) → 1 ≤ d → d ≤ H →
      Real.sqrt ((1 / (X : ℝ)) * ∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)),
        ((∑ _q ∈ (Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
            y / (d : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / (d : ℝ) ∧ Squarefree q), (1 : ℝ))
          - 6 * (H : ℝ) / (Real.pi ^ 2 * (d : ℝ))) ^ 2)
        ≤ C * Real.rpow ((H : ℝ) / (d : ℝ)) (1 / 4 + τ) := by
  classical
  intro ε τ hε hε1 hτ hgiven
  let e : ℝ := min (ε / 2) (1 / 200)
  have he : 0 < e := lt_min (by linarith only [hε]) (by norm_num)
  have he' : e < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  have heε : e ≤ ε := (min_le_left _ _).trans (by linarith only [hε])
  obtain ⟨C0, hC0, hGMRR⟩ := hgiven e (2 * τ) he he' (by linarith only [hτ])
  refine ⟨Real.sqrt C0, Real.sqrt_pos.mpr hC0, ?_⟩
  intro X H d hX _ hH hd hdH
  let D : ℝ := d
  let Y : ℝ := (X : ℝ) / D
  let h : ℝ := (H : ℝ) / D
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXp : 0 < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hD1 : 1 ≤ D := by
    change (1 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hHD : D ≤ (H : ℝ) := by
    change (d : ℝ) ≤ (H : ℝ)
    exact_mod_cast hdH
  have hHX : (H : ℝ) ≤ (X : ℝ) :=
    hH.trans (Real.rpow_le_self_of_one_le hX1 (by linarith only [hε]))
  have hY1 : 1 ≤ Y := (le_div_iff₀ hDp).mpr (by simpa only [one_mul] using hHD.trans hHX)
  have hh1 : 1 ≤ h := (le_div_iff₀ hDp).mpr (by simpa only [one_mul] using hHD)
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  have hhpower : h ≤ Real.rpow Y (1 - e) := by
    have hDpow : Real.rpow D (1 - ε) ≤ D :=
      Real.rpow_le_self_of_one_le hD1 (by linarith only [hε])
    calc
      h ≤ Real.rpow (X : ℝ) (1 - ε) / D := div_le_div_of_nonneg_right hH hDp.le
      _ ≤ Real.rpow (X : ℝ) (1 - ε) / Real.rpow D (1 - ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hXp.le _) (Real.rpow_pos_of_pos hDp _) hDpow
      _ = Real.rpow Y (1 - ε) := (Real.div_rpow hXp.le hDp.le _).symm
      _ ≤ Real.rpow Y (1 - e) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [heε])
  let F : ℝ → ℝ := fun z =>
    ((∑ _q ∈ (Finset.Icc 1 (⌊2 * Y + h⌋₊ + 1)).filter
          (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ z + h ∧ Squarefree q), (1 : ℝ))
      - 6 * h / Real.pi ^ 2) ^ 2
  let G : ℝ → ℝ := fun y =>
    ((∑ _q ∈ (Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
          y / D < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / D ∧ Squarefree q), (1 : ℝ))
      - 6 * (H : ℝ) / (Real.pi ^ 2 * D)) ^ 2
  have hcap : 2 * Y + h ≤ (2 : ℝ) * (X : ℝ) + (H : ℝ) := by
    have heq : 2 * Y + h = (2 * (X : ℝ) + (H : ℝ)) / D := by
      dsimp only [Y, h]
      ring
    rw [heq]
    exact div_le_self (by positivity) hD1
  have hmatch (y : ℝ) (hy : y ∈ Set.Icc (X : ℝ) (2 * (X : ℝ))) :
      G y = F (y / D) := by
    have hy2 : y / D ≤ 2 * Y := by
      change y / D ≤ 2 * ((X : ℝ) / D)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hy.2 hDp.le
    have hadd : (y + (H : ℝ)) / D = y / D + h := by dsimp only [h]; exact add_div _ _ _
    have hcount :
        ((Finset.Icc 1 (2 * X + H)).filter (fun q : ℕ =>
          y / D < (q : ℝ) ∧ (q : ℝ) ≤ (y + (H : ℝ)) / D ∧ Squarefree q)) =
        ((Finset.Icc 1 (⌊2 * Y + h⌋₊ + 1)).filter (fun q : ℕ =>
          y / D < (q : ℝ) ∧ (q : ℝ) ≤ y / D + h ∧ Squarefree q)) := by
      rw [hadd]
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hq1, _⟩, hq⟩
        have hqcap : (q : ℝ) ≤ 2 * Y + h := hq.2.1.trans (add_le_add hy2 le_rfl)
        exact ⟨⟨hq1, (Nat.le_floor hqcap).trans (Nat.le_succ _)⟩, hq⟩
      · rintro ⟨⟨hq1, _⟩, hq⟩
        have hqcap : (q : ℝ) ≤ 2 * (X : ℝ) + (H : ℝ) :=
          (hq.2.1.trans (add_le_add hy2 le_rfl)).trans hcap
        exact ⟨⟨hq1, by exact_mod_cast hqcap⟩, hq⟩
    dsimp only [G, F]
    rw [hcount]
    rw [show (6 : ℝ) * (H : ℝ) / (Real.pi ^ 2 * D) = 6 * h / Real.pi ^ 2 by
      dsimp only [h]
      ring]
  have hInt : (∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)), G y) =
      ∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)), F (y / D) :=
    setIntegral_congr_fun measurableSet_Icc hmatch
  have hnorm :
      (1 / (X : ℝ)) * (∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)), G y) =
        (1 / Y) * (∫ z in Set.Icc Y (2 * Y), F z) := by
    rw [hInt]
    exact f063_normalize _ _ hXp hDp F
  have hbound :
      (1 / Y) * (∫ z in Set.Icc Y (2 * Y), F z) ≤
        C0 * Real.rpow h (1 / 2 + 2 * τ) := hGMRR Y h hY1 hh1 hhpower
  have hexponent : Real.sqrt (Real.rpow h (1 / 2 + 2 * τ)) =
        Real.rpow h (1 / 4 + τ) := by
    calc
      _ = Real.rpow (Real.rpow h (1 / 2 + 2 * τ)) (1 / 2) := Real.sqrt_eq_rpow _
      _ = Real.rpow h ((1 / 2 + 2 * τ) * (1 / 2)) := (Real.rpow_mul hh0 _ _).symm
      _ = _ := by congr 1; ring
  change Real.sqrt ((1 / (X : ℝ)) * (∫ y in Set.Icc (X : ℝ) (2 * (X : ℝ)), G y))
    ≤ Real.sqrt C0 * Real.rpow h (1 / 4 + τ)
  rw [hnorm]
  calc
    _ ≤ Real.sqrt (C0 * Real.rpow h (1 / 2 + 2 * τ)) := Real.sqrt_le_sqrt hbound
    _ = _ := by rw [Real.sqrt_mul hC0.le, hexponent]
