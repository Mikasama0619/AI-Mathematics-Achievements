import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.AnfSparsePsBinarySubcriticalObstruction : (by
  classical
  exact
    ∀ c : ℝ, 2 < c →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, 2 ≤ X₀ ∧
          ∀ X : ℕ, X₀ ≤ X →
            (((Finset.Icc 2 X).filter (fun n =>
              ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
                (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
                2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)).card : ℝ) ≤
              ε * (X : ℝ)) := by
  intro c hc ε hε
  have hc_pos : (0 : ℝ) < c := by linarith
  have h2c_lt : 2 / c < (1 : ℝ) := (div_lt_one hc_pos).mpr hc
  have hδ_pos : (0 : ℝ) < 1 - 2 / c := by linarith
  set C : ℝ := (3 : ℝ) ^ (2 / c) / ε with hC_def
  have hC_pos : 0 < C := by positivity
  refine ⟨max 2 (Nat.ceil (C ^ (1 / (1 - 2 / c)))), le_max_left _ _, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  classical
  set M : ℕ := ⌊((2 * X + 1 : ℕ) : ℝ) ^ (1 / c)⌋₊ with hM_def
  set T := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).image
    (fun p => (⌊(p.1 : ℝ) ^ c⌋₊ + ⌊(p.2 : ℝ) ^ c⌋₊) / 2)
  have h_le_M : ∀ m : ℕ, ⌊(m : ℝ) ^ c⌋₊ ≤ 2 * X → m ≤ M := by
    intro m hm
    have h1 : (m : ℝ) ^ c < ((2 * X + 1 : ℕ) : ℝ) := by
      have hlt : (m : ℝ) ^ c < (⌊(m : ℝ) ^ c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (⌊(m : ℝ) ^ c⌋₊ : ℝ) ≤ (2 * X : ℕ) := by exact_mod_cast hm
      push_cast at hle ⊢
      linarith
    have h2 : ((m : ℝ) ^ c) ^ (1 / c) ≤ ((2 * X + 1 : ℕ) : ℝ) ^ (1 / c) :=
      Real.rpow_le_rpow (by positivity) (le_of_lt h1) (by positivity)
    have h3 : ((m : ℝ) ^ c) ^ (1 / c) = (m : ℝ) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)),
        mul_one_div_cancel (ne_of_gt hc_pos), Real.rpow_one]
    rw [h3] at h2
    exact Nat.le_floor h2
  have hcard_nat :
      ((Finset.Icc 2 X).filter (fun n =>
        ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
          (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
          2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)).card ≤ M * M := by
    have hsub :
        (Finset.Icc 2 X).filter (fun n =>
          ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
            (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
            2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊) ⊆ T := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnX⟩, m₁, m₂, hm₁, hm₂, _, _, h2n⟩
      have h2n_le : 2 * n ≤ 2 * X := Nat.mul_le_mul_left 2 hnX
      have hm₁M : m₁ ≤ M := h_le_M m₁ (le_trans (by rw [h2n]; exact Nat.le_add_right _ _) h2n_le)
      have hm₂M : m₂ ≤ M := h_le_M m₂ (le_trans (by rw [h2n]; exact Nat.le_add_left _ _) h2n_le)
      rw [Finset.mem_image]
      refine ⟨(m₁, m₂), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hm₁, hm₁M⟩, ⟨hm₂, hm₂M⟩⟩
      · dsimp only
        rw [← h2n]
        exact Nat.mul_div_cancel_left n (by norm_num)
    calc _ ≤ T.card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).card := Finset.card_image_le
      _ = (Finset.Icc 1 M).card * (Finset.Icc 1 M).card := Finset.card_product _ _
      _ = M * M := by simp
  have hcard_real :
      (((Finset.Icc 2 X).filter (fun n =>
        ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
          (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
          2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)).card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
    exact_mod_cast hcard_nat
  have hM_le : (M : ℝ) ≤ ((2 * X + 1 : ℕ) : ℝ) ^ (1 / c) := Nat.floor_le (by positivity)
  have hM2_le : (M : ℝ) * (M : ℝ) ≤ ((2 * X + 1 : ℕ) : ℝ) ^ (2 / c) := by
    have hmul := mul_le_mul hM_le hM_le (by positivity) (by positivity)
    have hadd : ((2 * X + 1 : ℕ) : ℝ) ^ (1 / c) * ((2 * X + 1 : ℕ) : ℝ) ^ (1 / c) =
        ((2 * X + 1 : ℕ) : ℝ) ^ (2 / c) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 * X + 1 : ℕ) : ℝ))]
      congr 1
      ring
    linarith
  have h2X1_le : ((2 * X + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
    have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    push_cast
    linarith
  have hpow_le : ((2 * X + 1 : ℕ) : ℝ) ^ (2 / c) ≤ (3 : ℝ) ^ (2 / c) * (X : ℝ) ^ (2 / c) := by
    calc ((2 * X + 1 : ℕ) : ℝ) ^ (2 / c)
        ≤ (3 * (X : ℝ)) ^ (2 / c) :=
          Real.rpow_le_rpow (by positivity) h2X1_le (by positivity)
      _ = (3 : ℝ) ^ (2 / c) * (X : ℝ) ^ (2 / c) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hCX : C ≤ (X : ℝ) ^ (1 - 2 / c) := by
    have hceil : C ^ (1 / (1 - 2 / c)) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (C ^ (1 / (1 - 2 / c))) ≤ X := le_trans (le_max_right _ _) hX
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h2 : (C ^ (1 / (1 - 2 / c))) ^ (1 - 2 / c) ≤ (X : ℝ) ^ (1 - 2 / c) :=
      Real.rpow_le_rpow (by positivity) hceil (le_of_lt hδ_pos)
    have h3 : (C ^ (1 / (1 - 2 / c))) ^ (1 - 2 / c) = C := by
      rw [← Real.rpow_mul (le_of_lt hC_pos), one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one]
    rwa [h3] at h2
  have hfinal : (3 : ℝ) ^ (2 / c) * (X : ℝ) ^ (2 / c) ≤ ε * (X : ℝ) := by
    have h1 : (3 : ℝ) ^ (2 / c) ≤ ε * (X : ℝ) ^ (1 - 2 / c) := by
      rw [hC_def, div_le_iff₀ hε] at hCX
      linarith
    have h2 : (3 : ℝ) ^ (2 / c) * (X : ℝ) ^ (2 / c) ≤
        ε * (X : ℝ) ^ (1 - 2 / c) * (X : ℝ) ^ (2 / c) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (X : ℝ) ^ (1 - 2 / c) * (X : ℝ) ^ (2 / c) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      have hexp : (1 - 2 / c) + 2 / c = (1 : ℝ) := by ring
      rw [hexp, Real.rpow_one]
    calc (3 : ℝ) ^ (2 / c) * (X : ℝ) ^ (2 / c)
        ≤ ε * (X : ℝ) ^ (1 - 2 / c) * (X : ℝ) ^ (2 / c) := h2
      _ = ε * ((X : ℝ) ^ (1 - 2 / c) * (X : ℝ) ^ (2 / c)) := by ring
      _ = ε * (X : ℝ) := by rw [h3]
  linarith
