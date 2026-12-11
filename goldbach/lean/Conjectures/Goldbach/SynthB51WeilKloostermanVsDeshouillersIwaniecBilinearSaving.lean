import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB51WeilKloostermanVsDeshouillersIwaniecBilinearSaving : (letI := Classical.propDecidable;
∀ (C_DI c M N : ℝ),
  0 < C_DI → 1 ≤ c → 0 < M → 0 < N →
  c ≤ Real.sqrt (M * N) → 2 * C_DI < Real.sqrt c →
  let W : ℝ := M * N * Real.sqrt c
  let D : ℝ := C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N)
  0 < D ∧ D ≤ 2 * C_DI * (M * N) ∧ D < W ∧ Real.sqrt c / (2 * C_DI) ≤ W / D) := by
  intro C_DI c M N hCDI hc hM hN hc_le hCDI_lt W D
  have hMN_pos : 0 < M * N := mul_pos hM hN
  have hsqMN_pos : 0 < Real.sqrt (M * N) := Real.sqrt_pos.mpr hMN_pos
  have hc_pos : 0 < c := by linarith
  have hD_pos : 0 < D := by
    change 0 < C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N)
    positivity
  have hD_le : D ≤ 2 * C_DI * (M * N) := by
    have h1 : C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N) ≤
        C_DI * (Real.sqrt (M * N) + Real.sqrt (M * N)) * Real.sqrt (M * N) := by
      gcongr
    have h2 : C_DI * (Real.sqrt (M * N) + Real.sqrt (M * N)) * Real.sqrt (M * N) =
        2 * C_DI * (Real.sqrt (M * N) * Real.sqrt (M * N)) := by ring
    rw [Real.mul_self_sqrt (le_of_lt hMN_pos)] at h2
    change C_DI * (c + Real.sqrt (M * N)) * Real.sqrt (M * N) ≤ 2 * C_DI * (M * N)
    linarith
  have hD_lt_W : D < W := by
    have h1 : 2 * C_DI * (M * N) < Real.sqrt c * (M * N) :=
      mul_lt_mul_of_pos_right hCDI_lt hMN_pos
    have hW : W = Real.sqrt c * (M * N) := by
      change M * N * Real.sqrt c = Real.sqrt c * (M * N)
      ring
    linarith
  have hratio : Real.sqrt c / (2 * C_DI) ≤ W / D := by
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    have hsqc_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have h1 : Real.sqrt c * D ≤ Real.sqrt c * (2 * C_DI * (M * N)) :=
      mul_le_mul_of_nonneg_left hD_le hsqc_nn
    have h2 : W * (2 * C_DI) = Real.sqrt c * (2 * C_DI * (M * N)) := by
      change (M * N * Real.sqrt c) * (2 * C_DI) = Real.sqrt c * (2 * C_DI * (M * N))
      ring
    linarith
  exact ⟨hD_pos, hD_le, hD_lt_W, hratio⟩
