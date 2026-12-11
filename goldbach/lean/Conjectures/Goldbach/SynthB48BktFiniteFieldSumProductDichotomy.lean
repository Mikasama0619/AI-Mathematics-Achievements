import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB48BktFiniteFieldSumProductDichotomy : (letI := Classical.propDecidable;
∀ (a s m c delta K : ℝ),
  1 ≤ a → a ≤ s → a ≤ m → 0 < c → 0 < delta → 0 < K →
  (c * a ^ (1 + delta) ≤ max s m) →
  (c * a ^ (2 + delta) ≤ s * m) ∧
  ((s ≤ K * a ∧ K < c * a ^ delta) → c * a ^ (1 + delta) ≤ m)) := by
  intro a s m c delta K ha has ham hc hdelta hK hmax
  have ha_pos : 0 < a := by linarith
  have hpow1 : a ^ (1 + delta) = a * a ^ delta := by
    rw [Real.rpow_add ha_pos, Real.rpow_one]
  have hpow2 : a ^ (2 + delta) = a * a ^ (1 + delta) := by
    have h2 : (2 : ℝ) + delta = 1 + (1 + delta) := by ring
    rw [h2, Real.rpow_add ha_pos, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [hpow2]
    rcases le_max_iff.mp hmax with hs | hm
    · nlinarith
    · nlinarith
  · rintro ⟨hsK, hKc⟩
    have hs_lt : s < c * a ^ (1 + delta) := by
      rw [hpow1]
      nlinarith
    rcases le_max_iff.mp hmax with hs | hm
    · linarith
    · exact hm
