import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MaynardReduction
open Filter Topology Real Set
noncomputable section

def root7 (y : ℝ) := y ^ (1/7 : ℝ)

theorem root7_log {y : ℝ} (hy : 0 < y) :
    log (root7 y) = log y / 7 := by
  rw [root7, log_rpow hy]
  ring

theorem root7_ratio :
    Tendsto (fun y : ℝ => root7 y / y) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 6/7)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [show -(6/7:ℝ) = 1/7 - 1 by norm_num, Real.rpow_sub hy, rpow_one, root7]

theorem shifted_index :
    Tendsto (fun y : ℝ => log (2*y) / log (root7 y)) atTop (𝓝 7) := by
  have h := (tendsto_const_nhds (x := 7 * log 2)).div_atTop tendsto_log_atTop
  refine (show Tendsto (fun y : ℝ => 7 + 7 * log 2 / log y) atTop (𝓝 7)
    by simpa using (tendsto_const_nhds (x := (7:ℝ))).add h).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  have hp : 0 < y := by linarith
  have hl := log_pos hy
  rw [root7_log hp, log_mul (by norm_num) hp.ne']
  field_simp
  ring

def cost (w : ℝ → ℝ) (C y : ℝ) :=
  7 * (2 * w (log (2*y) / log (root7 y)) - w 7 +
    C * (3 / log (root7 y) + 2 * (root7 y / y)) + root7 y / y)

theorem cost_limit (w : ℝ → ℝ) (C : ℝ) (hc : ContinuousAt w 7) :
    Tendsto (cost w C) atTop (𝓝 (7 * w 7)) := by
  have hz : Tendsto root7 atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h := (tendsto_const_nhds (x := (3:ℝ))).div_atTop (tendsto_log_atTop.comp hz)
  have hw := hc.tendsto.comp shifted_index
  have h1 := ((hw.const_mul 2).sub_const (w 7)).add
    ((h.add (root7_ratio.const_mul 2)).const_mul C)
  have h2 := (h1.add root7_ratio).const_mul 7
  rw [show 7 * (2*w 7 - w 7 + C*(0+2*0) + 0) = 7*w 7 by ring] at h2
  exact h2

def Approx (R : ℝ → ℝ → ℕ) (w : ℝ → ℝ) (C z x : ℝ) : Prop :=
  |(R x z : ℝ) - w (log x / log z) * (x / log z)| ≤
    C * (x / log z ^ 2 + z / log z)

theorem interval_bound {R : ℝ → ℝ → ℕ} {w : ℝ → ℝ} {C y : ℝ}
    (hy : 1 < y)
    (h1 : Approx R w C (root7 y) y)
    (h2 : Approx R w C (root7 y) (2*y)) :
    (R (2*y) (root7 y) : ℝ) + 1 - R y (root7 y) ≤ cost w C y * y / log y := by
  have hp : 0 < y := by linarith
  have hl := log_pos hy
  have hz : 0 < root7 y := Real.rpow_pos_of_pos hp _
  have hlz : 0 < log (root7 y) := by rw [root7_log hp]; positivity
  have h7 : log y / log (root7 y) = 7 := by
    rw [root7_log hp]
    field_simp
  unfold Approx at h1 h2
  rw [h7] at h1
  have he : cost w C y * y / log y =
      w (log (2*y) / log (root7 y)) * (2*y / log (root7 y)) -
      w 7 * (y / log (root7 y)) +
      C * (2*y / log (root7 y)^2 + root7 y / log (root7 y)) +
      C * (y / log (root7 y)^2 + root7 y / log (root7 y)) +
      root7 y / log (root7 y) := by
    unfold cost
    rw [root7_log hp]
    field_simp
    ring
  have hstep : 1 ≤ root7 y / log (root7 y) :=
    (one_le_div hlz).mpr (by linarith [log_le_sub_one_of_pos hz])
  rw [he]
  linarith only [(abs_le.mp h1).1, (abs_le.mp h2).2, hstep]

theorem eventually_interval (R : ℝ → ℝ → ℕ) (w : ℝ → ℝ)
    (hc : ContinuousAt w 7) (hw : 7 * w 7 < 4001/1000)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ z x : ℝ, 2 ≤ z → z ≤ x → x ≤ z ^ (8:ℕ) →
      Approx R w C z x) :
    ∀ᶠ y : ℝ in atTop,
      (R (2*y) (root7 y) : ℝ) + 1 - R y (root7 y) ≤ 4001/1000 * y / log y := by
  obtain ⟨C,_,hC⟩ := ha
  have hz : Tendsto root7 atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ), hz.eventually (eventually_ge_atTop 2),
    (cost_limit w C hc).eventually (gt_mem_nhds hw)] with y hy h2 hlt
  have hp : 0 < y := by linarith
  have h7 : root7 y ^ (7:ℕ) = y := by
    rw [root7, ← Real.rpow_mul_natCast hp.le]
    norm_num
  have h8 : 2*y ≤ root7 y ^ (8:ℕ) := by
    rw [pow_succ, h7, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hp.le
  have hzy : root7 y ≤ y := Real.rpow_le_self_of_one_le hy.le (by norm_num)
  exact (interval_bound hy (hC _ _ h2 hzy (by linarith))
    (hC _ _ h2 (by linarith) h8)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hp.le) (log_pos hy).le)

end
end MaynardReduction
