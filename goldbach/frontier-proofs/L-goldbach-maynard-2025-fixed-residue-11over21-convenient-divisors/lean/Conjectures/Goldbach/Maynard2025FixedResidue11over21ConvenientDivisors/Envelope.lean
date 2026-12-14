import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace MaynardReduction

theorem log_envelope {u : ℝ} (hu : 1 < u) :
    (1 + Real.log (u - 1)) / u < 4 / 7 := by
  have hp : 0 < u - 1 := by linarith
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7/8)
  have b := Real.log_le_sub_one_of_pos
    (div_pos hp (by norm_num : (0 : ℝ) < 7/4))
  rw [Real.log_div hp.ne' (by norm_num),
    show (7/4 : ℝ) = 2 * (7/8) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at b
  rw [show (u-1)/(2*(7/8)) = (u-1)*4/7 by ring] at b
  apply (div_lt_iff₀ (by linarith : 0 < u)).mpr
  linarith [Real.log_two_lt_d9]

theorem propagate (w : ℝ → ℝ)
    (base : ∀ u : ℝ, 2 ≤ u → u ≤ 3 → w u ≤ (1 + Real.log (u - 1)) / u)
    (step : ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ a + 1 →
      (∀ t : ℝ, a - 1 ≤ t → t ≤ b - 1 → w t ≤ 4/7) →
      b * w b ≤ a * w a + (b - a) * (4/7)) :
    7 * w 7 < 4001/1000 := by
  have h (k : ℕ) : ∀ u : ℝ, 2 ≤ u → u ≤ 3 + k → w u ≤ 4/7 := by
    induction k with
    | zero =>
      intro u hu hv
      exact (base u hu (by simpa using hv)).trans (log_envelope (by linarith)).le
    | succ k ih =>
      intro u hu hv
      push_cast at hv
      by_cases hl : u ≤ 3 + k
      · exact ih u hu hl
      have hk : 0 ≤ (k : ℝ) := by positivity
      have h1 := step (3+k) u (by linarith) (by linarith) (by linarith)
        (fun t ht hs => ih t (by linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_left (ih (3+k) (by linarith) le_rfl)
        (show (0 : ℝ) ≤ 3+k by linarith)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
      linarith
  linarith [h 4 7 (by norm_num) (by norm_num)]

open Set

theorem seven_of_delay (w : ℝ → ℝ)
    (hc : ContinuousOn w (Ici 1))
    (hi : ∀ {t : ℝ}, 1 ≤ t → t ≤ 2 → w t = 1 / t)
    (hd : ∀ {t : ℝ}, 2 < t → HasDerivAt (fun x => x * w x) (w (t-1)) t) :
    7 * w 7 < 4001/1000 := by
  have cont {a b : ℝ} (ha : 1 ≤ a) :
      ContinuousOn (fun x => x * w x) (Icc a b) :=
    continuousOn_id.mul (hc.mono fun _ ht => ha.trans ht.1)
  apply propagate w
  · intro u hu hv
    have hw : w 2 = 1 / 2 := hi (by norm_num) le_rfl
    rcases hu.eq_or_lt with he | he
    · subst u
      norm_num [hw]
    let F := fun x : ℝ => x * w x - Real.log (x-1)
    have hf : ContinuousOn F (Icc 2 u) :=
      (cont (by norm_num)).sub ((continuousOn_id.sub continuousOn_const).log
        (by intro x hx; change x - 1 ≠ 0; linarith [hx.1]))
    have df : ∀ x ∈ Ioo 2 u, HasDerivAt F 0 x := by
      intro x hx
      have h := (hd hx.1).sub (((hasDerivAt_id' x).sub_const 1).log
        (show x - 1 ≠ 0 by linarith [hx.1]))
      rw [hi (by linarith [hx.1]) (by linarith [hx.2]), sub_self] at h
      exact h
    obtain ⟨c,_,h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) he hf df
    have e := (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr he.ne')
    simp only [F,hw,show (2:ℝ)-1 = 1 by norm_num, Real.log_one] at e
    apply (le_div_iff₀ (by linarith : 0 < u)).mpr
    linarith
  · intro a b ha hab hb h
    rcases hab.eq_or_lt with he | he
    · subst b
      simp
    obtain ⟨c,hc',hs⟩ := exists_hasDerivAt_eq_slope (fun x => x * w x)
      (fun t => w (t-1)) he (cont (by linarith)) (fun t ht => hd (by linarith [ht.1]))
    have hle := h (c-1) (by linarith [hc'.1]) (by linarith [hc'.2])
    rw [hs] at hle
    linarith [(div_le_iff₀ (sub_pos.mpr he)).mp hle]

end MaynardReduction
