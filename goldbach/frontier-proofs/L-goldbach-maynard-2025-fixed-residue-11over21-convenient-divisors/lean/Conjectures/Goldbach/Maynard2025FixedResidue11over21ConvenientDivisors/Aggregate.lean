import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Envelope
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interval
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Rough
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Reduction

namespace MaynardReduction
open Filter Topology Real Set

theorem exceptional_eventually (w : ℝ → ℝ)
    (hc : ContinuousOn w (Ici 1))
    (hinv : ∀ {t : ℝ}, 1 ≤ t → t ≤ 2 → w t = 1 / t)
    (hd : ∀ {t : ℝ}, 2 < t → HasDerivAt (fun x => x * w x) (w (t-1)) t)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ z x : ℝ, 2 ≤ z → z ≤ x → x ≤ z ^ (8:ℕ) →
      Approx (fun y b => (roughPrefix y b).card) w C z x)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ < 1/55) :
    ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, x ^ (499/1000 : ℝ) ≤ Q → Q ≤ x ^ (1/2+δ) →
      ((exceptional Q (x ^ lo δ) (x ^ hi δ)).card : ℝ) ≤ (88/5)*δ*Q := by
  have hw : ContinuousAt w 7 := hc.continuousAt (Ici_mem_nhds (by norm_num))
  have h := eventually_interval _ w hw (seven_of_delay w hc hinv hd) ha
  obtain ⟨Y,hY⟩ := eventually_atTop.1 h
  have hg : 0 < gap δ := by unfold gap lo; linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop Y),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1000/δ))] with x hx hy hl
  intro Q hq hq'
  apply large_moduli hx hδ hu _ hq hq'
  · exact fun y hle => hY y (hy.trans hle)
  · rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hl

end MaynardReduction
