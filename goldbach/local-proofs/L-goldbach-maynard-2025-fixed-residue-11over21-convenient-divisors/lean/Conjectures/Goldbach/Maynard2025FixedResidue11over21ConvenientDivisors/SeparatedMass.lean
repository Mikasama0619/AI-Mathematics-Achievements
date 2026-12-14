import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.RatioNeighbours

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def modVector (R H : ℝ) (z : Triple) (c : ℤ) :=
  oscRow R H c z.1 z.2.1 (z.2.2*c)

noncomputable def farMass (i : Block) (R H : ℝ) (Q : ℕ) :=
  ∑ z ∈ rectangle i \ rareSet R i,
    (apartSum (smoothBox R) Q (modVector R H z)).re

noncomputable def rareKernel (i : Block) (R H : ℝ) :=
  ∑ z ∈ rareSet R i, ‖oscKernel R H z.1 z.2‖^2

theorem kept_identity (i : Block) (R H : ℝ) :
    keptMass i R H =
      ∑ z ∈ rectangle i \ rareSet R i, ∑ c ∈ smoothBox R, ‖modVector R H z c‖^2 := by
  classical
  have he : rectangle i \ rareSet R i =
      (rectangle i).filter (fun z => GoodRatio R (scale i.2.1) (scale i.2.2.1)
        (scale i.2.2.2) (z.1,z.2.1)) := by
    ext z
    rw [Finset.mem_sdiff,rareSet,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,of_not_not (fun hn => h.2 ⟨h.1,hn⟩)⟩,
      fun h => ⟨h.1,fun hn => hn.2 h.2⟩⟩
  rw [he,sum_filter,keptMass]
  apply sum_congr rfl
  intro z _
  by_cases h : GoodRatio R (scale i.2.1) (scale i.2.2.1) (scale i.2.2.2) (z.1,z.2.1)
  · simp [keepRatio,h,modVector]
  simp [keepRatio,h]

theorem separated_error (i : Block) (R H : ℝ) (Q : ℕ) :
    |rectMass i (oscKernel R H) - (rareKernel i R H + farMass i R H Q)| ≤
      ((Q:ℝ)*Q*(2*Q+1))*keptMass i R H := by
  classical
  have hsub : rareSet R i ⊆ rectangle i := filter_subset _ _
  rw [rectMass,rareKernel,farMass,
    ← sub_sub, ← sum_sdiff_eq_sub hsub, ← sum_sub_distrib,kept_identity,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  change |‖∑ c ∈ smoothBox R, modVector R H z c‖^2 - _| ≤ _
  rw [neighbour_split _ Q,add_sub_cancel_right]
  exact (Complex.abs_re_le_norm _).trans (adjacent_energy _ _ _)

noncomputable def proximity (x t : ℝ) := ⌊x^(t/8)⌋₊

theorem proximity_size {x t : ℝ} (hx : 1 ≤ x) (ht : 0 < t) :
    1 ≤ proximity x t ∧
    (proximity x t:ℝ)*proximity x t*(2*proximity x t+1) ≤ 3*x^(3*t/8) := by
  have hx' : 0 < x := by linarith
  have he := Real.one_le_rpow hx (by positivity : 0 ≤ t/8)
  have hq : (proximity x t:ℝ) ≤ x^(t/8) := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (by simpa using he),?_⟩
  calc
    _ ≤ x^(t/8)*x^(t/8)*(3*x^(t/8)) := by
      have hh : 2*(proximity x t:ℝ)+1 ≤ 3*x^(t/8) := by linarith
      gcongr
    _ = _ := by
      rw [show 3*t/8 = t/8+t/8+t/8 by ring,Real.rpow_add hx',Real.rpow_add hx']
      ring

theorem short_separated {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 20 ≤ x → ∀ R : ℝ, 2 ≤ R → R ≤ x →
      ∀ i : Block, scale i.2.2.1 ≤ 4*x^2 → scale i.2.2.2 ≤ 4*x^2 →
      4 ≤ scale i.2.2.2 → scale i.2.2.2 ≤ 8*scale i.2.2.1 →
      |rectMass i (oscKernel R (x^(t/32))) -
        (rareKernel i R (x^(t/32)) + farMass i R (x^(t/32)) (proximity x t))| ≤
        C*x^(t/2)*tileCost R R i := by
  obtain ⟨C,hC,h⟩ := kept_uniform (by positivity : 0 < t/4)
  refine ⟨3*C,by positivity,?_⟩
  intro x hx R hr hu i hs hb hj hc
  have hx' : 0 < x := by linarith
  have hm := h x hx R hr hu i hs hb hj hc
  rw [show t/4/8 = t/32 by ring,show t/4/2 = t/8 by ring] at hm
  have hn : 0 ≤ keptMass i R (x^(t/32)) := by
    rw [kept_identity]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply (separated_error _ _ _ _).trans
  apply (mul_le_mul (proximity_size (by linarith : 1 ≤ x) ht).2 hm hn (by positivity)).trans
  rw [show t/2 = 3*t/8+t/8 by ring,Real.rpow_add hx']
  exact le_of_eq (by ring)

theorem rare_empty {R : ℝ} {i : Block} (hr : 0 < R) (h : Room R i) :
    rareSet R i = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro z hz
  exact (mem_filter.mp hz).2 (room_good hr (by unfold scale; positivity : 0 < scale i.2.2.1)
    (by unfold scale; positivity : 0 < scale i.2.2.2)
    (by unfold scale; positivity : 0 ≤ scale i.2.1) h _)

theorem critical_separated {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {i : Block},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
      (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
      rectMass i (smoothKernel (x^r)) ≤ C*x^(t/2)*tileCost (x^r) (x^r) i +
        2*(rareKernel i (x^r) (x^(t/32)) + farMass i (x^r) (x^(t/32)) (proximity x t)) := by
  obtain ⟨B,hB,h⟩ := critical_nonzero (by positivity : 0 < t/32) ht
  obtain ⟨D,hD,hd⟩ := short_separated ht
  refine ⟨B+2*D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (20:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x hu hx h₄ h₂
  intro n q r i hf hq hqr hL hs hs' hb hb'
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hr := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (critical_exponents hf hq hqr).1.le)
  have hr' : x^r ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show r ≤ 1 by linarith [hf.empty,hf.short])).trans (Real.rpow_one x).le
  have hn : x^n ≤ x := (Real.rpow_le_rpow_of_exponent_le hx'
    (show n ≤ 1 by linarith [hf.small])).trans (Real.rpow_one x).le
  have hn₀ : 4 ≤ x^n := h₄.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (by linarith [hf.short]))
  have hN : (2*x^n)^2 ≤ 4*x^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  have he := hd x hx _ hr hr' i (hs'.trans hN) (hb'.trans hN)
    (by nlinarith) (by nlinarith)
  linarith only [hu hf hq hqr hL hb',(abs_le.mp he).2]

end FactorRow
end MaynardReduction
