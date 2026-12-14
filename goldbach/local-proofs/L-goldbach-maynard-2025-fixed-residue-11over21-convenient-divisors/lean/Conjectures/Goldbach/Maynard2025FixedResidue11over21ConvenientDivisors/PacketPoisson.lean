import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Fourier
import Mathlib.Analysis.Fourier.PoissonSummation

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

theorem packetHat_integral (ξ : ℝ) :
    packetHat ξ = ∫ z : ℝ, (bump z:ℂ) * circle (-ξ*z) := by
  unfold packetHat
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro z hz
  have hn : bump z ≠ 0 := by
    intro he
    exact hz (by simp [he])
  obtain ⟨h₁,h₂⟩ := bump_support hn
  exact ⟨by linarith,by linarith⟩

noncomputable def packetSchwartz {s : ℝ} (hs : 0 < s) : 𝓢(ℝ,ℂ) := by
  let f := fun z : ℝ => (bump (z/s):ℂ)
  have h₁ : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 3*s))
    intro z hz
    by_contra hn
    have h' : bump (z/s) ≠ 0 := fun h => hn (by simp [f,h])
    obtain ⟨ha,hb⟩ := bump_support h'
    exact hz ⟨by linarith [(lt_div_iff₀ hs).mp ha],by linarith [(div_lt_iff₀ hs).mp hb]⟩
  have h₂ : ContDiff ℝ ∞ f := by
    have hb : ContDiff ℝ ∞ (fun z : ℝ => z/s) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp (bump_smooth.comp hb)
  exact h₁.toSchwartzMap h₂

theorem packetSchwartz_fourier {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (packetSchwartz hs) ξ = (s:ℂ) * packetHat (ξ*s) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,packetHat_integral]
  have h := Measure.integral_comp_div (fun z : ℝ => (bump z:ℂ) * circle (-(ξ*s)*z)) s
  rw [abs_of_pos hs,Complex.real_smul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  change Complex.exp (((-2*Real.pi*z*ξ:ℝ):ℂ)*Complex.I) * (bump (z/s):ℂ) = _
  rw [mul_comm,circle]
  have he : -2*Real.pi*z*ξ = 2*Real.pi*(-(ξ*s)*(z/s)) := by field_simp
  rw [he]

theorem packetHat_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, |ξ|^k*‖packetHat ξ‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := (𝓕 (packetSchwartz (by norm_num : (0:ℝ) < 1))).decay k 0
  refine ⟨C,hC,?_⟩
  intro ξ
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,packetSchwartz_fourier,
    mul_one,Complex.ofReal_one,one_mul] using h ξ

noncomputable def packetMode (s y : ℝ) (n : ℤ) :=
  (s:ℂ) * packetHat ((n:ℝ)*s) * circle ((n:ℝ)*y)

theorem packet_poisson {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (∑' n : ℤ, (bump ((y+n)/s):ℂ)) = ∑' n : ℤ, packetMode s y n := by
  apply (SchwartzMap.tsum_eq_tsum_fourier (packetSchwartz hs) y).trans
  apply tsum_congr
  intro n
  rw [packetMode,packetSchwartz_fourier,fourier_coe_apply,circle]
  push_cast
  ring_nf

theorem packetMode_tail {s y X C : ℝ} {H k : ℕ} (hs : 0 < s) (hx : 0 < X)
    (hh : X ≤ ((H:ℝ)+1)*s) (hc : ∀ ξ : ℝ, |ξ|^(k+2)*‖packetHat ξ‖ ≤ C)
    {n : ℤ} (hn : n ∉ Icc (-(H:ℤ)) (H:ℤ)) :
    ‖packetMode s y n‖ ≤ C/(X^k*s)*(1/(n:ℝ)^2) := by
  have h' : (H:ℤ)+1 ≤ |n| := by
    rw [mem_Icc] at hn
    have h₁ := le_abs_self n
    have h₂ := neg_le_abs n
    omega
  have hu : (H:ℝ)+1 ≤ |(n:ℝ)| := by exact_mod_cast h'
  have hp : 0 < |(n:ℝ)| := lt_of_lt_of_le (by positivity) hu
  have hn' := abs_pos.mp hp
  have hx' : X ≤ |(n:ℝ)*s| := by
    rw [abs_mul,abs_of_pos hs]
    exact hh.trans (mul_le_mul_of_nonneg_right hu hs.le)
  have h₀ : X^k*|(n:ℝ)*s|^2*‖packetHat ((n:ℝ)*s)‖ ≤ C := by
    apply le_trans _ (hc ((n:ℝ)*s))
    rw [pow_add]
    gcongr
  rw [sq_abs,mul_pow] at h₀
  rw [packetMode,norm_mul,circle_norm,mul_one,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs]
  rw [show C/(X^k*s)*(1/(n:ℝ)^2) = C/(X^k*s*(n:ℝ)^2) by field_simp,
    le_div_iff₀ (by positivity)]
  linarith only [h₀]

theorem packet_poisson_cut (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s X : ℝ} {H : ℕ}, 0 < s → 0 < X → X ≤ ((H:ℝ)+1)*s →
      ∀ y : ℝ, ‖(∑' n : ℤ, (bump ((y+n)/s):ℂ)) -
        ∑ n ∈ Icc (-(H:ℤ)) (H:ℤ), packetMode s y n‖ ≤ C/(X^k*s) := by
  obtain ⟨C,hC,hc⟩ := packetHat_decay (k+2)
  let F : ℤ → ℝ := fun n => 1/(n:ℝ)^2
  have hf : Summable F := Real.summable_one_div_int_pow.mpr (by decide)
  let S := ∑' n : ℤ, F n
  have hs₀ : 0 ≤ S := tsum_nonneg (fun n => by unfold F; positivity)
  refine ⟨C*(1+S),by positivity,?_⟩
  intro s X H hs hx hh y
  let I := Icc (-(H:ℤ)) (H:ℤ)
  let W := packetMode s y
  let R := fun n => if n ∈ I then (0:ℂ) else W n
  let P := fun n => if n ∈ I then W n else 0
  have hp : ∀ n ∉ I, P n = 0 := by intro n hn; simp [P,hn]
  have hq : Summable P := summable_of_ne_finset_zero hp
  have hr : ∀ n, ‖R n‖ ≤ C/(X^k*s)*F n := by
    intro n
    unfold R
    split
    · rw [norm_zero]
      unfold F
      positivity
    · rename_i hn
      exact packetMode_tail hs hx hh hc hn
  have hg := hf.mul_left (C/(X^k*s))
  have hR : Summable R := Summable.of_norm_bounded hg hr
  have he : (∑' n, W n) = (∑ n ∈ I, W n) + ∑' n, R n := by
    have hw : ∀ n, W n = P n + R n := by
      intro n
      unfold P R
      split <;> simp
    rw [tsum_congr hw,hq.tsum_add hR,tsum_eq_sum hp]
    congr 1
    exact sum_congr rfl (fun n hn => by simp [P,hn])
  rw [packet_poisson hs y,he,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hR.norm).trans
  apply (Summable.tsum_le_tsum hr hR.norm hg).trans
  rw [tsum_mul_left]
  change C/(X^k*s)*S ≤ _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

noncomputable def apPacket (M : ℝ) (q r : ℤ) :=
  ∑ m ∈ (smoothBox M).filter (fun m => q ∣ m-r), (bump (m/M):ℂ)

theorem apPacket_lattice {M : ℝ} (hm : 0 < M) {q : ℤ} (hq : 0 < q) (r : ℤ) :
    apPacket M q r = ∑' n : ℤ, (bump (((r:ℝ)/q+n)/(M/q)):ℂ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let L := (smoothBox M).filter (fun m => q ∣ m-r)
  let u := fun m : ℤ => (m-r)/q
  have he (m : ℤ) (h : m ∈ L) : r+q*u m = m := by
    unfold u
    rw [Int.mul_ediv_cancel' (mem_filter.mp h).2]
    ring
  have hi : Set.InjOn u L := by
    intro m hm' l hl h
    exact (he m hm').symm.trans ((congrArg (fun n => r+q*n) h).trans (he l hl))
  have hv (n : ℤ) : ((r:ℝ)/q+n)/(M/q) = ((r+q*n:ℤ):ℝ)/M := by
    push_cast
    field_simp
  rw [tsum_eq_sum (s := L.image u),sum_image hi]
  · apply sum_congr rfl
    intro m hm'
    rw [hv,he m hm']
  intro n hn
  rw [hv]
  by_contra h
  have h' : bump (((r+q*n:ℤ):ℝ)/M) ≠ 0 := fun hh => h (by rw [hh,Complex.ofReal_zero])
  obtain ⟨ha,hb⟩ := bump_support h'
  have hL : r+q*n ∈ L := by
    refine mem_filter.mpr ⟨box_mem.mpr ⟨by linarith [(lt_div_iff₀ hm).mp ha],
      by linarith [(div_lt_iff₀ hm).mp hb]⟩,?_⟩
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  apply hn
  refine mem_image.mpr ⟨_,hL,?_⟩
  apply mul_left_cancel₀ hq.ne'
  exact add_left_cancel (he _ hL)

theorem apPacket_cut (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M X : ℝ} {q : ℤ} {H : ℕ}, 0 < M → 0 < q → 0 < X →
      X ≤ ((H:ℝ)+1)*(M/q) → ∀ r : ℤ,
      ‖apPacket M q r - ∑ n ∈ Icc (-(H:ℤ)) (H:ℤ), packetMode (M/q) ((r:ℝ)/q) n‖ ≤
        C/(X^k*(M/q)) := by
  obtain ⟨C,hC,h⟩ := packet_poisson_cut k
  refine ⟨C,hC,?_⟩
  intro M X q H hm hq hx hh r
  rw [apPacket_lattice hm hq]
  exact h (by positivity) hx hh _

-- A power margin in the frequency window suffices for arbitrary decay.
theorem apPacket_power {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x M : ℝ} {q : ℤ} {H : ℕ}, 1 ≤ x → 1 ≤ M → 0 < q →
      (q:ℝ) ≤ x^8 → (q:ℝ)*x^ε ≤ ((H:ℝ)+1)*M → ∀ r : ℤ,
      ‖apPacket M q r - ∑ n ∈ Icc (-(H:ℤ)) (H:ℤ), packetMode (M/q) ((r:ℝ)/q) n‖ ≤
        C/x^A := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((A+8)/ε)
  obtain ⟨C,hC,h⟩ := apPacket_cut k
  refine ⟨C,hC,?_⟩
  intro x M q H hx hm hq hq' hh r
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < M := by linarith
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hh' : x^ε ≤ ((H:ℝ)+1)*(M/q) := by
    rw [← mul_div_assoc,le_div_iff₀ hq₀,mul_comm]
    exact hh
  apply (h hm₀ hq (by positivity) hh' r).trans
  apply div_le_div_of_nonneg_left hC.le (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ hq₀]
  apply (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ x^A)).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hm)
  rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_natCast x 8,← Real.rpow_add hx₀]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith only [(div_lt_iff₀ hε).mp hk]

end FactorRow
end MaynardReduction
