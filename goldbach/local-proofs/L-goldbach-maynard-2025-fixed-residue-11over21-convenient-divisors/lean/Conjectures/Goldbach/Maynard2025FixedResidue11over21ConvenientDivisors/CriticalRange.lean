import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmoothWeight

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem critical_exponents {n q r t : ℝ} (h : FouvryRange n q r t)
    (hq : 0 ≤ q) (hqr : 1/2-t ≤ q+r) :
    1/3 < r ∧ 2*n+t < 1/2 ∧ 2*n+1/3 < 2*r := by
  exact ⟨by linarith [h.short,h.small],by linarith [h.short,h.small],
    by linarith [h.short,h.small]⟩

theorem critical_size {x N R B S T L : ℝ} (hx : 0 < x) (hn : 0 < N) (hr : 0 < R)
    (hs : S ≤ (2*N)^2) (ht : N^2 ≤ 2*T) (hl : L ≤ 8*R^2*N^4*B/x)
    (hgap : 16*N^2 ≤ R^2) (hsmall : 64*N^2*B ≤ x) :
    2*(S*T+L) ≤ T*R^2 := by
  have ht' : 0 < T := by nlinarith
  have h₁ : 4*(S*T) ≤ T*R^2 := by
    rw [← mul_assoc,mul_comm T]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs,hgap]) ht'.le
  have h₂ : 4*L ≤ T*R^2 := by
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ N^2*R^2 by positivity)
    have hq := mul_le_mul_of_nonneg_right ht (show 0 ≤ R^2*x by positivity)
    rw [← mul_div_cancel_right₀ (4*L) hx.ne',div_le_iff₀ hx]
    linarith only [(le_div_iff₀ hx).mp hl,hh,hq]
  linarith only [h₁,h₂]

theorem eventually_critical :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r t S T L : ℝ}, FouvryRange n q r t →
      0 ≤ q → 1/2-t ≤ q+r →
      S ≤ (2*x^n)^2 → (x^n)^2 ≤ 2*T → L ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
      S*T+L < T*(x^r)^2 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 16),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop 64)]
    with x hx h₁ h₂
  intro n q r t S T L h hq hqr hs ht hl
  have hx' : 0 < x := by linarith
  obtain ⟨_,ha,hb⟩ := critical_exponents h hq hqr
  have hgap : 16*(x^n)^2 ≤ (x^r)^2 := by
    apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x^n))).trans
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    apply rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  have hsmall : 64*(x^n)^2*x^t ≤ x := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
      (sq_nonneg (x^n))) (by positivity : 0 ≤ x^t)).trans
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_add hx']
    apply le_trans _ (Real.rpow_one x).le
    apply rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  have he := critical_size hx' (by positivity) (by positivity) hs ht hl hgap hsmall
  have ht' : 0 < T := by linarith [show 0 < (x^n)^2 by positivity]
  linarith only [he,show 0 < T*(x^r)^2 by positivity]

def LowerRows (T : Family) (V : Finset ℤ) (N : ℝ) : Prop :=
  ∀ q ∈ V, ∀ p ∈ T q, N ≤ (p.1.natAbs : ℝ) ∧ N ≤ ((shifted q p).natAbs : ℝ)

theorem log_scale {z : ℤ} (hz : 0 < z) :
    scale (Nat.log 2 z.natAbs) ≤ (z.natAbs : ℝ) ∧
      (z.natAbs : ℝ) ≤ 2*scale (Nat.log 2 z.natAbs) := by
  have h := belongs_log hz.ne'
  refine ⟨scale_le h,?_⟩
  unfold scale
  have he := h.2.le
  rw [pow_succ,mul_comm] at he
  exact_mod_cast he

theorem occupied_focus {T : Family} {H V : Finset ℤ} {a : ℤ} {N Q R B x : ℝ}
    (w : Window (rows V T) H a x N Q R B) (hr : Reduced T V) (hl : LowerRows T V N)
    {i : Block} (hi : i ∈ (support (frequencies (rows V T) H a) (rows V T)).image indexOf) :
    scale i.2.1 ≤ 8*R^2*N^4*B/x ∧
    N^2 ≤ 2*scale i.2.2.1 ∧ scale i.2.2.1 ≤ (2*N)^2 ∧
    N^2 ≤ 2*scale i.2.2.2 ∧ scale i.2.2.2 ≤ (2*N)^2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hf,hp⟩ := mem_product.mp hz
  refine ⟨(scale_le (belongs_log (mem_erase.mp hf).1)).trans (w.freq_bound hf),?_⟩
  obtain ⟨b,hb,he⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := w.rows b hb
  unfold indexOf
  rw [← he]
  have hn := w.nmin
  have hh : 0 ≤ N := by linarith
  have pair {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
      (h₁ : N ≤ (u.natAbs : ℝ)) (h₂ : N ≤ (v.natAbs : ℝ))
      (h₃ : (u.natAbs : ℝ) ≤ 2*N) (h₄ : (v.natAbs : ℝ) ≤ 2*N) :
      N^2 ≤ 2*scale (Nat.log 2 (u*v).natAbs) ∧ scale (Nat.log 2 (u*v).natAbs) ≤ (2*N)^2 := by
    obtain ⟨ha,hb⟩ := log_scale (mul_pos hu hv)
    refine ⟨le_trans ?_ hb,le_trans ha ?_⟩ <;>
      rw [Int.natAbs_mul,Nat.cast_mul,sq] <;> gcongr
  obtain ⟨⟨q,p,y⟩,hm,rfl⟩ := mem_image.mp hb
  obtain ⟨hq,hy⟩ := mem_sigma.mp hm
  obtain ⟨hp,hy⟩ := mem_product.mp hy
  obtain ⟨ha,_,hb⟩ := hr.positive q hq p hp
  obtain ⟨hc,_,hd⟩ := hr.positive q hq y hy
  obtain ⟨hn,hu⟩ := hl q hq p hp
  obtain ⟨hm,hv⟩ := hl q hq y hy
  exact ⟨(pair hb hd hu hv h₃ h₄).1,(pair hb hd hu hv h₃ h₄).2,pair ha hc hn hm h₁ h₂⟩

def CriticalEstimate (x N R t J : ℝ) : Prop :=
  ∀ i : Block, scale i.2.1 ≤ 8*R^2*N^4*x^t/x →
    N^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*N)^2 →
    N^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*N)^2 →
    scale i.2.2.1*scale i.2.2.2 + scale i.2.1 < scale i.2.2.2*R^2 →
    RectangleEstimate i (smoothKernel R) (J*x^(t/2)*tileCost R R i)

theorem critical_reduction {t J : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ}
      {H V : Finset ℤ} {T : Family} {w : InputWeight} {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t →
      Reduced T V → LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card : ℝ) ≤ 4*x^q → (0 : ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      CriticalEstimate x (x^n) (x^r) t J →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*x^t) := by
  obtain ⟨A,hA,h⟩ := raw_estimate ht hJ a
  refine ⟨A,hA,?_⟩
  filter_upwards [h,physical_ranges ht,log_window (a := a) ht,eventually_critical,
    eventually_ge_atTop (a.natAbs : ℝ),eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x hraw hphys hlog hcrit hax hx hpow
  intro n q r H V T w P u hq hqr hf hr hloc hlo hv hz hcut hw hp hu hspec
  have hn : 0 ≤ n := by linarith [hf.short]
  have hxp : 0 < x := by linarith
  have hx' : 1 < x := by linarith
  have hR : 2 ≤ x^r := hpow.trans
    (Real.rpow_le_rpow_of_exponent_le hx'.le (critical_exponents hf hq hqr).1.le)
  obtain ⟨hT,hcard,hsmall,hh⟩ := hphys hq hf hr hloc hv hz hcut
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hrp : 0 < x^r := by positivity
  have hP : P ⊆ smoothBox (x^r) ×ˢ smoothBox (x^r) ×ˢ V := by
    intro p h
    obtain ⟨hc,hd,hv⟩ := hp p h
    exact mem_product.mpr ⟨central_mem hrp hc,mem_product.mpr ⟨central_mem hrp hd,hv⟩⟩
  have hm : ∀ p ∈ P, 1 ≤ smoothG (x^r) p.1 p.2.1 := by
    intro p h
    obtain ⟨hc,hd,_⟩ := hp p h
    exact (smoothG_one hrp hc hd).ge
  apply hraw hX (Nat.floor_le hxp.le) hn hf hcard ha (Nat.le_floor hax) hT hloc
    (fun _ => box_pos hrp) hh hsmall hz hw (fun c _ d _ => smoothG_bounds _ c d)
    (box_card hR) (box_card hR) hP hm hu hcut hrp.le hrp.le (by linarith) (by linarith)
  intro i hi
  have hwin : Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) :=
    hloc.window hxp (one_le_rpow hx'.le hn) (by positivity) hrp (one_le_rpow hx'.le ht.le)
      (fun z h => hlog (by positivity) (by positivity) z (hcut z h))
  obtain ⟨hL,hS,hS',hT,hT'⟩ := occupied_focus hwin hr hlo hi
  exact hspec i hL hS hS' hT hT' (hcrit hf hq hqr hS' hT hL)

end FactorRow
end MaynardReduction
