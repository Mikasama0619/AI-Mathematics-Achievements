import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.IntegerRanges

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem occupied_scales {T : Family} {V H : Finset ℤ} {a : ℤ} {N Q R B x : ℝ}
    (h : Window (rows V T) H a x N Q R B)
    (hn : 2*N ≤ x) (hk : N/Q ≤ x) (ha : (a.natAbs : ℝ) ≤ x)
    (hh : ∀ z ∈ H, (z.natAbs : ℝ) ≤ x) (hx : 2 ≤ x)
    {i : Block} (hi : i ∈ (support (frequencies (rows V T) H a) (rows V T)).image indexOf) :
    scale i.2.1 ≤ x^6 ∧ scale i.2.2.1 ≤ x^2 ∧ scale i.2.2.2 ≤ x^2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,hp⟩ := mem_product.mp hz
  have hu (y : ℤ) (hy : y ≠ 0) := scale_le (belongs_log hy)
  have hs (y : ℤ) : scale (Nat.log 2 y.natAbs) ≤ max 1 (y.natAbs : ℝ) := by
    by_cases hy : y = 0
    · simp [hy,scale]
    exact (hu y hy).trans (le_max_right _ _)
  have hxp : 0 < x := by linarith
  have h₁ : (z.1.natAbs : ℝ) ≤ x^6 := by
    obtain ⟨⟨b,y⟩,hb,he⟩ := mem_image.mp (mem_erase.mp hl).2
    rw [← he]
    obtain ⟨hb,hy⟩ := mem_product.mp hb
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp hy
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.rows b hb
    have hf := phase_size (a := a) (b := b) (h := y)
      (Nat.le_floor (hh _ ha₁)) (Nat.le_floor (hh _ ha₂))
      (Nat.le_floor (h₅.trans hk)) (Nat.le_floor (h₆.trans hk))
      (Nat.le_floor (h₁.trans hn)) (Nat.le_floor (h₂.trans hn))
      (Nat.le_floor (h₃.trans hn)) (Nat.le_floor (h₄.trans hn))
    apply le_trans (Nat.cast_le.mpr hf)
    push_cast
    have hf' := Nat.floor_le hxp.le
    calc
      _ ≤ x*x*x*x*x^2 := by gcongr
      _ = _ := by ring
  refine ⟨(hu z.1 (mem_erase.mp hl).1).trans h₁,(hs _).trans ?_,(hs _).trans ?_⟩
  all_goals
    obtain ⟨b,hb,he⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := h.rows b hb
    apply max_le (one_le_pow₀ (by linarith : 1 ≤ x))
    rw [← he]
    simp only [st,Int.natAbs_mul,Nat.cast_mul,sq]
    apply mul_le_mul _ _ (by positivity) hxp.le <;> exact le_trans (by assumption) hn

/-- The positive-frequency analytic estimate needed for a single choice of weight. -/
def KernelEstimate (x R t J : ℝ) (g : Kernel) : Prop :=
  ∀ i : Block, scale i.2.1 ≤ x^6 → scale i.2.2.1 ≤ x^2 → scale i.2.2.2 ≤ x^2 →
    RectangleEstimate i g (J*x^(t/2)*tileCost R R i)

theorem physical_estimate {t J : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ}
      {H V C D : Finset ℤ} {T : Family} {w : InputWeight}
      {G : ℤ → ℤ → ℝ} {P : Finset Triple} {u : Coef},
      0 ≤ q → FouvryRange n q r t → Reduced T V → LocalRanges T V (x^n) (x^q) →
      (V.card : ℝ) ≤ 4*x^q → (0 : ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ c ∈ C, 0 < c) → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d ∧ G c d ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      P ⊆ C ×ˢ D ×ˢ V → (∀ p ∈ P, 1 ≤ G p.1 p.2.1) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      KernelEstimate x (x^r) t J (kloosterman C D (fun c d => G c d)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*x^t) := by
  obtain ⟨A,hA,h⟩ := raw_estimate ht hJ a
  refine ⟨A,hA,?_⟩
  filter_upwards [h,physical_ranges ht,log_window (a := a) ht,
    eventually_ge_atTop (a.natAbs : ℝ),eventually_ge_atTop (4:ℝ)] with x hraw hphys hlog hax hx
  intro n q r H V C D T w G P u hq hf hr hloc hv hz hcut hp hw hg hC hD hP hm hu hspec
  have hn : 0 ≤ n := by linarith [hf.short]
  have hxp : 0 < x := by linarith
  have hx' : 1 < x := by linarith
  obtain ⟨hT,hcard,hsmall,hh⟩ := hphys hq hf hr hloc hv hz hcut
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hrp : 0 < x^r := by positivity
  apply hraw hX (Nat.floor_le hxp.le) hn hf hcard ha (Nat.le_floor hax) hT hloc hp hh
    hsmall hz hw hg hC hD hP hm hu hcut hrp.le hrp.le (by linarith) (by linarith)
  intro i hi
  have hwin : Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) :=
    hloc.window hxp (one_le_rpow hx'.le hn) (by positivity) hrp (one_le_rpow hx'.le ht.le)
      (fun z h => hlog (by positivity) (by positivity) z (hcut z h))
  obtain ⟨hn',hk,_⟩ := power_height hf hx hq hn
  have hy : ∀ z ∈ H, (z.natAbs : ℝ) ≤ x :=
    fun z h => (Nat.cast_le.mpr (hh z h)).trans (Nat.floor_le hxp.le)
  obtain ⟨h₁,h₂,h₃⟩ := occupied_scales hwin hn' hk hax hy (by linarith) hi
  exact hspec i h₁ h₂ h₃

end FactorRow
end MaynardReduction
