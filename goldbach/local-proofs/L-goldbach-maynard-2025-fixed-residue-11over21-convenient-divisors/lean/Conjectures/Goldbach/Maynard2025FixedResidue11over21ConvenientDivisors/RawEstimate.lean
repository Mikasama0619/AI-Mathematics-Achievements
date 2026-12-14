import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

structure LocalRanges (T : Family) (V : Finset ℤ) (N Q : ℝ) : Prop where
  bound : ∀ q ∈ V, ∀ p ∈ T q, (p.1.natAbs : ℝ) ≤ 2*N ∧
    ((shifted q p).natAbs : ℝ) ≤ 2*N ∧ (p.2.natAbs : ℝ) ≤ N/Q

theorem LocalRanges.window {T : Family} {V H : Finset ℤ} {a : ℤ}
    {x N Q R B : ℝ} (h : LocalRanges T V N Q) (hx : 0 < x) (hn : 1 ≤ N)
    (hq : 0 < Q) (hr : 0 < R) (hb : 1 ≤ B)
    (hf : ∀ z ∈ H, (a.natAbs : ℝ)*z.natAbs ≤ Q*R^2*N*B/x) :
    Window (rows V T) H a x N Q R B := by
  refine ⟨hx,hn,hq,hr,hb,?_,hf⟩
  intro b hb
  obtain ⟨⟨q,p,z⟩,hs,rfl⟩ := mem_image.mp hb
  obtain ⟨hv,hm⟩ := mem_sigma.mp hs
  obtain ⟨hp,hz⟩ := mem_product.mp hm
  obtain ⟨hn,hu,hk⟩ := h.bound q hv p hp
  obtain ⟨hm,hv,hj⟩ := h.bound q hv z hz
  exact ⟨hn,hm,hu,hv,hk,hj⟩

theorem raw_estimate {t J : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) (a : ℤ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ {X : ℕ} {n q r c d : ℝ}
      {H U K V C D : Finset ℤ} {T : Family} {w : InputWeight}
      {G : ℤ → ℤ → ℝ} {P : Finset Triple} {u : Coef},
      2 ≤ X → (X : ℝ) ≤ x → 0 ≤ n → FouvryRange n q r t →
      CardRanges H U K V x (x^n) (x^q) (x^r) (x^t) →
      a ≠ 0 → a.natAbs ≤ X → RawFamily T V U K X →
      LocalRanges T V (x^n) (x^q) → (∀ c ∈ C, 0 < c) →
      (∀ h ∈ H, h.natAbs ≤ X) → H.card ≤ U.card*K.card →
      (0 : ℤ) ∉ H → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ c ∈ C, ∀ d ∈ D, 0 ≤ G c d ∧ G c d ≤ 1) →
      (C.card : ℝ) ≤ 2*x^r → (D.card : ℝ) ≤ 2*x^r →
      P ⊆ C ×ˢ D ×ˢ V → (∀ p ∈ P, 1 ≤ G p.1 p.2.1) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      (∀ h ∈ H, (h.natAbs : ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      0 ≤ c → 0 ≤ d → c ≤ 2*x^r → d ≤ 2*x^r →
      let S := rows V T
      let L := frequencies S H a
      (∀ i ∈ (support L S).image indexOf,
        RectangleEstimate i (kloosterman C D (fun c d => G c d))
          (J*x^(t/2)*tileCost c d i)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ A*(x^n)^2/(x^q*x^t) := by
  obtain ⟨A,hA,h⟩ := weighted_tiles divisor_bound ht
  obtain ⟨B,hB,hcolors⟩ := colors_subpower divisor_bound ht
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [h,hcolors,rectangle_transfer ht hJ,log_window (a := a) ht,
    eventually_gt_atTop (1:ℝ)] with x hw hc hrect hlog hx
  intro X n q r c d H U K V C D T w G P u hX hXx hn hf hcard ha ha' hraw
    hr hp hh hsmall hzero hcoeff hG hC hD hP hm hu hcut hc₁ hd₁ hc₂ hd₂
  dsimp only
  intro hspec
  have hx' : 0 < x := by linarith
  obtain ⟨k,hk,hfact⟩ := hc X hX hXx
  have hcan := hraw.candidates hX hfact
  have hwin : Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) :=
    hr.window hx' (Real.one_le_rpow hx.le hn) (by positivity) (by positivity)
      (Real.one_le_rpow hx.le ht.le)
      (fun z hz => hlog (by positivity) (by positivity) z (hcut z hz))
  have hv : ∀ z ∈ P, z.2.2 ∈ V :=
    fun z hz => (mem_product.mp (mem_product.mp (hP hz)).2).2
  have hreg : ∀ T' : Family, Regular T' V U K X → rows V T' ⊆ rows V T →
      ‖weighted P u (innerSum T' H a w)‖ ≤ A*(x^n)^2/(x^q*(x^t)^2) := by
    intro T' hT he
    apply hw hX hXx hf hcard ha ha' hT hp hh hsmall hzero hcoeff hG hC hD hP hm hu
    intro i hi
    apply hrect (hwin.restrict he) (fun b hb => (hT.row_facts hb).1) hc₁ hd₁ hc₂ hd₂ i hi
    exact hspec i (image_mono indexOf (support_mono he H a) hi)
  apply (hcan.bound hv hreg).trans
  apply (mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ A*(x^n)^2/(x^q*(x^t)^2))).trans
  exact le_of_eq (by field_simp)

end FactorRow
end MaynardReduction
