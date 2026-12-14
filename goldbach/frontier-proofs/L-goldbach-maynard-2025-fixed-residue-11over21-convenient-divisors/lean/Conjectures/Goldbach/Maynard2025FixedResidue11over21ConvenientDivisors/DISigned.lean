import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DIReindex
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Correlation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DIUniform

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

/- A row fixes the denominator multiplier c, without absolute values
inside the row or on the correlations between distinct c. -/
noncomputable def diLine (R : ℝ) (ψ : ℕ → ℝ) (z : Triple) (c : ℤ) : ℂ := by
  classical
  exact ∑ d ∈ diCarrier R,
    if IsCoprime (z.2.1*d) (z.2.2*c) then
      (diMajor ψ c d:ℂ) * exponential z.1 (z.2.1*d) (z.2.2*c).natAbs else 0

theorem di_signed_identity (R : ℝ) (ψ : ℕ → ℝ) (i : Block) :
    (∑ z ∈ rectangle i, ∑ c ∈ diCarrier R, ‖diLine R ψ z c‖^2) +
      (∑ z ∈ rectangle i, (crossSum (diCarrier R) (diLine R ψ z)).re) =
        rectMass i (diPhysical R ψ) := by
  rw [← sum_add_distrib,rectMass]
  apply sum_congr rfl
  intro z _
  exact (diagonal_identity (diCarrier R) (diLine R ψ z)).symm

theorem di_signed_moduli {t : ℝ} (ht : 0 < t) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ},
      FouvryRange n q r t → 0 ≤ q → 1/2-t ≤ q+r →
      ∃ ψ : ℕ → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
        (∀ z : ℕ, x^r ≤ (z:ℝ) → (z:ℝ) ≤ 2*x^r → ψ z = 1) ∧
      ∀ i : Block, scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
        (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
        (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
        (∑ z ∈ rectangle i, ∑ c ∈ diCarrier (x^r), ‖diLine (x^r) ψ z c‖^2) +
          (∑ z ∈ rectangle i, (crossSum (diCarrier (x^r)) (diLine (x^r) ψ z)).re) ≤
            J*x^((3*t/4)/2)*tileCost (x^r) (x^r) i := by
  obtain ⟨J,hJ,h⟩ := di_physical ht
  refine ⟨J,hJ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hs hx
  intro n q r hf hq hqr
  obtain ⟨ψ,hψ,hψ₁,hbound⟩ := hs hf hq hqr
  refine ⟨ψ,hψ,hψ₁,?_⟩
  intro i hW hU hU' hV hV'
  rw [di_signed_identity]
  apply (di_rectangle_le ψ (x^r) i).trans
  have hR : 0 ≤ x^r := by positivity
  have hcost := cost_nonneg hR hR i
  have hW₀ : 1 ≤ scale i.2.1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact (di_moment_duality ψ (x^r) _ _ _ _ (by positivity :
    0 ≤ J*x^((3*t/4)/2)*tileCost (x^r) (x^r) i)).mpr
      (hbound _ _ _ hW₀ hW hU hU' hV hV')

theorem di_padded_window {x n q r t : ℝ} {a : ℤ} {S : Finset FactorRow} {H : Finset ℤ}
    (hx : 1 ≤ x) (ht : 0 < t) (h : Window S H a x (x^n) (x^q) (x^r) (x^t)) :
    Window S H a x (x^n) (x^q) (x^(r+t/8)) (x^(3*t/4)) := by
  have h₀ := h.xpos
  refine ⟨h₀,h.nmin,h.qpos,by positivity,Real.one_le_rpow hx (by positivity),h.rows,?_⟩
  rw [di_padding_cutoff h₀]
  exact h.freq

theorem di_padded_card {x n q r t : ℝ} {H U K V : Finset ℤ}
    (hx : 0 < x) (h : CardRanges H U K V x (x^n) (x^q) (x^r) (x^t)) :
    CardRanges H U K V x (x^n) (x^q) (x^(r+t/8)) (x^(3*t/4)) := by
  refine ⟨?_,h.first,h.step,h.modulus⟩
  rw [di_padding_cutoff hx]
  exact h.freq

theorem di_transport_occupied {t J : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {T : Family} {V H : Finset ℤ} {a : ℤ}
      {ψ : ℕ → ℝ} {S : Finset FactorRow},
      Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) →
      Reduced T V → LowerRows T V (x^n) →
      S ⊆ rows V T → (∀ b ∈ S, b.Admissible) → x^r ≤ 2*x^(r+t/8) →
      (∀ i : Block, scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x →
        (x^n)^2 ≤ 2*scale i.2.2.1 → scale i.2.2.1 ≤ (2*x^n)^2 →
        (x^n)^2 ≤ 2*scale i.2.2.2 → scale i.2.2.2 ≤ (2*x^n)^2 →
        (∑ z ∈ rectangle i, ∑ c ∈ diCarrier (x^r), ‖diLine (x^r) ψ z c‖^2) +
          (∑ z ∈ rectangle i, (crossSum (diCarrier (x^r)) (diLine (x^r) ψ z)).re) ≤
            J*x^((3*t/4)/2)*tileCost (x^r) (x^r) i) →
      ∀ i ∈ (support (frequencies S H a) S).image indexOf,
        tileMass (frequencies S H a) S (diPhysical (x^r) ψ) i ≤
          (x^(3*t/4))^2 * sizeBound x (x^n) (x^(r+t/8)) := by
  filter_upwards [rectangle_transfer (by positivity : 0 < 3*t/4) hJ,
    eventually_ge_atTop (1:ℝ)] with x hrect hx
  intro n q r T V H a ψ S hwin hr hlo hs hb hpad hdi i hi
  have hx₀ := hwin.xpos
  have hR : 0 ≤ x^r := by positivity
  have hwin' := (di_padded_window hx ht hwin).restrict hs
  have hi' := image_mono indexOf (support_mono hs H a) hi
  obtain ⟨hW,hU,hU',hV,hV'⟩ := occupied_focus hwin hr hlo hi'
  apply hrect (C := diCarrier (x^r)) (D := diCarrier (x^r)) (G := diMajor ψ)
    hwin' hb hR hR hpad hpad i hi
  apply rectangle_of_mass
  have h := hdi i hW hU hU' hV hV'
  rw [di_signed_identity] at h
  exact h

set_option maxHeartbeats 750000 in
theorem di_weighted {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family}
      {w : InputWeight} {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ‖weighted P u (innerSum T H a w)‖ ≤ C*(x^n)^2/(x^q*x^t) := by
  obtain ⟨J,hJ,hdi'⟩ := di_signed_moduli ht
  obtain ⟨A,hA,h⟩ := weighted_tiles divisor_bound (by positivity : 0 < 3*t/4)
  obtain ⟨B,hB,hcolors⟩ := colors_subpower divisor_bound (by positivity : 0 < t/4)
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [h,hcolors,di_transport_occupied ht hJ,hdi',physical_ranges ht,
    log_window (a := a) ht,eventually_ge_atTop (a.natAbs : ℝ),eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < t/8)).eventually (eventually_ge_atTop 3)]
    with x hmain hcolor htransfer hdi₀ hphys hlog hax hx hpad
  intro n q r H V T w P u hq hqr hf hr hl hlo hv hz hcut hw hp hu
  obtain ⟨ψ,hψ,hψ₁,hspec⟩ := hdi₀ hf hq hqr
  obtain ⟨hraw,hcard,hsmall,hh⟩ := hphys hq hf hr hl hv hz hcut
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hR : 1 ≤ x^r :=
    one_le_rpow hx₁ (by linarith only [(critical_exponents hf hq hqr).1])
  have hN : 1 ≤ x^n := one_le_rpow hx₁ (by linarith only [hq,ht,hf.short])
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨k,hk,hfact⟩ := hcolor _ hX (Nat.floor_le hx₀.le)
  have hcan := hraw.candidates hX hfact
  have hwin : Window (rows V T) H a x (x^n) (x^q) (x^r) (x^t) :=
    hl.window hx₀ hN (by positivity) (by positivity) (one_le_rpow hx₁ ht.le)
      (fun z h => hlog (by positivity) (by positivity) z (hcut z h))
  have hP : P ⊆ diCarrier (x^r) ×ˢ diCarrier (x^r) ×ˢ V := by
    intro p hm
    obtain ⟨hc,hd,hv'⟩ := hp p hm
    exact mem_product.mpr ⟨(diCarrier_central hR hc).1,mem_product.mpr
      ⟨(diCarrier_central hR hd).1,hv'⟩⟩
  have hfull : ∀ p ∈ P, 1 ≤ diMajor ψ p.1 p.2.1 := by
    intro p hm
    exact (diMajor_central hR hψ₁ (hp p hm).1 (hp p hm).2.1).ge
  obtain ⟨hcarr,hstep⟩ := di_padding_cover hx₀ hR hpad
  let u' := fun p => u p / ((x^(t/4):ℝ):ℂ)
  have hu' : ∀ p ∈ P, ‖u' p‖ ≤ 1/(x^q*(x^(r+t/8))^2) :=
    fun p hm => di_padding_coef hx₀ (hu p hm)
  have hreg : ∀ T' : Family, Regular T' V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ →
      rows V T' ⊆ rows V T →
      ‖weighted P u' (innerSum T' H a w)‖ ≤ A*(x^n)^2/(x^q*(x^(3*t/4))^2) := by
    intro T' hT he
    apply hmain (G := diMajor ψ) hX (Nat.floor_le hx₀.le) (di_padding_range hf)
      (di_padded_card hx₀ hcard) ha (Nat.le_floor hax) hT (fun _ h => diCarrier_pos h)
      hh hsmall hz hw (fun c _ d _ => diMajor_bounds hψ c d) hcarr hcarr hP hfull hu'
    exact htransfer hwin hr hlo he (fun _ hb => (hT.row_facts hb).1) hstep hspec
  apply di_restore_norm hx₀
  apply (hcan.bound (fun p hm => (hp p hm).2.2) hreg).trans
  exact mul_le_mul_of_nonneg_right hk (by positivity)

end FactorRow
end MaynardReduction
