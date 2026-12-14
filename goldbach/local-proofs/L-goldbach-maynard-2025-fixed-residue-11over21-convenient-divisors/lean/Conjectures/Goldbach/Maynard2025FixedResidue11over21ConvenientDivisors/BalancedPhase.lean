import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BalancedCost

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def farTotal (L : Finset ℤ) (S : Finset FactorRow) (x R W t : ℝ) :=
  ∑ i ∈ (support L S).image indexOf, adjustedFar i R (x^(t/32)) W (proximity x t)

theorem lower_total {t : ℝ} (ht : 0 < t) (a : ℤ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ →
      let W := chargeCap x (x^n) (x^r) (x^t)
      let S := rows V T
      let L := frequencies S H a
      mass L S (lowerWeight W (smoothKernel (x^r))) ≤
        (x^t)^3*sizeBound x (x^n) (x^r) + 2*farTotal L S x (x^r) W t := by
  obtain ⟨C,hC,h⟩ := critical_adjusted ht
  filter_upwards [h,physical_ranges ht,log_window (a := a) ht,tile_slack ht,
    eventually_room C ht,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (a.natAbs:ℝ)]
    with x hcrit hp hlog hnum hroom hx hax
  intro n q r H V T hq hqr hf hr hl hlo hv hz hcut hreg W S L
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hn : 0 ≤ n := by linarith [hf.short]
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hR : 0 < x^r := by positivity
  have hsize : 0 ≤ sizeBound x (x^n) (x^r) := by unfold sizeBound; positivity
  obtain ⟨_,_,_,hh⟩ := hp hq hf hr hl hv hz hcut
  have hwin : Window S H a x (x^n) (x^q) (x^r) (x^t) :=
    hl.window hx₀ (one_le_rpow hx₁ hn) (by positivity) hR (one_le_rpow hx₁ ht.le)
      (fun z hm => hlog (by positivity) (by positivity) z (hcut z hm))
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hY : ⌊x⌋₊ ≤ ⌊x⌋₊^6 := Nat.le_self_pow (by decide) _
  have hy : ((⌊x⌋₊^6:ℕ):ℝ) ≤ x^6 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hx₀.le) _
  have hnz : 1 ≤ ⌊x⌋₊^6 := by omega
  have hc : (((support L S).image indexOf).card:ℝ) ≤ x^t := by
    have hc' := tile_count (S := S) (L := L) (hreg.freq_height hX (Nat.le_floor hax) hh)
      (fun b hb => (hreg.row_facts hb).2.2.enlarge hY) hnz
    apply le_trans _ (hnum _ hnz hy)
    exact_mod_cast hc'
  rw [mass_tiles,farTotal]
  apply le_trans (b := ∑ i ∈ (support L S).image indexOf,
    ((x^t)^2*sizeBound x (x^n) (x^r) + 2*adjustedFar i (x^r) (x^(t/32)) W (proximity x t)))
  · apply sum_le_sum
    intro i hi
    obtain ⟨hL,hS,hS',hT,hT'⟩ := occupied_focus hwin hr hlo hi
    apply (lower_tile (S := S) (L := L) (notMem_erase _ _) (fun _ hb => (hreg.row_facts hb).1) i _ hW).trans
    apply (hcrit hf hq hqr hL hS hS' hT hT').trans
    apply add_le_add_left
    have hspec : tileCost (x^r) (x^r) i ≤ 4096*x^t*sizeBound x (x^n) (x^r) :=
      hwin.spectral (fun _ hb => (hreg.row_facts hb).1.good) hi hR.le hR.le
        (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left hspec (by positivity : 0 ≤ C*x^(t/2))).trans
    linarith only [mul_le_mul_of_nonneg_right hroom
      (by positivity : 0 ≤ x^t*sizeBound x (x^n) (x^r))]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  exact le_of_eq (by ring)


theorem physical_phase {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      let W := chargeCap x (x^n) (x^r) (x^t)
      let S := rows V T
      let L := frequencies S H a
      ‖phaseSum S H L a w (smoothKernel (x^r))‖^2 ≤
        (C*x^t*(fullCount x (x^n) (x^q) (x^r) (x^t) V:ℝ)) *
          ((x^t)^3*sizeBound x (x^n) (x^r) + 2*farTotal L S x (x^r) W t) := by
  obtain ⟨C,hC,h⟩ := physical_charge ht ha
  refine ⟨C,hC,?_⟩
  filter_upwards [lower_total ht a,h,eventually_gt_atTop (0:ℝ)] with x hlo hhi hx
  intro n q r H V T w hq hqr hf hr hl hlo' hv hz hcut hreg hw W S L
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have h₁ := hhi (L := L) hq hf hr hl hv hz hcut hreg hw
  have h₂ := hlo hq hqr hf hr hl hlo' hv hz hcut hreg
  apply (weighted_phase_square hW L H a S w (smoothKernel (x^r))).trans
  rw [← rescaled_mass hW]
  exact mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end FactorRow
end MaynardReduction
