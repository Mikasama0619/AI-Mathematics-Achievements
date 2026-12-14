import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BandCut
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarBudget

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def LongPeak (x n q r t : ℝ) : Prop :=
  ∃ i : Block, freeLength x q r t < 4*scale i.2.1 ∧
    scale i.2.1 ≤ 8*(x^r)^2*(x^n)^4*x^t/x ∧
    (x^n)^2 ≤ 2*scale i.2.2.1 ∧ scale i.2.2.1 ≤ (2*x^n)^2 ∧
    (x^n)^2 ≤ 2*scale i.2.2.2 ∧ scale i.2.2.2 ≤ (2*x^n)^2 ∧
    (x^t)^2*sizeBound x (x^n) (x^r) <
      adjustedFar i (x^r) (x^(t/32)) (chargeCap x (x^n) (x^r) (x^t)) (proximity x t)

theorem high_mass {t : ℝ} (ht : 0 < t) (a : ℤ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → ¬ LongPeak x n q r t →
      let W := chargeCap x (x^n) (x^r) (x^t)
      let S := rows V T
      let L := highPart (frequencies S H a) (freeLength x q r t)
      mass L S (lowerWeight W (smoothKernel (x^r))) ≤
        3*((x^t)^3*sizeBound x (x^n) (x^r)) := by
  obtain ⟨C,hC,h⟩ := critical_adjusted ht
  filter_upwards [h,physical_ranges ht,log_window (a := a) ht,tile_slack ht,
    eventually_room C ht,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (a.natAbs:ℝ)]
    with x hcrit hp hlog hnum hroom hx hax
  intro n q r H V T hq hqr hf hr hl hlo hv hz hcut hreg hnone W S L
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
    have hc' := tile_count (S := S) (L := L) (fun l h => hreg.freq_height hX (Nat.le_floor hax) hh l (mem_sdiff.mp h).1)
      (fun b hb => (hreg.row_facts hb).2.2.enlarge hY) hnz
    apply le_trans _ (hnum _ hnz hy)
    exact_mod_cast hc'
  rw [mass_tiles]
  apply le_trans (b := ∑ _i ∈ (support L S).image indexOf,
    3*((x^t)^2*sizeBound x (x^n) (x^r)))
  · apply sum_le_sum
    intro i hi
    obtain ⟨hfull,hlarge⟩ := high_focus (L := frequencies S H a) (J := freeLength x q r t)
      (S := S) (notMem_erase _ _) hi
    obtain ⟨hL,hS,hS',hT,hT'⟩ := occupied_focus hwin hr hlo hfull
    apply (lower_tile (S := S) (L := L)
      (fun hm => (notMem_erase _ _) (mem_sdiff.mp hm).1) (fun _ hb => (hreg.row_facts hb).1) i _ hW).trans
    apply (hcrit hf hq hqr hL hS hS' hT hT').trans
    have hfar : adjustedFar i (x^r) (x^(t/32)) W (proximity x t) ≤
        (x^t)^2*sizeBound x (x^n) (x^r) :=
      le_of_not_gt (fun h => hnone ⟨i,hlarge,hL,hS,hS',hT,hT',h⟩)
    have hspec : tileCost (x^r) (x^r) i ≤ 4096*x^t*sizeBound x (x^n) (x^r) :=
      hwin.spectral (fun _ hb => (hreg.row_facts hb).1.good) hfull hR.le hR.le
        (by linarith) (by linarith)
    have htop := mul_le_mul_of_nonneg_left hspec (by positivity : 0 ≤ C*x^(t/2))
    linarith only [htop,hfar,mul_le_mul_of_nonneg_right hroom
      (by positivity : 0 ≤ x^t*sizeBound x (x^n) (x^r))]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  exact le_of_eq (by ring)

end FactorRow
end MaynardReduction
