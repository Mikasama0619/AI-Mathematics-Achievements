import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FarBudget

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem zero_physical {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 2 ≤ x^r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      ‖phaseSum (rows V T) H {0} a w (smoothKernel (x^r))‖ ≤
        C*target (x^n) (x^q) (x^r) (x^t) := by
  obtain ⟨C,hC,h⟩ := zero_subpower divisor_bound ht
  refine ⟨4^5*C,by positivity,?_⟩
  filter_upwards [physical_ranges ht,eventually_ge_atTop (4:ℝ)] with x hp hx
  intro n q r H V T w hq hR hf hr hl hv hz hcut hreg hw
  obtain ⟨_,hc,_,hh⟩ := hp hq hf hr hl hv hz hcut
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hx' : 0 < x := by linarith
  have he := h hX (S := rows V T) (fun _ hb => (hreg.row_facts hb).1.good)
    (fun _ hb => (st_cop (hreg.row_facts hb).1.cop).2)
    (fun _ hb => (hreg.row_facts hb).2.1) (fun _ hb => (hreg.row_facts hb).2.2) hh hz
  have hk : ∀ b ∈ rows V T, ‖smoothKernel (x^r) 0 b.st‖ ≤ 4*(x^r)^2 :=
    fun b _ => (kernel_size hR 0 b.st).trans (le_of_eq (by ring))
  apply (phase_zero hw ha hk).trans
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*(x^r)^2)).trans
  apply le_trans _ ((Fouvry_scales hf (by linarith : 1 < x)).trivial_cost hc hC.le)
  have hp' := Real.rpow_le_rpow (by positivity) (Nat.floor_le hx'.le) ht.le
  gcongr

theorem far_square {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      ‖squareSum T V H (smoothBox (x^r)) (smoothBox (x^r)) a w
        (fun c d => smoothG (x^r) c d)‖^2 ≤
        B*(target (x^n) (x^q) (x^r) (x^t))^2 + C*farCharge x n q r t a H V T := by
  obtain ⟨D,hD,hd⟩ := zero_physical ht ha
  obtain ⟨A,hA,h⟩ := phase_budget ht ha
  refine ⟨2*D^2+2*A*(7*4^7),4*A,by positivity,by positivity,?_⟩
  filter_upwards [h,hd,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x he hz' hx h₂
  intro n q r H V T w hq hqr hf hr hl hlo hv hz hcut hreg hw
  have hR := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (critical_exponents hf hq hqr).1.le)
  have hR' : 0 < x^r := by linarith
  let S := rows V T
  let L := frequencies S H a
  have hcov : ∀ b ∈ S, ∀ p ∈ H ×ˢ H, phase a b p ∈ insert 0 L :=
    fun _ hb _ hp => frequencies_cover hb hp
  rw [hreg.square_grouped (fun _ => box_pos hR') hcov,separate_zero (show (0:ℤ) ∉ L from notMem_erase _ _)]
  have h₁ := hz' hq hR hf hr hl hv hz hcut hreg (pairWeight_bounded hw)
  have h₂' := he hq hqr hf hr hl hlo hv hz hcut hreg (pairWeight_bounded hw)
  let z := phaseSum S H {0} a (pairWeight w) (smoothKernel (x^r))
  let y := phaseSum S H L a (pairWeight w) (smoothKernel (x^r))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z y) 2).trans
  have h₁' : ‖z‖^2 ≤ (D*target (x^n) (x^q) (x^r) (x^t))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  change ‖y‖^2 ≤ _ at h₂'
  linarith only [h₁',h₂',sq_nonneg (‖z‖-‖y‖)]

end FactorRow
end MaynardReduction
