import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketBudget

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem packet_regular {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ((H.card:ℝ)^2*x^n*(x^t)^5 ≤ 16*√(x^r) ∨ 6*n+4*q+7*r+14*t ≤ 4) →
      ‖weighted P u (innerSum T H a w)‖ ≤ C*(x^n)^2/(x^q*(x^t)^2) := by
  obtain ⟨D,hD,hd⟩ := zero_physical ht ha
  obtain ⟨A,hA,h⟩ := packet_phase ht a
  refine ⟨4*√(D+4^7*A),by positivity,?_⟩
  filter_upwards [h,hd,physical_ranges ht,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop 2)]
    with x he hz' hx' hx h₂
  intro n q r H V T w P u hq hqr hf hr hl hv hz hcut hreg hw hp hu hcap
  have hx₀ : 0 < x := by linarith
  have hR := h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (critical_exponents hf hq hqr).1.le)
  have hR' : 0 < x^r := by linarith
  obtain ⟨_,hc,_,_⟩ := hx' hq hf hr hl hv hz hcut
  have hs : P ⊆ smoothBox (x^r) ×ˢ smoothBox (x^r) ×ˢ V := by
    intro p h₀
    obtain ⟨h₁,h₂,h₃⟩ := hp p h₀
    exact mem_product.mpr ⟨central_mem hR' h₁,mem_product.mpr ⟨central_mem hR' h₂,h₃⟩⟩
  apply outer_estimate (by positivity : 0 < D+4^7*A) (by positivity) hR' (by positivity) hs
    (fun c _ d _ => (smoothG_bounds (x^r) c d).1)
    (fun p h₀ => (smoothG_one hR' (hp p h₀).1 (hp p h₀).2.1).ge)
    (box_card hR) (box_card hR) hv hu
  let S := rows V T
  let L := frequencies S H a
  have hcov : ∀ b ∈ S, ∀ p ∈ H ×ˢ H, phase a b p ∈ insert 0 L :=
    fun _ hb _ hh => frequencies_cover hb hh
  have hnz : (0:ℤ) ∉ L := notMem_erase _ _
  rw [hreg.square_grouped (fun _ => box_pos hR') hcov,separate_zero hnz,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (hz' hq hR hf hr hl hv hz hcut hreg (pairWeight_bounded hw))
  apply (he hq hqr hf hr hl hv hz hcut hreg (pairWeight_bounded hw) L hnz).trans
  exact packet_cost (by positivity) (by positivity) hR' (by positivity) hA hc
    (fun _ hb => (hreg.row_facts hb).2.1) (hcap.elim id (packet_exponents hx hc)) L a

theorem packet_weighted {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ((H.card:ℝ)^2*x^n*(x^t)^5 ≤ 16*√(x^r) ∨ 6*n+4*q+7*r+14*t ≤ 4) →
      ‖weighted P u (innerSum T H a w)‖ ≤ C*(x^n)^2/(x^q*x^t) := by
  obtain ⟨A,hA,h⟩ := packet_regular ht ha
  obtain ⟨B,hB,hc⟩ := colors_subpower divisor_bound ht
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [h,hc,physical_ranges ht,eventually_ge_atTop (4:ℝ)] with x he hcol hx' hx
  intro n q r H V T w P u hq hqr hf hr hl hv hz hcut hw hp hu hcap
  have hx₀ : 0 < x := by linarith
  obtain ⟨hraw,_,_,_⟩ := hx' hq hf hr hl hv hz hcut
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨k,hk,hfact⟩ := hcol _ hX (Nat.floor_le hx₀.le)
  obtain ⟨f,hf',hreg⟩ := (hraw.candidates hX hfact).color
  rw [weighted_pieces hf' (fun p h₀ => (hp p h₀).2.2)]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ range (colorCount k (⌊x⌋₊^4)), A*(x^n)^2/(x^q*(x^t)^2))
  · apply sum_le_sum
    intro i _
    have sub : ∀ q, piece T f i q ⊆ T q := fun _ => filter_subset _ _
    have hr' : Reduced (piece T f i) V :=
      ⟨hr.modulus,fun q h₀ p h₁ => hr.positive q h₀ p (sub q h₁),
        fun q h₀ p h₁ => hr.cop q h₀ p (sub q h₁)⟩
    have hl' : LocalRanges (piece T f i) V (x^n) (x^q) :=
      ⟨fun q h₀ p h₁ => hl.bound q h₀ p (sub q h₁)⟩
    exact he hq hqr hf hr' hl' hv hz hcut (hreg i) hw hp hu hcap
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
  exact le_of_eq (by field_simp)

end FactorRow
end MaynardReduction
