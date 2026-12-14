import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PowerPieces

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem family_piece {T : Family} {V : Finset ℤ} {N Q : ℝ}
    (hr : Reduced T V) (hl : LocalRanges T V N Q) (hlo : LowerRows T V N)
    (f : Coloring) (i : ℕ) :
    Reduced (piece T f i) V ∧ LocalRanges (piece T f i) V N Q ∧ LowerRows (piece T f i) V N := by
  have hs : ∀ q, piece T f i q ⊆ T q := fun _ => filter_subset _ _
  exact ⟨⟨hr.modulus,fun q hq p hp => hr.positive q hq p (hs q hp),
    fun q hq p hp => hr.cop q hq p (hs q hp)⟩,
    ⟨fun q hq p hp => hl.bound q hq p (hs q hp)⟩,fun q hq p hp => hlo q hq p (hs q hp)⟩

theorem far_colors {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : InputWeight}
      {P : Finset Triple} {u : Coef},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ i j k : ℤ, ∀ h ∈ H, ‖w i j k h‖ ≤ 1) →
      (∀ p ∈ P, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ V) →
      (∀ p ∈ P, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) →
      ∃ (J : ℕ) (f : Coloring), (J:ℝ) ≤ A*x^(t/2) ∧
        (∀ q ∈ V, ∀ p ∈ T q, f q p < J) ∧
        (∀ i, Regular (piece T f i) V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊) ∧
        ‖weighted P u (innerSum T H a w)‖^4 ≤
          (J:ℝ)^3*(16/(x^q*(x^r)^2))^2 *
            ((J:ℝ)*(B*(target (x^n) (x^q) (x^r) (x^t))^2) +
              C*∑ i ∈ range J, farCharge x n q r t a H V (piece T f i)) := by
  obtain ⟨A,hA,ha'⟩ := colors_subpower divisor_bound (by positivity : 0 < t/2)
  obtain ⟨B,C,hB,hC,h⟩ := far_outer ht ha
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  filter_upwards [h,ha',physical_ranges ht,eventually_ge_atTop (4:ℝ)] with x he hc hp' hx
  intro n q r H V T w P u hq hqr hf hr hl hlo hv hz hcut hw hp hu
  obtain ⟨hraw,_,_,_⟩ := hp' hq hf hr hl hv hz hcut
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨k,hk,hfact⟩ := hc _ hX (Nat.floor_le (by linarith))
  obtain ⟨f,hf',hreg⟩ := (hraw.candidates hX hfact).color
  refine ⟨_,f,hk,hf',hreg,?_⟩
  apply pieces_fourth (g := farCharge x n q r t a H V) hf' (fun p h => (hp p h).2.2)
  intro i _
  obtain ⟨h₁,h₂,h₃⟩ := family_piece hr hl hlo f i
  exact he hq hqr hf h₁ h₂ h₃ hv hz hcut (hreg i) hw hp hu

end FactorRow
end MaynardReduction
