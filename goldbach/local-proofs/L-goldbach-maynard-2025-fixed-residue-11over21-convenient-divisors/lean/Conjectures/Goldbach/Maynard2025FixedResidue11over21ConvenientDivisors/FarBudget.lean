import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BalancedPhase

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def farCharge (x n q r t : ℝ) (a : ℤ) (H V : Finset ℤ) (T : Family) :=
  let W := chargeCap x (x^n) (x^r) (x^t)
  let S := rows V T
  x^t*(fullCount x (x^n) (x^q) (x^r) (x^t) V:ℝ) *
    farTotal (frequencies S H a) S x (x^r) W t

theorem full_budget {x n q r t : ℝ} {H V : Finset ℤ}
    (hx : 1 < x) (hf : FouvryRange n q r t)
    (hc : CardRanges H (positives (2*x^n)) (signed (x^n/x^q)) V x (x^n) (x^q) (x^r) (x^t)) :
    (x^t)^3*sizeBound x (x^n) (x^r) * (x^t*(fullCount x (x^n) (x^q) (x^r) (x^t) V:ℝ)) ≤
      7 * 4^7 * (target (x^n) (x^q) (x^r) (x^t))^2 := by
  have hx' : 0 < x := by linarith
  let Y := x^q*(x^r)^2*x^n*x^t/x
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hc' : CardRanges (signed Y) (positives (2*x^n)) (signed (x^n/x^q)) V
      x (x^n) (x^q) (x^r) (x^t) := by
    refine ⟨?_,hc.first,hc.step,hc.modulus⟩
    change ((signed Y).card:ℝ) ≤ 4*Y
    rw [signed_card,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.floor_le hy]
  have hj : 0 ≤ sizeBound x (x^n) (x^r) := by unfold sizeBound; positivity
  have he : (x^t)^14 = x^(14*t) := by
    rw [← Real.rpow_mul_natCast hx'.le]
    push_cast
    ring_nf
  have hb := hf.spectral (J := sizeBound x (x^n) (x^r)) hx le_rfl
  rw [← he] at hb
  have h := (Fouvry_scales hf hx).mass_cost hc' hj hb (by norm_num : (0:ℝ) ≤ 1)
  rw [Real.sqrt_le_iff] at h
  have hh := h.2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_one,one_mul] at hh
  exact hh

theorem phase_budget {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family} {w : Weight},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) → LowerRows T V (x^n) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ → Bounded (rows V T) H w →
      let S := rows V T
      ‖phaseSum S H (frequencies S H a) a w (smoothKernel (x^r))‖^2 ≤
        C*(7*4^7*(target (x^n) (x^q) (x^r) (x^t))^2 + 2*farCharge x n q r t a H V T) := by
  obtain ⟨C,hC,h⟩ := physical_phase ht ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h,physical_ranges ht,eventually_gt_atTop (1:ℝ)] with x he hp hx
  intro n q r H V T w hq hqr hf hr hl hlo hv hz hcut hreg hw S
  obtain ⟨_,hc,_,_⟩ := hp hq hf hr hl hv hz hcut
  apply (he hq hqr hf hr hl hlo hv hz hcut hreg hw).trans
  unfold farCharge
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (full_budget hx hf hc) hC.le]

end FactorRow
end MaynardReduction
