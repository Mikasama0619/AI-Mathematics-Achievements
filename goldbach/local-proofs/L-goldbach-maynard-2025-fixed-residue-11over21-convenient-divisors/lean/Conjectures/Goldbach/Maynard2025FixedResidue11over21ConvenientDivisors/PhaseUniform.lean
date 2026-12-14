import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseDensity

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem density_uniform {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r : ℝ} {H V : Finset ℤ} {T : Family},
      0 ≤ q → FouvryRange n q r t → Reduced T V →
      LocalRanges T V (x^n) (x^q) →
      (V.card:ℝ) ≤ 4*x^q → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      Regular T V (positives (2*x^n)) (signed (x^n/x^q)) ⌊x⌋₊ →
      ∀ L : Finset ℤ, ((phasePoints L H a (rows V T)).card:ℝ) ≤
        C*L.card*H.card*(x^n)^2*x^t := by
  obtain ⟨C,hC,h⟩ := uniform_divisors divisor_bound (by positivity : 0 < t/2)
  refine ⟨192*C,by positivity,?_⟩
  filter_upwards [physical_ranges ht,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (a.natAbs:ℝ)] with x hp hx hax
  intro n q r H V T hq hf hr hl hv hz hcut hreg L
  obtain ⟨_,hc,_,hh⟩ := hp hq hf hr hl hv hz hcut
  have hx' : 0 < x := by linarith
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h₂ : 2 ≤ ⌊x⌋₊^2 := hX.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨D,hD,hd,hv'⟩ := h _ h₂
  have h₁ := phase_density (L := L) hX ha (Nat.le_floor hax)
    (fun b hb => (hreg.row_facts (b := b) hb).1.good)
    (fun b hb => (hreg.row_facts hb).2.1) (fun b hb => (hreg.row_facts hb).2.2)
    hz hh (hreg.freq_height hX (Nat.le_floor hax) hh) hd
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₁
  push_cast at h₃
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hv₁ : (D:ℝ)^2 ≤ C*x^t := by
    apply (pow_le_pow_right₀ hd' (show 2 ≤ 5 by decide)).trans
    apply hv'.trans
    rw [Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply (Real.rpow_le_rpow (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le hx'.le) 2)
      (by positivity : 0 ≤ t/2)).trans
    rw [← Real.rpow_natCast x 2,← Real.rpow_mul hx'.le]
    push_cast
    rw [show 2*(t/2) = t by ring]
  apply (h₃.trans (density_cost (by positivity) (one_le_rpow (by linarith : 1 ≤ x) hq)
    hd' hc L)).trans
  linarith only [mul_le_mul_of_nonneg_left hv₁
    (by positivity : 0 ≤ (L.card:ℝ)*H.card*(x^n)^2)]

theorem sparse_cost {N Q R B A C J F : ℝ} (hn : 0 < N) (hq : 0 < Q)
    (hr : 0 < R) (hb : 0 < B) (ha : 0 < A) (hc : 0 < C)
    (hs : J*F*Q*B^6 ≤ N*√R) :
    C*J*F*N^2*B*(A*B*(R*√R*N)) ≤ A*C*target N Q R B := by
  have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg R)
  rw [mul_assoc N,← sq,Real.sq_sqrt hr.le] at h
  unfold target
  field_simp
  linarith only [h]

end FactorRow
end MaynardReduction
