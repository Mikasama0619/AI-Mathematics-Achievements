import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Fouvry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MaynardReduction
open Real

/-- The corrected squared factor in Lemma 15.1. -/
noncomputable def spectralSize (C D R S L : ℝ) :=
  C*S*(R*S+L)*(C+D*R) + C^2*D*S*√((R*S+L)*R) + D^2*L*R

/-- Here z bounds the square root of the normalized frequency length. -/
theorem spectral_size_le {c d r s l R N z : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hc' : c ≤ R) (hd' : d ≤ R) (hr' : r ≤ N^2) (hs' : s ≤ N^2)
    (hl' : l ≤ N^4*z^2) (hn : 1 ≤ N) (hz : 0 ≤ z) :
    spectralSize c d r s l ≤
      2*R^2*N^8 + 3*R^2*N^8*z^2 + R^3*N^5 + R^3*N^5*z := by
  have hR := hc.trans hc'
  have hN : 0 ≤ N := by linarith
  have h1 : r*s+l ≤ N^4*(1+z^2) := by
    apply (add_le_add (mul_le_mul hr' hs' hs (by positivity)) hl').trans
    exact le_of_eq (by ring)
  have h2 : c+d*r ≤ 2*R*N^2 := by
    have h : R ≤ R*N^2 := le_mul_of_one_le_right hR (one_le_pow₀ hn)
    apply (add_le_add (hc'.trans h) (mul_le_mul hd' hr' hr hR)).trans
    exact le_of_eq (by ring)
  have h3 : √((r*s+l)*r) ≤ N^3*(1+z) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    apply (mul_le_mul h1 hr' hr (by positivity)).trans
    have hh : 1+z^2 ≤ (1+z)^2 := by nlinarith
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (pow_nonneg hN 4)) (pow_nonneg hN 2)).trans
    exact le_of_eq (by ring)
  unfold spectralSize
  calc
    _ ≤ R*N^2*(N^4*(1+z^2))*(2*R*N^2) +
          R^2*R*N^2*(N^3*(1+z)) + R^2*(N^4*z^2)*N^2 := by
      exact add_le_add (add_le_add
        (mul_le_mul (mul_le_mul (mul_le_mul hc' hs' hs hR) h1 (by positivity)
          (by positivity)) h2 (by positivity) (by positivity))
        (mul_le_mul (by gcongr) h3 (by positivity) (by positivity))) (by gcongr)
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (show 6 ≤ 8 by decide))
        (show 0 ≤ R^2*z^2 by positivity)
      linarith only [ht]

theorem spectral_size_x {c d r s l R N x : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hc' : c ≤ R) (hd' : d ≤ R) (hr' : r ≤ N^2) (hs' : s ≤ N^2)
    (hl' : l ≤ R^2*N^4/x) (hn : 1 ≤ N) (hx : 0 < x) :
    spectralSize c d r s l ≤
      2*R^2*N^8 + 3*R^4*N^8/x + R^3*N^5 + R^4*N^5/√x := by
  have hR := hc.trans hc'
  have he : (R/√x)^2 = R^2/x := by rw [div_pow,Real.sq_sqrt hx.le]
  have ht : l ≤ N^4*(R/√x)^2 := by
    rw [he]
    exact hl'.trans (le_of_eq (by ring))
  apply (spectral_size_le hc hd hr hs hl hc' hd' hr' hs' ht hn (by positivity)).trans
  rw [he]
  exact le_of_eq (by ring)

/-- Simultaneous comparison of the four terms of (15.8) with the squared target. -/
theorem spectral_budget {J R N Q x E : ℝ}
    (hx : 0 < x) (hn : 0 ≤ N) (hq : 0 ≤ Q) (he : 0 ≤ E)
    (hj : J ≤ 2*R^2*N^8 + 3*R^4*N^8/x + R^3*N^5 + R^4*N^5/√x)
    (h1 : N^6*Q^3*R^2*E ≤ x^2) (h2 : N^6*Q^3*R^4*E ≤ x^3)
    (h3 : N^3*Q^3*R^3*E ≤ x^2) (h4 : N^3*Q^3*R^4*E ≤ x^2*√x) :
    J*Q^3*E ≤ 7*x^2*N^2 := by
  have hb : N^6*Q^3*R^4*E/x ≤ x^2 := (div_le_iff₀ hx).mpr
    (h2.trans (le_of_eq (by ring)))
  have hd : N^3*Q^3*R^4*E/√x ≤ x^2 := (div_le_iff₀ (by positivity)).mpr h4
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj
    (pow_nonneg hq 3)) he
  apply h.trans
  have ht := mul_le_mul_of_nonneg_right
    (show 2*(N^6*Q^3*R^2*E)+3*(N^6*Q^3*R^4*E/x)+N^3*Q^3*R^3*E+
      N^3*Q^3*R^4*E/√x ≤ 7*x^2 by linarith only [h1,hb,h3,hd]) (pow_nonneg hn 2)
  exact le_trans (le_of_eq (by ring)) ht

theorem FouvryRange.spectral {n q r t x J : ℝ} (h : FouvryRange n q r t)
    (hx : 1 < x)
    (hj : J ≤ 2*(x^r)^2*(x^n)^8 + 3*(x^r)^4*(x^n)^8/x +
      (x^r)^3*(x^n)^5 + (x^r)^4*(x^n)^5/√x) :
    J*(x^q)^3*x^(14*t) ≤ 7*x^2*(x^n)^2 := by
  have hx' : 0 < x := by linarith
  apply spectral_budget hx' (by positivity) (by positivity) (by positivity) hj
  all_goals
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_add hx',
      ← Real.rpow_add hx',← Real.rpow_natCast]
    try rw [Real.sqrt_eq_rpow,← Real.rpow_add hx']
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith only [h.a,h.b,h.c,h.d]

end MaynardReduction
