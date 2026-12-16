import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Source: Poonen, Schaefer and Stoll, the reducible case of the equation
of signature (2,3,7). We derive the X₀(7) function directly from the
three conjugate x coordinates. No modular parametrization is assumed. -/

namespace CubeSeven.XSeven

variable {K : Type*} [Field K]

def chord (a b r s w : K) : K :=
  2 * (r ^ 3 + a * r + b + (s ^ 3 + a * s + b)) - (3 * r + 2 * s + w) * (r - s) ^ 2

def disc (a b : K) : K := -16 * (4 * a ^ 3 + 27 * b ^ 2)

def parameter (r s w : K) : K :=
  (s - r) / (w - r) + (w - s) / (r - s) + (r - w) / (s - w) - 8

private def denom (d : K) := d * (d - 1)
private def numer (d : K) := d ^ 3 - 8 * d ^ 2 + 5 * d + 1
private def shift (d : K) := d ^ 4 - 6 * d ^ 3 + 3 * d ^ 2 + 2 * d + 1
private def quart (d : K) := (d ^ 2 - d + 1) *
  (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2 + 5 * d + 1)
private def sext (d : K) := d ^ 12 - 18 * d ^ 11 + 117 * d ^ 10 - 354 * d ^ 9 +
  570 * d ^ 8 - 486 * d ^ 7 + 273 * d ^ 6 - 222 * d ^ 5 + 174 * d ^ 4 -
  46 * d ^ 3 - 15 * d ^ 2 + 6 * d + 1

set_option maxHeartbeats 8000000 in
private theorem calc_coeff (a b r d : K)
    (h : chord a b r (r + d) (r + 1) = 0)
    (i : chord a b (r + d) (r + 1) r = 0)
    (k : chord a b (r + 1) r (r + d) = 0) :
    -48 * a * denom d ^ 2 = quart d ∧ 864 * b * denom d ^ 3 = sext d := by
  unfold chord at h i k
  have hr : 12 * denom d * r = shift d := by
    unfold denom shift
    linear_combination k + (d - 1) * i - d * h
  constructor
  · unfold quart
    unfold denom shift at hr
    unfold denom
    linear_combination -24 * (d * (d - 1)) ^ 2 * (i - h) +
      (12 * (d * (d - 1)) * r + (d ^ 4 - 6 * d ^ 3 + 3 * d ^ 2 + 2 * d + 1) +
        24 * d * (d * (d - 1))) * hr
  · let C := denom d
    let L := 12 * C * r
    let R := shift d
    have hR : L = R := hr
    have hE : 864 * b * C ^ 3 = R ^ 3 + 36 * d * C * R ^ 2 +
        36 * C ^ 2 * (-d ^ 3 + 11 * d ^ 2 + d) * R +
        216 * C ^ 3 * (-d ^ 4 + 5 * d ^ 3 + 2 * d ^ 2) := by
      dsimp only [L] at hR
      linear_combination 216 * C ^ 3 * (h - (2 * r + d) * (i - h)) +
        ((12 * C * r) ^ 2 + (12 * C * r) * R + R ^ 2 + 36 * d * C * (12 * C * r + R) +
          36 * C ^ 2 * (-d ^ 3 + 11 * d ^ 2 + d)) * hR
    refine hE.trans ?_
    dsimp only [R, C, shift, denom, sext]
    ring

set_option maxHeartbeats 8000000 in
private theorem calc_disc [CharZero K] (a b d : K) (hc : denom d ≠ 0)
    (ha : -48 * a * denom d ^ 2 = quart d) (hb : 864 * b * denom d ^ 3 = sext d) :
    disc a b = denom d * numer d := by
  have h : quart d ^ 3 - sext d ^ 2 = 1728 * denom d ^ 7 * numer d := by
    unfold quart sext denom numer
    ring
  rw [← ha, ← hb] at h
  apply mul_left_cancel₀ (show (1728 : K) * denom d ^ 6 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
  unfold disc
  linear_combination h

set_option maxHeartbeats 8000000 in
private theorem calc_j [CharZero K] (a b j d : K)
    (hc : denom d ≠ 0) (hΔ : disc a b ≠ 0) (hj : j * disc a b = (-48 * a) ^ 3)
    (ha : -48 * a * denom d ^ 2 = quart d) (hb : 864 * b * denom d ^ 3 = sext d) :
    let t := numer d / denom d
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  dsimp only
  rw [calc_disc a b d hc ha hb] at hΔ hj
  have hn := right_ne_zero_of_mul hΔ
  refine ⟨div_ne_zero hn hc, ?_⟩
  have he : j * numer d * denom d ^ 7 = quart d ^ 3 := by
    rw [← ha]
    linear_combination denom d ^ 6 * hj
  have he' : quart d ^ 3 =
      (numer d ^ 2 + 13 * numer d * denom d + 49 * denom d ^ 2) *
      (numer d ^ 2 + 5 * numer d * denom d + denom d ^ 2) ^ 3 := by
    unfold numer denom quart
    ring
  rw [he'] at he
  field_simp
  linear_combination he

set_option maxHeartbeats 8000000 in
private theorem chord_scale (a b r s w v : K) (hv : v ≠ 0) (h : chord a b r s w = 0) :
    chord (a / v ^ 2) (b / v ^ 3) (r / v) (s / v) (w / v) = 0 := by
  unfold chord at h ⊢
  field_simp
  linear_combination h

set_option maxHeartbeats 8000000 in
theorem chord_parameter [CharZero K] (a b j r s w : K) (hr : r ≠ s) (hs : s ≠ w) (hw : w ≠ r)
    (h : chord a b r s w = 0) (i : chord a b s w r = 0) (k : chord a b w r s = 0)
    (hΔ : disc a b ≠ 0) (hj : j * disc a b = (-48 * a) ^ 3) :
    let t := parameter r s w
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  let v := w - r
  let d := (s - r) / v
  have hv : v ≠ 0 := sub_ne_zero.mpr hw
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hr.symm) hv
  have hd1 : d - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have e := (div_eq_iff hv).mp he
    rw [one_mul] at e
    apply hs
    change s - r = w - r at e
    linear_combination e
  have hds : s / v = r / v + d := by dsimp only [d]; rw [← add_div]; ring
  have hdw : w / v = r / v + 1 := by
    field_simp
    dsimp only [v]
    ring
  have h0 := chord_scale a b r s w v hv h
  have h1 := chord_scale a b s w r v hv i
  have h2 := chord_scale a b w r s v hv k
  rw [hds, hdw] at h0 h1 h2
  obtain ⟨ha, hb⟩ := calc_coeff _ _ _ _ h0 h1 h2
  have hscale : disc (a / v ^ 2) (b / v ^ 3) = disc a b / v ^ 6 := by
    unfold disc
    field_simp
  have hΔ' : disc (a / v ^ 2) (b / v ^ 3) ≠ 0 := by
    rw [hscale]
    exact div_ne_zero hΔ (pow_ne_zero 6 hv)
  have hj' : j * disc (a / v ^ 2) (b / v ^ 3) = (-48 * (a / v ^ 2)) ^ 3 := by
    rw [hscale, ← mul_div_assoc, hj]
    field_simp
  have ht : parameter r s w = numer d / denom d := by
    have he : parameter r s w = d + (d - 1) / d + 1 / (1 - d) - 8 := by
      unfold parameter
      have e₁ : (w - s) / (r - s) = (d - 1) / d := by
        rw [eq_div_iff hd]
        dsimp only [d, v]
        have hr' := sub_ne_zero.mpr hr
        have hw' := sub_ne_zero.mpr hw
        field_simp
        ring
      have e₂ : (r - w) / (s - w) = 1 / (1 - d) := by
        rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd1)))]
        dsimp only [d, v]
        have hs' := sub_ne_zero.mpr hs
        have hw' := sub_ne_zero.mpr hw
        field_simp
        ring
      rw [e₁, e₂]
    rw [he]
    have hn : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd1))
    unfold numer denom
    field_simp
    ring
  dsimp only
  rw [ht]
  exact calc_j _ _ _ _ (mul_ne_zero hd hd1) hΔ' hj' ha hb

end CubeSeven.XSeven
