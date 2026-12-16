import Conjectures.Goldbach.FctCube7.PrimarySeven

/- Adapted from Anon16Fermat5p17/BConclusion in Goldbach Proofs at
   6b72fc203463f2dc8101e36f771914fc1f8d9803. This version works in the
   real cubic field of conductor seven, with general paired factors. -/

noncomputable section
namespace CubeSeven.Real

theorem ratio_power {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x ^ 7)
    (he : (7 : R) ∣ x ^ 7 * u - y ^ 7) : ∃ v : R, u = v ^ 7 := by
  obtain ⟨m, hm⟩ := Digits.rational_pow x
  obtain ⟨n, hn⟩ := Digits.rational_pow y
  have hcm : IsCoprime (7 : ℤ) m := by
    apply p7.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 3 ≠ 0)).trans hm))
  obtain ⟨a, b, hb⟩ := hcm
  have hbi : (a : R) * 7 + (b : R) * m = 1 := by exact_mod_cast hb
  obtain ⟨r, hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s, hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t, ht⟩ := he
  apply primary hu
  refine ⟨b * n, a * u + b * (t - r * u + s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u * hbi + b * (ht - u * hr + hs)

theorem pair_power {B C : R} (h : IsCoprime B C) (h7 : (7 : R) ∣ B - C)
    (hlam : ¬lam ∣ B) (hB : ∃ x : R, Associated (x ^ 7) B)
    (hC : ∃ y : R, Associated (y ^ 7) C) :
    ∃ x y : R, IsCoprime x y ∧ Associated (B - C) (x ^ 7 + y ^ 7) := by
  obtain ⟨x, ε, hx⟩ := hB
  obtain ⟨y, η, hy⟩ := hC
  have hx0 : ¬lam ∣ x ^ 7 := by
    intro hd
    exact hlam (hx ▸ hd.mul_right (ε : R))
  let u := (ε : R) * (↑η⁻¹ : R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hx' : x ^ 7 * u = B * (↑η⁻¹ : R) := by rw [← hx, mul_assoc]
  have hy' : y ^ 7 = C * (↑η⁻¹ : R) := by rw [← hy, mul_assoc, η.mul_inv, mul_one]
  have he : x ^ 7 * u - y ^ 7 = (B - C) * (↑η⁻¹ : R) := by rw [hx', hy', sub_mul]
  obtain ⟨v, hv⟩ := ratio_power (x := x) (y := y) hu hx0 (by rw [he]; exact h7.mul_right _)
  refine ⟨x * v, -y, ?_, ?_⟩
  · have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr h
    rw [← hx', ← hy', hv, ← mul_pow] at h'
    exact ((h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 7 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 7 ≠ 0))).neg_right
  · refine ⟨η⁻¹, ?_⟩
    rw [← he, mul_pow, ← hv]
    ring

theorem split_next {Bi Bj e w : R} (hw : IsUnit w) (he : Bi - Bj = e * w)
    (hm : (7 : R) ∣ e) (hc : IsCoprime Bi Bj) (hlam : ¬lam ∣ Bi)
    (hi : ∃ x : R, Associated (x ^ 7) Bi) (hj : ∃ y : R, Associated (y ^ 7) Bj) :
    ∃ a b : R, IsCoprime a b ∧ Associated e (a ^ 7 + b ^ 7) := by
  have h7 : (7 : R) ∣ Bi - Bj := by rw [he]; exact hm.mul_right _
  obtain ⟨a, b, hcop, hp⟩ := pair_power hc h7 hlam hi hj
  have hu : Associated e (Bi - Bj) := ⟨hw.unit, by rw [hw.unit_spec, he]⟩
  exact ⟨a, b, hcop, hu.trans hp⟩

end CubeSeven.Real
end
