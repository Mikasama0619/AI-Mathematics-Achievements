import Conjectures.Goldbach.FctCube7.XSevenPoint
import Conjectures.Goldbach.FctCube7.XSevenEis
import Conjectures.Goldbach.FctCube7.XSevenIntegral
import Conjectures.Goldbach.FctCube7.SeventhSplit
import Conjectures.Goldbach.FctCube7.Transfer

/- Source: Poonen, Schaefer and Stoll, section on the reducible mod seven
representation. The sign of the constant coefficient is chosen as in
the short Frey model with constant coefficient minus twice a. -/

namespace CubeSeven.XSeven

theorem frey_parameter (a b c : ℤ) (hc : c ≠ 0) (he : a ^ 2 + b ^ 3 = c ^ 7)
    (hs : StableSeven ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩) :
    ∃ t : ℚ, t ≠ 0 ∧ 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t := by
  have eq : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ 7 := by exact_mod_cast he
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hΔ : disc (3 * (b : ℚ)) (-2 * (a : ℚ)) = -1728 * (c : ℚ) ^ 7 := by
    unfold disc
    linear_combination -1728 * eq
  have hd : disc (3 * (b : ℚ)) (-2 * (a : ℚ)) ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hn)
  have hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 * disc (3 * (b : ℚ)) (-2 * (a : ℚ)) =
      (-48 * (3 * (b : ℚ))) ^ 3 := by
    rw [hΔ]
    field_simp; ring
  exact stable_parameter ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩ rfl rfl rfl _ hd hj hs

theorem primitive_split (u v d w : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3)
    (huv : u = 162 * w ^ 7 ∨ v = 162 * w ^ 7) :
    ∃ p q : ℤ, IsCoprime p q ∧ p * q * (p - q) = 162 * w ^ 7 := by
  obtain ⟨p, q, hpq, hv⟩ := eisenstein_lift_coprime u v d h h3 hD
  have hv2 : 2 ∣ v := by
    rw [hv]
    rcases (show 2 ∣ p ∨ 2 ∣ q ∨ 2 ∣ p - q by omega) with h2 | h2 | h2
    · exact (h2.mul_right q).mul_right _
    · exact (h2.mul_left p).mul_right _
    · exact h2.mul_left _
  refine ⟨p, q, hpq, hv.symm.trans (huv.resolve_left ?_)⟩
  intro hu
  have hu2 : 2 ∣ u := ⟨81 * w ^ 7, by rw [hu]; ring⟩
  have hprime : Prime (2 : ℤ) := by norm_num; decide
  exact hprime.coprime_iff_not_dvd.mp (h.of_isCoprime_of_dvd_left hu2) hv2

theorem stable_split {a b c : ℤ} (h : FctCubeSeven.Signed a b c)
    (hs : StableSeven ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩) :
    6 ∣ c ∧ FctCubeSeven.SepticSolutions := by
  obtain ⟨ha, hb, hc, _, _, hbc, he⟩ := h
  have ha₀ : a ≠ 0 := by omega
  have hb₀ : b ≠ 0 := by omega
  have hc₀ : c ≠ 0 := by omega
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  obtain ⟨t, ht, hj⟩ := frey_parameter a b c hc₀ he hs
  refine ⟨parameter_six a b c ha₀ hc₀ he t ht hj, ?_⟩
  obtain ⟨u, v, d, w, huv, h3, hD, hw, hsplit⟩ :=
    normalized_parameter a b c ha₀ hb₀ hc₀ hbc' he t ht hj
  obtain ⟨p, q, hpq, hp⟩ := primitive_split u v d w huv h3 hD hsplit
  have hn : p * q * (p - q) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hw)
  exact FctCubeSeven.diagonal_septics hpq hn hp

end CubeSeven.XSeven
