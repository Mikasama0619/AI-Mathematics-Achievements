import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- The second diagonal septic in the reduction of X₀(7), compare Poonen,
   Schaefer, Stoll, Corollary 10.1. Instead of assuming a list of rational
   points, split the norm in a pure septic field and remove the factor at 3. -/

namespace FctCubeSeven.Septic631

private theorem local_conditions {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) :
    (¬2 ∣ z) ∧ (¬7 ∣ z) ∧ 3 ∣ x - y ∧ IsCoprime (3 : ℤ) y := by
  have h2 : ¬2 ∣ z := by
    intro hz
    have hp : Prime (2 : ℤ) := by norm_num; decide
    have hx : 2 ∣ x ^ 7 := by
      have h7 := dvd_pow hz (by decide : 7 ≠ 0)
      omega
    exact hp.not_isUnit (hxz.isUnit_of_dvd' (hp.dvd_of_dvd_pow hx) hz)
  have h7 : ¬7 ∣ z := by
    intro hz
    have cop : IsCoprime y ((7 : ℤ) ^ 2) :=
      (hyz.of_isCoprime_of_dvd_right hz).pow_right
    obtain ⟨r, s, hrs⟩ := cop
    have hmod : ∀ a : ZMod 49, a ^ 7 + 2 ≠ 0 := by decide
    have hri : (r : ZMod 49) * y = 1 := by
      have hr : (49 : ℤ) ∣ r * y - 1 := ⟨-s, by linear_combination hrs⟩
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr hr
      push_cast at h
      exact sub_eq_zero.mp h
    have hzz : (z : ZMod 49) ^ 7 = 0 := by
      have hd : (49 : ℤ) ∣ z ^ 7 := by
        obtain ⟨k, hk⟩ := hz
        exact ⟨7 ^ 5 * k ^ 7, by rw [hk]; ring⟩
      simpa only [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr hd
    have eq := congrArg (Int.castRingHom (ZMod 49)) he
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at eq
    rw [hzz, mul_zero, add_zero] at eq
    apply hmod ((r : ZMod 49) * x)
    rw [mul_pow]
    have hi := congrArg (fun t : ZMod 49 => t ^ 7) hri
    simp only [mul_pow, one_pow] at hi
    linear_combination (r : ZMod 49) ^ 7 * eq - 2 * hi
  have h3 : 3 ∣ x - y := by
    have e := congrArg (Int.castRingHom (ZMod 3)) he
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at e
    have hfin : ∀ a b c : ZMod 3, a ^ 7 + 2 * b ^ 7 + 81 * c ^ 7 = 0 → a - b = 0 := by
      decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub]
    exact hfin _ _ _ e
  refine ⟨h2, h7, h3, ?_⟩
  have hp : Prime (3 : ℤ) := by norm_num; decide
  apply hp.coprime_iff_not_dvd.mpr
  intro hy
  exact hp.not_isUnit (hxy.isUnit_of_dvd' (by omega) hy)

variable {R : Type*} [CommRing R]

private def cofac (x t : R) : R :=
  x ^ 6 - x ^ 5 * t + x ^ 4 * t ^ 2 - x ^ 3 * t ^ 3 +
    x ^ 2 * t ^ 4 - x * t ^ 5 + t ^ 6

private theorem factor (x t : R) : (x + t) * cofac x t = x ^ 7 + t ^ 7 := by
  unfold cofac
  ring

private theorem separate {x t : R} (h7 : IsCoprime (x + t) 7)
    (hx : IsCoprime (x + t) x) : IsCoprime (x + t) (cofac x t) := by
  have h : IsCoprime (x + t) (7 * x ^ 6) := h7.mul_right hx.pow_right
  rw [show cofac x t = 7 * x ^ 6 + (x + t) *
    (t ^ 5 - 2 * x * t ^ 4 + 3 * x ^ 2 * t ^ 3 - 4 * x ^ 3 * t ^ 2 +
      5 * x ^ 4 * t - 6 * x ^ 5) by unfold cofac; ring]
  exact h.add_mul_left_right _

private theorem int_cop {a b : ℤ} (h : IsCoprime a b) : IsCoprime (a : R) (b : R) :=
  h.map (Int.castRingHom R)

private theorem strip {A B C D Z : R} [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (h : A * B = 81 * Z ^ 7) (hd : D * C = 3) (hab : IsCoprime A B)
    (hda : D ∣ A) (hca : IsCoprime C A) :
    ∃ u : Rˣ, ∃ g : R, A = D ^ 4 * (u : R) * g ^ 7 := by
  have hdb : IsCoprime D B := hab.of_isCoprime_of_dvd_left hda
  have hd4 : D ^ 4 ∣ A := by
    apply (show IsCoprime (D ^ 4) B from hdb.pow_left).dvd_of_dvd_mul_right
    rw [h, show (81 : R) = (D * C) ^ 4 by rw [hd]; norm_num, mul_pow]
    exact (dvd_mul_right _ _).mul_right _
  have hc4 : C ^ 4 ∣ B := by
    apply (show IsCoprime (C ^ 4) A from hca.pow_left).dvd_of_dvd_mul_left
    rw [h, show (81 : R) = (D * C) ^ 4 by rw [hd]; norm_num, mul_pow]
    exact (dvd_mul_left _ _).mul_right _
  obtain ⟨a, ha⟩ := hd4
  obtain ⟨b, hb⟩ := hc4
  have hcop : IsCoprime a b :=
    hab.mono ⟨_, ha.trans (mul_comm _ _)⟩ ⟨_, hb.trans (mul_comm _ _)⟩
  have hpow : a * b = Z ^ 7 := by
    apply mul_left_cancel₀ (show (81 : R) ≠ 0 by norm_num)
    rw [ha, hb] at h
    calc
      (81 : R) * (a * b) = (D * C) ^ 4 * (a * b) := by rw [hd]; norm_num
      _ = D ^ 4 * a * (C ^ 4 * b) := by ring
      _ = 81 * Z ^ 7 := h
  obtain ⟨g, ⟨u, hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hcop hpow
  exact ⟨u, g, by rw [ha, ← hu]; ring⟩

theorem factor_septic [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (θ : R) (hθ : θ ^ 7 = 2) {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) :
    ∃ u : Rˣ, ∃ g : R, (x : R) + θ * y = (1 + θ) ^ 4 * (u : R) * g ^ 7 := by
  obtain ⟨h2, h7, h3, h3y⟩ := local_conditions hxy hxz hyz he
  have he' : (x : R) ^ 7 + 2 * (y : R) ^ 7 + 81 * (z : R) ^ 7 = 0 := by
    exact_mod_cast he
  let A := (x : R) + θ * y
  let B := cofac (x : R) (θ * y)
  let D := 1 + θ
  let C := cofac 1 θ
  have hAB : A * B = 81 * (-(z : R)) ^ 7 := by
    dsimp [A, B]
    rw [factor, mul_pow, hθ]
    linear_combination he'
  have hDC : D * C = 3 := by
    dsimp [D, C]
    rw [factor, hθ]
    norm_num
  have hcop : IsCoprime A (2 * 7) := by
    have hp2 : Prime (2 : ℤ) := by norm_num; decide
    have hp7 : Prime (7 : ℤ) := by norm_num; decide
    have hz := (hp2.coprime_iff_not_dvd.mpr h2).mul_left (hp7.coprime_iff_not_dvd.mpr h7)
    have h81 : IsCoprime (81 : ℤ) (2 * 7) := ⟨-5, 29, by norm_num⟩
    have hc : IsCoprime (81 * (-z) ^ 7) (2 * 7) := h81.mul_left hz.symm.neg_left.pow_left
    have hc' : IsCoprime (81 * (-(z : R)) ^ 7) (2 * 7) := by
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_pow] using
        (int_cop (R := R) hc)
    exact hc'.of_isCoprime_of_dvd_left ⟨B, hAB.symm⟩
  have hAt : IsCoprime A θ :=
    hcop.of_mul_right_left.of_isCoprime_of_dvd_right
      (hθ ▸ dvd_pow (dvd_refl θ) (by decide : 7 ≠ 0))
  have hAy : IsCoprime A (y : R) := (int_cop hxy).add_mul_right_left θ
  have hAx : IsCoprime A (x : R) := by
    rw [show (x : R) = -(θ * y) + A * 1 by dsimp [A]; ring]
    exact (hAt.mul_right hAy).neg_right.add_mul_left_right _
  have hab : IsCoprime A B := separate hcop.of_mul_right_right hAx
  have hd : D ∣ (3 : R) := ⟨C, hDC.symm⟩
  have hc : C ∣ (3 : R) := ⟨D, hDC.symm.trans (mul_comm _ _)⟩
  have hD7 : IsCoprime D 7 :=
    (show IsCoprime (3 : R) 7 from ⟨-2, 1, by ring⟩).of_isCoprime_of_dvd_left hd
  have hcd : IsCoprime C D := (separate hD7 isCoprime_one_right).symm
  have hcy : IsCoprime C (y : R) := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ hc
    simpa only [Int.cast_ofNat] using (int_cop (R := R) h3y)
  obtain ⟨l, hl⟩ := h3
  have hl' : (x : R) - y = 3 * (l : R) := by exact_mod_cast hl
  have hA : A = D * y + C * (D * l) := by
    dsimp [A]
    rw [show C * (D * (l : R)) = 3 * l by rw [← mul_assoc, mul_comm C D, hDC]]
    dsimp [D]
    linear_combination hl'
  have hda : D ∣ A := ⟨(y : R) + C * l, by rw [hA]; ring⟩
  have hca : IsCoprime C A := by
    rw [hA]
    exact (hcd.mul_right hcy).add_mul_left_right _
  exact strip hAB hDC hab hda hca

end FctCubeSeven.Septic631
