import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/- Source: Poonen, Schaefer, Stoll, Duke Math. J. 137 (2007), sections 5
   and 10. Direct descent on the rational parameter of X₀(7). The argument
   keeps the two possible cancellations at 7 separate. -/

namespace CubeSeven.XSeven

private def quad (u v : ℤ) := u ^ 2 + 13 * u * v + 49 * v ^ 2
private def aux (u v : ℤ) := u ^ 2 + 5 * u * v + v ^ 2
private def numerator (u v : ℤ) := quad u v * aux u v ^ 3
private def squareRoot (u v : ℤ) :=
  u ^ 4 + 14 * u ^ 3 * v + 63 * u ^ 2 * v ^ 2 + 70 * u * v ^ 3 - 7 * v ^ 4

private theorem numerator_sub (u v : ℤ) :
    squareRoot u v ^ 2 = numerator u v - 1728 * u * v ^ 7 := by
  unfold squareRoot numerator quad aux
  ring

private theorem auxiliary_coprime {u v : ℤ} (h : IsCoprime u v) :
    IsCoprime (numerator u v) v ∧ IsCoprime (aux u v) u := by
  have hD : IsCoprime (quad u v) v := by
    rw [show quad u v = u ^ 2 + v * (13 * u + 49 * v) by unfold quad; ring]
    exact (show IsCoprime (u ^ 2) v from h.pow_left).add_mul_left_left _
  have hH : IsCoprime (aux u v) v := by
    rw [show aux u v = u ^ 2 + v * (5 * u + v) by unfold aux; ring]
    exact (show IsCoprime (u ^ 2) v from h.pow_left).add_mul_left_left _
  refine ⟨hD.mul_left hH.pow_left, ?_⟩
  rw [show aux u v = v ^ 2 + u * (u + 5 * v) by unfold aux; ring]
  exact (show IsCoprime (v ^ 2) u from h.symm.pow_left).add_mul_left_left _

private theorem common_dvd {u v k : ℤ} (h : IsCoprime u v)
    (hn : k ∣ numerator u v) (hv : k ∣ u * v ^ 7) :
    k ∣ u ∧ k ∣ quad u v ∧ k ∣ 49 := by
  obtain ⟨hnv, hhu⟩ := auxiliary_coprime h
  have hkv := hnv.of_isCoprime_of_dvd_left hn
  have hku : k ∣ u := (show IsCoprime k (v ^ 7) from hkv.pow_right).dvd_of_dvd_mul_right hv
  have hkh := hhu.symm.of_isCoprime_of_dvd_left hku
  have hkd : k ∣ quad u v :=
    (show IsCoprime k (aux u v ^ 3) from hkh.pow_right).dvd_of_dvd_mul_right hn
  refine ⟨hku, hkd, (show IsCoprime k (v ^ 2) from hkv.pow_right).dvd_of_dvd_mul_right ?_⟩
  rw [show 49 * v ^ 2 = quad u v - u * (u + 13 * v) by unfold quad; ring]
  exact dvd_sub hkd (hku.mul_right _)

private theorem numerator_odd {u v : ℤ} (h : IsCoprime u v) : ¬2 ∣ numerator u v := by
  have hf : ∀ x y : ZMod 2,
      (x ^ 2 + 13 * x * y + 49 * y ^ 2) * (x ^ 2 + 5 * x * y + y ^ 2) ^ 3 = 0 →
      x = 0 ∧ y = 0 := by decide
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (numerator u v) 2).mpr hd
  unfold numerator quad aux at hz
  push_cast at hz
  obtain ⟨hu, hv⟩ := hf u v hz
  have hu' : (2 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hu
  have hv' : (2 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv
  exact (show Prime (2 : ℤ) by norm_num; decide).not_isUnit (h.isUnit_of_dvd' hu' hv')

private theorem three_parity {A B C D : ℤ} (hB : B ≠ 0)
    (hC : ¬3 ∣ C) (hD : ¬3 ∣ D) (he : A ^ 2 * C = B ^ 2 * (D * 3)) : False := by
  have hC0 : C ≠ 0 := fun h => hC (h ▸ dvd_zero _)
  have hD0 : D ≠ 0 := fun h => hD (h ▸ dvd_zero _)
  have hA : A ≠ 0 := by
    intro h
    have hn := mul_ne_zero (pow_ne_zero 2 hB) (mul_ne_zero hD0 (by norm_num : (3 : ℤ) ≠ 0))
    exact hn (by rw [← he, h]; ring)
  have h := congrArg (padicValInt 3) he
  have h3 : padicValInt 3 (3 : ℤ) = 1 := padicValInt.self (by decide)
  rw [sq, sq, padicValInt.mul (mul_ne_zero hA hA) hC0,
    padicValInt.mul (mul_ne_zero hB hB) (mul_ne_zero hD0 (by norm_num : (3 : ℤ) ≠ 0)),
    padicValInt.mul hA hA, padicValInt.mul hB hB,
    padicValInt.mul hD0 (by norm_num : (3 : ℤ) ≠ 0),
    padicValInt.eq_zero_of_not_dvd (p := 3) hC,
    padicValInt.eq_zero_of_not_dvd (p := 3) hD, h3] at h
  omega

private theorem six_support {a b c u v : ℤ} (ha : a ≠ 0) (hv : v ≠ 0)
    (he : a ^ 2 + b ^ 3 = c ^ 7) (h : IsCoprime u v)
    (hj : numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7)) : 6 ∣ c := by
  have h2 : 2 ∣ c := by
    have hp : Prime (2 : ℤ) := by norm_num; decide
    apply hp.dvd_of_dvd_pow (n := 7)
    apply (hp.coprime_iff_not_dvd.mpr (numerator_odd h)).dvd_of_dvd_mul_left
    rw [hj]
    exact ((show (2 : ℤ) ∣ 1728 by decide).mul_right _).mul_right _
  have h3 : 3 ∣ c := by
    by_contra hn
    have hp : Prime (3 : ℤ) := by norm_num; decide
    have hnc : IsCoprime (3 : ℤ) (c ^ 7) := (hp.coprime_iff_not_dvd.mpr hn).pow_right
    have hd : (3 : ℤ) ∣ numerator u v := by
      apply hnc.dvd_of_dvd_mul_right
      rw [hj]
      exact ((show (3 : ℤ) ∣ 1728 by decide).mul_right _).mul_right _
    have hnuv : ¬3 ∣ u * v := by
      intro h3uv
      have hv7 : (3 : ℤ) ∣ u * v ^ 7 := by
        rw [show u * v ^ 7 = u * v * v ^ 6 by ring]
        exact h3uv.mul_right _
      exact (show ¬(3 : ℤ) ∣ 49 by decide) (common_dvd h hd hv7).2.2
    apply three_parity (A := squareRoot u v * c ^ 3) (B := 24 * a * v ^ 3)
      (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 3 hv))
      (C := -c) (by simpa using hn) hnuv
    rw [mul_pow, numerator_sub]
    linear_combination -hj - 1728 * u * v ^ 7 * he
  exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).mul_dvd h2 h3

private theorem square_scale {a k p : ℤ} (ha : a ≠ 0) (hk : k ∣ 49)
    (hp : p ^ 2 = -k * a ^ 2) : k = -1 ∨ k = -49 := by
  have hd : a ^ 2 ∣ p ^ 2 := by rw [hp]; exact dvd_mul_left _ _
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  have hkw : k = -(w ^ 2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [hw] at hp
    linear_combination hp
  rw [hkw] at hk ⊢
  have h7 : w ∣ 7 :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ((neg_dvd.mp hk) : w ^ 2 ∣ (7 : ℤ) ^ 2)
  have he : w.natAbs = 1 ∨ w.natAbs = 7 :=
    (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (by
      exact Int.natAbs_dvd_natAbs.mpr h7)
  rcases he with h | h <;> rcases Int.natAbs_eq_iff.mp h with h | h <;> rw [h] <;> norm_num

private theorem scale_class {a b c u v z : ℤ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hbc : IsCoprime b c) (he : a ^ 2 + b ^ 3 = c ^ 7)
    (h : IsCoprime u v) (hj : numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7))
    (hz : c = 6 * z) :
    ∃ k : ℤ, (k = -1 ∨ k = -49) ∧ u * v ^ 7 = k * (162 * z ^ 7) ∧
      numerator u v = k * b ^ 3 ∧ k ∣ u ∧ k ∣ quad u v := by
  have hz0 : z ≠ 0 := by intro e; rw [e, mul_zero] at hz; exact hc hz
  have hs : c ^ 7 = 1728 * (162 * z ^ 7) := by rw [hz]; ring
  have hsb : IsCoprime (162 * z ^ 7) (b ^ 3) := by
    apply (show IsCoprime (c ^ 7) (b ^ 3) from hbc.symm.pow).of_isCoprime_of_dvd_left
    rw [hs]
    exact dvd_mul_left _ _
  have hs0 : 162 * z ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hz0)
  have hratio : numerator u v * (162 * z ^ 7) = b ^ 3 * (u * v ^ 7) := by
    rw [hs] at hj
    apply mul_left_cancel₀ (show (1728 : ℤ) ≠ 0 by norm_num)
    linear_combination hj
  have hd : 162 * z ^ 7 ∣ u * v ^ 7 := by
    apply hsb.dvd_of_dvd_mul_left
    rw [← hratio]
    exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := hd
  have hk' : u * v ^ 7 = k * (162 * z ^ 7) := hk.trans (mul_comm _ _)
  have hnum : numerator u v = k * b ^ 3 := by
    apply mul_right_cancel₀ hs0
    rw [hk'] at hratio
    linear_combination hratio
  have hP : squareRoot u v ^ 2 = -k * a ^ 2 := by
    rw [numerator_sub, hnum]
    linear_combination k * he - 1728 * hk' + k * hs
  obtain ⟨hu, hD, h49⟩ := common_dvd h (show k ∣ numerator u v from ⟨_, hnum⟩)
    (show k ∣ u * v ^ 7 from ⟨_, hk'⟩)
  exact ⟨k, square_scale ha h49 hP, hk', hnum, hu, hD⟩


private theorem seventh_scale {u v k z : ℤ} (h : IsCoprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (hk : k = -1 ∨ k = -49) (hku : k ∣ u)
    (he : u * v ^ 7 = k * (162 * z ^ 7)) :
    ∃ w : ℤ, w ≠ 0 ∧ u = -k * (162 * w ^ 7) := by
  have hvk := h.symm.of_isCoprime_of_dvd_right hku
  have hmul : 1728 * u * v ^ 7 = k * (6 * z) ^ 7 := by
    linear_combination 1728 * he
  have hd : v ^ 7 ∣ (6 * z) ^ 7 := by
    apply (show IsCoprime (v ^ 7) k from hvk.pow_left).dvd_of_dvd_mul_left
    rw [← hmul]
    exact dvd_mul_left _ _
  obtain ⟨e, he'⟩ := (Int.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp hd
  have hk6 : IsCoprime (6 : ℤ) k := by
    rcases hk with h1 | h49
    · exact ⟨0, -1, by rw [h1]; norm_num⟩
    · exact ⟨-8, -1, by rw [h49]; norm_num⟩
  have heq : 1728 * u = k * e ^ 7 := by
    apply mul_right_cancel₀ (pow_ne_zero 7 hv)
    rw [he'] at hmul
    linear_combination hmul
  have he6 : 6 ∣ e ^ 7 := by
    apply hk6.dvd_of_dvd_mul_left
    rw [← heq]
    exact (show (6 : ℤ) ∣ 1728 by decide).mul_right _
  have he2 := (show Prime (2 : ℤ) by norm_num; decide).dvd_of_dvd_pow
    (dvd_trans (by decide : (2 : ℤ) ∣ 6) he6)
  have he3 := (show Prime (3 : ℤ) by norm_num; decide).dvd_of_dvd_pow
    (dvd_trans (by decide : (3 : ℤ) ∣ 6) he6)
  obtain ⟨x, hx⟩ := (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).mul_dvd he2 he3
  have hw : u = -k * (162 * (-x) ^ 7) := by
    rw [hx] at heq
    apply mul_left_cancel₀ (show (1728 : ℤ) ≠ 0 by norm_num)
    linear_combination heq
  exact ⟨-x, fun e0 => hu (by rw [hw, e0]; ring), hw⟩

private theorem cube_scale {b u v k : ℤ} (hb : b ≠ 0)
    (hk : k = -1 ∨ k = -49) (hkd : k ∣ quad u v) (he : numerator u v = k * b ^ 3) :
    ∃ d : ℤ, quad u v = -k * d ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : aux u v ^ 3 ∣ b ^ 3 := by
    obtain ⟨y, hy⟩ := hkd
    refine ⟨y, ?_⟩
    apply mul_left_cancel₀ hk0
    unfold numerator at he
    rw [hy] at he
    linear_combination -he
  obtain ⟨x, hx⟩ := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp hdiv
  have h0 : aux u v ≠ 0 := fun h => hb (by rw [hx, h, zero_mul])
  refine ⟨-x, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 h0)
  unfold numerator at he
  rw [hx] at he
  linear_combination he

private theorem clear_parameter {b c : ℤ} (hc : c ≠ 0) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ IsCoprime u v ∧
      numerator u v * c ^ 7 = 1728 * b ^ 3 * (u * v ^ 7) := by
  let u := t.num
  let v : ℤ := t.den
  have hu : u ≠ 0 := Rat.num_ne_zero.mpr ht
  have hv : v ≠ 0 := Int.natCast_ne_zero.mpr t.den_ne_zero
  have huv : IsCoprime u v :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [u, v] using t.reduced)
  refine ⟨u, v, hu, hv, huv, ?_⟩
  have hut : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hvt : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have hct : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ht' : t = (u : ℚ) / (v : ℚ) := by simp [u, v, Rat.num_div_den]
  rw [ht'] at hj
  field_simp at hj
  have he : ((u : ℚ) ^ 2 + 13 * u * v + 49 * (v : ℚ) ^ 2) *
      ((u : ℚ) ^ 2 + 5 * u * v + (v : ℚ) ^ 2) ^ 3 * (c : ℚ) ^ 7 =
      1728 * (b : ℚ) ^ 3 * ((u : ℚ) * (v : ℚ) ^ 7) := by
    linear_combination -hj
  unfold numerator quad aux
  exact_mod_cast he

theorem parameter_six (a b c : ℤ) (ha : a ≠ 0) (hc : c ≠ 0)
    (he : a ^ 2 + b ^ 3 = c ^ 7) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) : 6 ∣ c := by
  obtain ⟨u, v, _, hv, huv, hj'⟩ := clear_parameter hc t ht hj
  exact six_support ha hv he huv hj'

theorem normalized_parameter (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : IsCoprime b c) (he : a ^ 2 + b ^ 3 = c ^ 7) (t : ℚ) (ht : t ≠ 0)
    (hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t) :
    ∃ U V d w : ℤ, IsCoprime U V ∧ (3 ∣ U ∨ 3 ∣ V) ∧
      U ^ 2 + 13 * U * V + 49 * V ^ 2 = d ^ 3 ∧ w ≠ 0 ∧
      (U = 162 * w ^ 7 ∨ V = 162 * w ^ 7) := by
  obtain ⟨u, v, hu, hv, h, hj'⟩ := clear_parameter hc t ht hj
  obtain ⟨z, hz⟩ := six_support ha hv he h hj'
  obtain ⟨k, hk, hscale, hnum, hku, hkd⟩ := scale_class ha hc hbc he h hj' hz
  obtain ⟨w, hw, hu'⟩ := seventh_scale h hu hv hk hku hscale
  obtain ⟨d, hd⟩ := cube_scale hb hk hkd hnum
  have h3 : (3 : ℤ) ∣ 162 * w ^ 7 := (show (3 : ℤ) ∣ 162 by decide).mul_right _
  rcases hk with rfl | rfl
  · have heq : u = 162 * w ^ 7 := by simpa using hu'
    refine ⟨u, v, d, w, h, Or.inl (heq.symm ▸ h3), ?_, hw, Or.inl heq⟩
    simpa [quad] using hd
  · have hvu : IsCoprime v (162 * w ^ 7) :=
      h.symm.of_isCoprime_of_dvd_right ⟨49, by rw [hu']; ring⟩
    refine ⟨v, 162 * w ^ 7, d, w, hvu, Or.inr h3, ?_, hw, Or.inr rfl⟩
    apply mul_left_cancel₀ (show (49 : ℤ) ≠ 0 by norm_num)
    unfold quad at hd
    rw [hu'] at hd
    linear_combination hd

end CubeSeven.XSeven
