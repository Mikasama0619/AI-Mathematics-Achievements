import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source: the reducible descent of Poonen, Schaefer and Stoll.
Here the cubic parameter is obtained by an explicit coprime norm
factorization in the ring of Eisenstein integers. The unit step uses
the cyclotomic congruence theorem in Mathlib. -/

namespace CubeSeven.XSeven

open NumberField IsCyclotomicExtension.Rat.Three

private theorem bezout_three {u v : ℤ} (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v) :
    IsCoprime (u + 8 * v) (3 * v) := by
  have hv : IsCoprime (u + 8 * v) v := by
    obtain ⟨a, b, e⟩ := h
    exact ⟨a, b - 8 * a, by linear_combination e⟩
  have hp : Prime (3 : ℤ) := by norm_num; decide
  have ht : IsCoprime 3 (u + 8 * v) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hu : 3 ∣ u := by omega
    have hw : 3 ∣ v := by omega
    exact hp.coprime_iff_not_dvd.mp (h.of_isCoprime_of_dvd_left hu) hw
  exact ht.symm.mul_right hv

set_option maxHeartbeats 1000000 in
private theorem factors_coprime {R : Type*} [CommRing R] (w x y a b : R)
    (hw : w ^ 2 + w + 1 = 0) (h : a * x + b * (3 * y) = 1) :
    IsCoprime (x + 3 * y * w) (x - 3 * y - 3 * y * w) := by
  let H := a * (1 + w) + b
  let G := a * w - b
  let X := 1 + 2 * w
  let C := b - a * w
  have e : H * (x + 3 * y * w) + G * (x - 3 * y - 3 * y * w) = X := by
    dsimp only [H, G, X]
    linear_combination (1 + 2 * w) * h
  have e₁ : a * (x + 3 * y * w) + 3 * C * y = 1 := by
    dsimp only [C]
    linear_combination h
  have e₂ : X ^ 2 = -3 := by
    dsimp only [X]
    linear_combination 4 * hw
  refine ⟨a - C * y * X * H, -C * y * X * G, ?_⟩
  linear_combination e₁ - C * y * X * e - C * y * e₂

private theorem cube_coords {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (p q : R) : (p + q * w) ^ 3 =
    p ^ 3 - 3 * p * q ^ 2 + q ^ 3 + 3 * (p * q * (p - q)) * w := by
  linear_combination (3 * p * q ^ 2 + q ^ 3 * (w - 1)) * hw

private theorem coord_unique {R : Type*} [CommRing R] [CharZero R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) (x y s t : ℤ)
    (h : (x : R) + (y : R) * w = (s : R) + (t : R) * w) : x = s ∧ y = t := by
  have hn : ((x - s : ℤ) : R) ^ 2 - ((x - s : ℤ) : R) * ((y - t : ℤ) : R) +
      ((y - t : ℤ) : R) ^ 2 = 0 := by
    push_cast
    linear_combination ((x - (s : R)) - (y - (t : R)) * (1 + w)) * h +
      (y - (t : R)) ^ 2 * hw
  have hz : (x - s) ^ 2 - (x - s) * (y - t) + (y - t) ^ 2 = 0 := by exact_mod_cast hn
  have he : (2 * (x - s) - (y - t)) ^ 2 + 3 * (y - t) ^ 2 = 0 := by
    linear_combination 4 * hz
  have hyt : y - t = 0 := by
    have hs : (y - t) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * (x - s) - (y - t))]
    exact (sq_eq_zero_iff.mp hs)
  rw [hyt, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz), sub_eq_zero.mp hyt⟩

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K}

set_option maxHeartbeats 1600000 in
private theorem coordinates (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    ∃ p q : ℤ, x = (p : 𝓞 K) + (q : 𝓞 K) * hζ.toInteger := by
  have hw : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := eta_sq_add_eta_add_one hζ
  have hx : x ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [← hζ.integralPowerBasis_gen, hζ.integralPowerBasis.adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, 1, by simp [hy]⟩
  | algebraMap z => exact ⟨z, 0, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨p, q, rfl⟩ := h
    obtain ⟨r, s, rfl⟩ := k
    exact ⟨p + r, q + s, by push_cast; ring⟩
  | mul x y _ _ h k =>
    obtain ⟨p, q, rfl⟩ := h
    obtain ⟨r, s, rfl⟩ := k
    refine ⟨p * r - q * s, p * s + q * r - q * s, ?_⟩
    push_cast
    linear_combination (q : 𝓞 K) * s * hw

set_option maxHeartbeats 2400000 in
private theorem remove_unit (hζ : IsPrimitiveRoot ζ 3) (x y a b : ℤ)
    (h : (a : 𝓞 K) * x + b * (3 * (y : 𝓞 K)) = 1)
    (z : 𝓞 K) (e : (𝓞 K)ˣ) (he : ((x : 𝓞 K) + 3 * y * hζ.toInteger) * e = z ^ 3) :
    ∃ z' : 𝓞 K, (x : 𝓞 K) + 3 * y * hζ.toInteger = z' ^ 3 := by
  let w := hζ.toInteger
  have hw : w ^ 2 + w + 1 = 0 := eta_sq_add_eta_add_one hζ
  have hu : e = 1 ∨ e = -1 := by
    apply eq_one_or_neg_one_of_unit_of_congruent hζ
    obtain ⟨p, q, hz⟩ := coordinates hζ z
    change z = (p : 𝓞 K) + (q : 𝓞 K) * w at hz
    change ((x : 𝓞 K) + 3 * y * w) * e = z ^ 3 at he
    rw [hz, cube_coords hw] at he
    let M : 𝓞 K := a * ((p : 𝓞 K) * q * (p - (q : 𝓞 K))) * w +
      (y : 𝓞 K) * (b - a * w) * e
    have hlam : (w - 1) ^ 2 * (-w ^ 2) = 3 := by
      linear_combination (-w ^ 2 + 3 * w - 3) * hw
    refine ⟨a * (p ^ 3 - 3 * p * q ^ 2 + q ^ 3), (-w ^ 2) * M, ?_⟩
    change (e : 𝓞 K) - ((a * (p ^ 3 - 3 * p * q ^ 2 + q ^ 3) : ℤ) : 𝓞 K) =
      (w - 1) ^ 2 * (-w ^ 2 * M)
    rw [← mul_assoc, hlam]
    dsimp only [M]
    push_cast
    linear_combination (a : 𝓞 K) * he - (e : 𝓞 K) * h
  rcases hu with rfl | rfl
  · exact ⟨z, by simpa using he⟩
  · refine ⟨-z, ?_⟩
    rw [show (-z) ^ 3 = -(z ^ 3) by ring, ← he]
    simp

set_option maxHeartbeats 2400000 in
private theorem lift_at (hζ : IsPrimitiveRoot ζ 3) (u v d : ℤ)
    (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, v = p * q * (p - q) ∧ u = p ^ 3 - 8 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let w := hζ.toInteger
  have hw : w ^ 2 + w + 1 = 0 := eta_sq_add_eta_add_one hζ
  obtain ⟨a, b, hab⟩ := bezout_three h h3
  let x := u + 8 * v
  have hcast : (a : 𝓞 K) * x + b * (3 * (v : 𝓞 K)) = 1 := by
    change a * x + b * (3 * v) = 1 at hab
    exact_mod_cast hab
  have hcp := factors_coprime w (x : 𝓞 K) v a b hw hcast
  have hprod : ((x : 𝓞 K) + 3 * v * w) * ((x : 𝓞 K) - 3 * v - 3 * v * w) =
      (d : 𝓞 K) ^ 3 := by
    have ht : (u : 𝓞 K) ^ 2 + 13 * (u : 𝓞 K) * v + 49 * (v : 𝓞 K) ^ 2 =
        (d : 𝓞 K) ^ 3 := by exact_mod_cast hD
    dsimp only [x]
    push_cast
    linear_combination ht - (3 * (v : 𝓞 K)) ^ 2 * hw
  obtain ⟨z, hz⟩ := exists_associated_pow_of_mul_eq_pow' hcp hprod
  obtain ⟨e, he⟩ := hz.symm
  obtain ⟨z', he'⟩ := remove_unit hζ x v a b hcast z e he
  obtain ⟨p, q, hpq⟩ := coordinates hζ z'
  change z' = (p : 𝓞 K) + (q : 𝓞 K) * w at hpq
  rw [hpq, cube_coords hw] at he'
  have hc := coord_unique hw x (3 * v) (p ^ 3 - 3 * p * q ^ 2 + q ^ 3)
    (3 * (p * q * (p - q))) (by push_cast; exact he')
  refine ⟨p, q, ?_, ?_⟩
  · omega
  · have h₀ : v = p * q * (p - q) := by omega
    have h₁ := hc.1
    dsimp only [x] at h₁
    linear_combination h₁ - 8 * h₀

end Cyclotomic

theorem eisenstein_lift (u v d : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, v = p * q * (p - q) ∧ u = p ^ 3 - 8 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
  let K := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  exact lift_at (IsCyclotomicExtension.zeta_spec 3 ℚ K) u v d h h3 hD

theorem eisenstein_lift_coprime (u v d : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3) :
    ∃ p q : ℤ, IsCoprime p q ∧ v = p * q * (p - q) := by
  obtain ⟨p, q, hv, hu⟩ := eisenstein_lift u v d h h3 hD
  refine ⟨p, q, ?_, hv⟩
  obtain ⟨a, b, hab⟩ := h
  rw [hu, hv] at hab
  exact ⟨a * (p ^ 2 - 8 * p * q + 5 * q ^ 2) + b * q * (p - q), a * q ^ 2,
    by linear_combination hab⟩

end CubeSeven.XSeven
