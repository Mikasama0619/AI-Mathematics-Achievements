import Conjectures.Goldbach.FctCube7.RealSevenPrimes

/- Source: the Kummer descent for the first diagonal septic of
Poonen, Schaefer and Stoll, Corollary 10.1. The residual prime factors
are recorded explicitly, including the possible factor over two. -/

namespace CubeSeven.Real

def Almost (x : R) : Prop :=
  ∃ u v m : ℕ, ∃ z : R, Associated (z ^ 7) (x * (2 : R) ^ u * (3 : R) ^ v * lam ^ m)

private theorem take_left {x y z : R} (h : IsCoprime x y) (he : Associated (z ^ 7) (x * y)) :
    ∃ w : R, Associated (w ^ 7) x := by
  let _ : IsPrincipalIdealRing R := pid
  exact exists_associated_pow_of_associated_pow_mul h he

set_option maxHeartbeats 1600000 in
theorem almost_factor_left {x B1 B2 B3 : R} (hx : IsCoprime x (B1 * (B2 * B3)))
    (h3 : IsCoprime (3 : R) (B1 * (B2 * B3))) (h7 : IsCoprime lam (B1 * (B2 * B3)))
    (h2 : (2 : R) ∣ x → IsCoprime (2 : R) (B1 * (B2 * B3)))
    (h : Almost (x * (B1 * (B2 * B3)))) : Almost x := by
  let _ : IsPrincipalIdealRing R := pid
  obtain ⟨u, v, m, z, hz⟩ := h
  let B := B1 * (B2 * B3)
  by_cases he : (2 : R) ∣ x
  · have hc : IsCoprime (x * 2 ^ u * 3 ^ v * lam ^ m) B :=
      ((hx.mul_left (h2 he).pow_left).mul_left h3.pow_left).mul_left h7.pow_left
    refine ⟨u, v, m, take_left (z := z) hc ?_⟩
    rw [show x * 2 ^ u * 3 ^ v * lam ^ m * B = x * B * 2 ^ u * 3 ^ v * lam ^ m by ring]
    exact hz
  · have h23 : IsCoprime (2 : R) 3 := ⟨-1, 1, by ring⟩
    have h2l : IsCoprime (2 : R) lam :=
      ⟨-3, lam ^ 2 - 7 * lam + 14, by linear_combination lam_eq⟩
    have h2x := prime_two.coprime_iff_not_dvd.mpr he
    have hcop : IsCoprime (2 : R) (x * 3 ^ v * lam ^ m) :=
      (h2x.mul_right h23.pow_right).mul_right h2l.pow_right
    have hc : IsCoprime (x * 3 ^ v * lam ^ m) (B * 2 ^ u) :=
      ((hx.mul_left h3.pow_left).mul_left h7.pow_left).mul_right hcop.symm.pow_right
    refine ⟨0, v, m, ?_⟩
    rw [pow_zero, mul_one]
    apply take_left (z := z) hc
    rw [show x * 3 ^ v * lam ^ m * (B * 2 ^ u) = x * B * 2 ^ u * 3 ^ v * lam ^ m by ring]
    exact hz

theorem clean_factor {x y : R} (hc : IsCoprime x y)
    (h2 : IsCoprime (2 : R) x) (h3 : IsCoprime (3 : R) x) (h7 : IsCoprime lam x)
    (h : Almost (x * y)) : ∃ z : R, Associated (z ^ 7) x := by
  obtain ⟨u, v, m, z, hz⟩ := h
  have hd : IsCoprime x (y * 2 ^ u * 3 ^ v * lam ^ m) :=
    ((hc.mul_right h2.symm.pow_right).mul_right h3.symm.pow_right).mul_right h7.symm.pow_right
  apply take_left (z := z) hd
  rw [show x * (y * 2 ^ u * 3 ^ v * lam ^ m) = x * y * 2 ^ u * 3 ^ v * lam ^ m by ring]
  exact hz

theorem almost_next {x e t : R} (he : lam * e = x ^ 2)
    (ha : Associated e t) (h : Almost x) : Almost t := by
  obtain ⟨u, v, m, z, hz⟩ := h
  refine ⟨2 * u, 2 * v, 2 * m + 1, z ^ 2, ?_⟩
  have ht := hz.pow_pow (n := 2)
  have hx : (x * 2 ^ u * 3 ^ v * lam ^ m) ^ 2 =
      e * 2 ^ (2 * u) * 3 ^ (2 * v) * lam ^ (2 * m + 1) := by
    rw [mul_pow, mul_pow, mul_pow, ← he, pow_succ lam (2 * m), mul_comm 2 u, mul_comm 2 v, mul_comm 2 m,
      pow_mul, pow_mul, pow_mul]
    ring
  rw [hx, show (z ^ 7) ^ 2 = (z ^ 2) ^ 7 by ring] at ht
  exact ht.trans (((ha.mul_right _).mul_right _).mul_right _)

end CubeSeven.Real
