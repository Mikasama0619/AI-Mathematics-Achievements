import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A001 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part001 by bangbangcow. -/
namespace F517C17
open Polynomial

theorem irreducible_twisted :
    Irreducible (X^17 - C (-(5^17/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 17)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^17 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega

end F517C17
