import Mathlib.Data.ZMod.Basic

/- Adapted from Goldbach Anon16Fermat5p13 BTests at f3ac09af5d4b. -/
/- Adapted for exponent 17 from Anon16Fermat5p11, Part 015. -/
namespace F517Twist

variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 17) : ZMod q :=
  (r^2 + 5^32 + 2*(2*p-1)*5^31) * p^a.val

def axis (v p : ZMod q) (a : Fin 17) : ZMod q :=
  2*v * p^a.val




set_option maxHeartbeats 5000000 in
theorem pass239 : ∀ t : ZMod 239, test 14 (4*t^17) := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem check239 : ∀ a : Fin 17, ∀ r : ZMod 239,
    test 14 (coord r 16 a) → test 14 (coord r 224 a) → a=0 ∨ a=6 ∨ a=9 ∨ a=15 := by decide +kernel

set_option maxHeartbeats 25000000 in
theorem check239zero : ∀ a : Fin 17, ∀ v : ZMod 239, v ≠ 0 →
    test 14 (axis v 16 a) → test 14 (axis v 224 a) → a=0 := by decide +kernel


set_option maxHeartbeats 5000000 in
theorem pass1429 : ∀ t : ZMod 1429, test 84 (4*t^17) := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem check1429 : ∀ a : Fin 17, (a=6 ∨ a=9 ∨ a=15) → ∀ r : ZMod 1429,
    test 84 (coord r 547 a) → test 84 (coord r 883 a) → a=9 := by decide +kernel

set_option maxHeartbeats 25000000 in
theorem check1429zero : ∀ a : Fin 17, (a=6 ∨ a=9 ∨ a=15) → ∀ v : ZMod 1429, v ≠ 0 →
    test 84 (axis v 547 a) → test 84 (axis v 883 a) → False := by decide +kernel


set_option maxHeartbeats 5000000 in
theorem pass1531 : ∀ t : ZMod 1531, test 90 (4*t^17) := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem check1531 : ∀ a : Fin 17, a=9 → ∀ r : ZMod 1531,
    test 90 (coord r 88 a) → test 90 (coord r 1444 a) → False := by decide +kernel

set_option maxHeartbeats 25000000 in
theorem check1531zero : ∀ a : Fin 17, a=9 → ∀ v : ZMod 1531, v ≠ 0 →
    test 90 (axis v 88 a) → test 90 (axis v 1444 a) → False := by decide +kernel

end F517Twist
