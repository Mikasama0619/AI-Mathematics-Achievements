import Conjectures.Goldbach.FctCube7.OcticKlein

/-!
Explicit flex triangle transport on the Klein quartic. The projective
involution has entries in the real cubic of conductor seven. The
Hessian and its bordered determinant are handled by transporting
the gradient and the adjugate separately, following the covariant
description in Poonen, Schaefer and Stoll, section 7. The resulting
seven companions of the coordinate triangle use only a rational cubic
and the seventh roots of unity.
-/

namespace FctCubeSeven.Octic.Flex
open Polynomial

variable {k : Type} [Field k]

def d (t : k) := 2+t-t^2
def row (t x y z : k) := x+t*y+(1-t^2)*z

def cubic (x y z : k) :=
  -x^3-y^3-z^3+x^2*y+y^2*z+z^2*x+2*(x*y^2+y*z^2+z*x^2)+x*y*z

private def grad (x y z : k) := 5*x^4*z+y^5-10*x*y^2*z^2

private def adj (x y z p q r : k) :=
  (y^4-4*x*y*z^2)*p+(2*x^3*z-y^2*z^2)*q+(2*z^3*y-x^2*y^2)*r

private def dot (x y z p q r : k) := x*p+y*q+z*r

private def ag (x y z : k) := adj x y z (grad x y z) (grad y z x) (grad z x y)

private theorem euler (x y z : k) :
    6*phi6 x y z = dot x y z (grad x y z) (grad y z x) (grad z x y) := by
  unfold dot grad phi6
  ring

set_option maxHeartbeats 1000000 in
private theorem border (x y z : k) :
    phi14 x y z =
    dot (grad x y z) (grad y z x) (grad z x y) (ag x y z) (ag y z x) (ag z x y) := by
  unfold dot ag adj grad phi14
  ring

private theorem scale (a b x y z p q r : k) :
    dot (a*x) (a*y) (a*z) (b*p) (b*q) (b*r) = a*b*dot x y z p q r := by
  unfold dot
  ring

private theorem dot_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z p q r : k) :
    dot (row t x y z) (row t z x y) (row t y z x)
      (row t p q r) (row t r p q) (row t q r p) = d t^2 * dot x y z p q r := by
  unfold dot row d
  linear_combination (2*p*x - p*y - p*z - q*x + 2*q*y - q*z - r*x - r*y + 2*r*z)*ht

set_option maxHeartbeats 1700000 in
theorem triple (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    7*(row t x y z * row t z x y * row t y z x) = d t^3 * cubic x y z := by
  unfold row d cubic
  linear_combination (t^3*(-x^3 + x^2*y + 2*x^2*z + 2*x*y^2 - 6*x*y*z + x*z^2 - y^3 + y^2*z + 2*y*z^2 - z^3) +
    t^2*(4*x^3 - 4*x^2*y - x^2*z - x*y^2 + 3*x*y*z - 4*x*z^2 + 4*y^3 - 4*y^2*z - y*z^2 +
    4*z^3) + t*(-3*x^3 + 3*x^2*y - x^2*z - x*y^2 + 3*x*y*z + 3*x*z^2 - 3*y^3 + 3*y^2*z -
    y*z^2 - 3*z^3) - 8*x^3 + x^2*y + 9*x^2*z + 9*x*y^2 - 6*x*y*z + x*z^2 - 8*y^3 + y^2*z +
    9*y*z^2 - 8*z^3)*ht

set_option maxHeartbeats 2500000 in
theorem klein_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    klein (row t x y z) (row t z x y) (row t y z x) = d t^4 * klein x y z := by
  unfold row d klein
  linear_combination (t^5*(-x^3*y + x^3*z + x*y^3 - x*z^3 - y^3*z + y*z^3) + t^4*(4*x^3*y - x^3*z - 3*x^2*y^2
    - 3*x^2*z^2 - x*y^3 + 4*x*z^3 + 4*y^3*z - 3*y^2*z^2 - y*z^3) + t^3*(-x^4 - x^3*y - x^3*z
    + 3*x^2*y^2 + 3*x^2*z^2 - x*y^3 - x*z^3 - y^4 - y^3*z + 3*y^2*z^2 - y*z^3 - z^4) +
    t^2*(-9*x^3*y + 3*x^3*z + 3*x^2*y^2 + 3*x^2*y*z + 3*x^2*z^2 + 3*x*y^3 + 3*x*y^2*z +
    3*x*y*z^2 - 9*x*z^3 - 9*y^3*z + 3*y^2*z^2 + 3*y*z^3) + t*(x^4 + 7*x^3*y - 2*x^3*z -
    3*x^2*y^2 - 3*x^2*y*z - 3*x^2*z^2 - 2*x*y^3 - 3*x*y^2*z - 3*x*y*z^2 + 7*x*z^3 + y^4 +
    7*y^3*z - 3*y^2*z^2 - 2*y*z^3 + z^4) - x^4 + 12*x^3*y - 2*x^3*z - 3*x^2*y^2 - 6*x^2*y*z
    - 3*x^2*z^2 - 2*x*y^3 - 6*x*y^2*z - 6*x*y*z^2 + 12*x*z^3 - y^4 + 12*y^3*z - 3*y^2*z^2 -
    2*y*z^3 - z^4)*ht

set_option maxHeartbeats 5000000 in
private theorem grad_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    grad (row t x y z) (row t z x y) (row t y z x) =
      d t^4 * row t (grad x y z) (grad y z x) (grad z x y) := by
  unfold grad row d
  linear_combination (t^7*(x^5 - 5*x*z^4 - y^5 + 5*y*z^4) + t^6*(-5*x^5 - 20*x^3*y*z - 10*x^2*y^3 +
    40*x^2*y^2*z + 10*x^2*y*z^2 - 20*x*y^2*z^2 + 20*x*y*z^3 + 5*x*z^4 + y^5 - 25*y*z^4 +
    4*z^5) + t^5*(4*x^5 + 5*x^4*z + 10*x^3*y^2 + 20*x^3*y*z - 60*x^2*y^2*z - 30*x^2*y*z^2 +
    20*x^2*z^3 + 20*x*y^4 - 20*x*y*z^3 + 10*x*z^4 + y^5 + 5*y^4*z + 10*y^2*z^3 + 5*y*z^4) +
    t^4*(11*x^5 + 10*x^4*y + 15*x^4*z + 20*x^3*y*z + 20*x^2*y^3 - 60*x^2*y^2*z -
    30*x^2*y*z^2 - 20*x^2*z^3 - 10*x*y^4 - 25*x*z^4 + 4*y^5 - 5*y^4*z + 10*y^3*z^2 +
    70*y*z^4 - 10*z^5) + t^3*(-15*x^5 - 15*x^4*y - 25*x^4*z - 40*x^3*y*z - 30*x^3*z^2 -
    20*x^2*y^3 + 140*x^2*y^2*z + 140*x^2*y*z^2 - 40*x^2*z^3 - 55*x*y^4 + 20*x*y^3*z +
    20*x*y^2*z^2 + 20*x*y*z^3 - 9*y^5 - 15*y^4*z - 10*y^3*z^2 - 10*y^2*z^3 - 50*y*z^4 -
    6*z^5) + t^2*(-18*x^5 - 5*x^4*y - 40*x^4*z - 30*x^3*y^2 + 20*x^3*y*z + 10*x^3*z^2 -
    20*x^2*y^3 + 120*x^2*y^2*z - 60*x^2*y*z^2 + 50*x^2*z^3 + 20*x*y^4 - 40*x*y^3*z +
    90*x*y^2*z^2 + 20*x*z^4 - 12*y^5 - 5*y^4*z - 10*y^3*z^2 - 105*y*z^4 + 15*z^5) +
    t*(10*x^5 + 10*x^4*y + 55*x^4*z + 40*x^3*z^2 - 10*x^2*y^3 - 60*x^2*y^2*z - 150*x^2*y*z^2
    + 10*x^2*z^3 + 75*x*y^4 - 20*x*y^3*z - 90*x*y^2*z^2 + 20*x*y*z^3 + 5*x*z^4 + 12*y^5 +
    10*y^4*z + 10*y^3*z^2 + 20*y^2*z^3 + 40*y*z^4 + 13*z^5) + 11*x^5 - 5*x^4*y + 60*x^4*z +
    10*x^3*y^2 - 20*x^3*z^2 + 20*x^2*y^3 - 110*x^2*y^2*z + 10*x^2*y*z^2 - 10*x^2*z^3 +
    10*x*y^4 + 40*x*y^3*z - 110*x*y^2*z^2 - 5*x*z^4 + 15*y^5 + 5*y^4*z + 10*y^3*z^2 +
    70*y*z^4 - z^5)*ht

set_option maxHeartbeats 10000000 in
private theorem adj_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z p q r : k) :
    adj (row t x y z) (row t z x y) (row t y z x)
        (row t p q r) (row t r p q) (row t q r p) =
      d t^4 * row t (adj x y z p q r) (adj y z x q r p) (adj z x y r p q) := by
  unfold adj row d
  linear_combination (2*p*x^3*y + 2*p*x^3*z - 13*p*x^2*y^2 + 8*p*x^2*y*z + 5*p*x^2*z^2 - 2*p*x*y^3 +
    8*p*x*y^2*z - 52*p*x*y*z^2 + 2*p*x*z^3 + 13*p*y^4 - 2*p*y^3*z - p*y^2*z^2 + 30*p*y*z^3 -
    2*q*x^4 - 4*q*x^3*y + 24*q*x^3*z - 4*q*x^2*y^2 - 8*q*x^2*y*z - 20*q*x^2*z^2 + 28*q*x*y^3
    - q*y^4 - 14*q*y^2*z^2 + q*z^4 + 14*r*x^4 + 2*r*x^3*y - 2*r*x^3*z - 7*r*x^2*y^2 +
    8*r*x^2*y*z - r*x^2*z^2 + 6*r*x*y^3 - 48*r*x*y^2*z + 4*r*x*y*z^2 - 2*r*x*z^3 + 2*r*y^3*z
    - r*y^2*z^2 + 26*r*y*z^3 - r*z^4 + t^7*(-2*p*x^3*y - p*x^2*y^2 + p*y^2*z^2 + 2*p*y*z^3 +
    q*x^2*y^2 - q*x^2*z^2 + 2*q*x*y^3 - 2*q*x*z^3 + r*x^4 + 4*r*x^2*y*z - 4*r*x*y^2*z -
    r*y^4) + t^6*(2*p*x^4 + 2*p*x^3*y - 2*p*x^3*z + 4*p*x^2*y^2 + 6*p*x^2*y*z - 2*p*x*y*z^2
    + 2*p*x*z^3 - 2*p*y^3*z - 10*p*y*z^3 - 2*q*x^3*y - q*x^2*y^2 + 5*q*x^2*z^2 - 10*q*x*y^3
    - 2*q*x*y^2*z + 6*q*x*y*z^2 + 2*q*x*z^3 + q*y^4 + q*z^4 - 5*r*x^4 + 2*r*x^3*y -
    4*r*x^3*z - 4*r*x^2*y^2 - 4*r*x^2*y*z + r*x^2*z^2 + 2*r*x*y^3 + 20*r*x*y^2*z -
    8*r*x*y*z^2 + r*y^4 - r*y^2*z^2) + t^5*(-2*p*x^4 + 6*p*x^3*y + 6*p*x^3*z + 3*p*x^2*y^2 -
    10*p*x^2*y*z + p*x^2*z^2 + 4*p*x*y^2*z - 6*p*x*y*z^2 - 2*p*x*z^3 + p*y^4 + 2*p*y^3*z -
    7*p*y^2*z^2 + 6*p*y*z^3 - 2*p*z^4 + q*x^4 + 4*q*x^3*y + 2*q*x^3*z + 2*q*x^2*y^2 -
    14*q*x^2*y*z + 2*q*x^2*z^2 + 2*q*x*y^3 - 4*q*x*y^2*z + 2*q*x*y*z^2 + 4*q*x*z^3 - q*y^4 +
    q*y^2*z^2 - 4*q*y*z^3 + 3*q*z^4 + 2*r*x^4 - 2*r*x^3*y + 4*r*x^3*z - 2*r*x^2*y^2 -
    14*r*x^2*y*z - r*x^2*z^2 + 6*r*x*y^3 - 16*r*x*y^2*z + 10*r*x*y*z^2 + 2*r*x*z^3 + 2*r*y^4
    + 6*r*y^3*z + r*y^2*z^2 + 2*r*y*z^3) + t^4*(-3*p*x^4 - 10*p*x^3*y - 2*p*x^3*z -
    12*p*x^2*y^2 - 2*p*x^2*y*z - 7*p*x^2*z^2 - 2*p*x*y^3 - 10*p*x*y^2*z + 2*p*x*y*z^2 +
    3*p*y^4 + 2*p*y^3*z + 9*p*y^2*z^2 + 30*p*y*z^3 + 2*p*z^4 - 3*q*x^4 + 6*q*x^3*z +
    7*q*x^2*y^2 + 4*q*x^2*y*z - 21*q*x^2*z^2 + 30*q*x*y^3 + 8*q*x*y^2*z - 10*q*x*y*z^2 -
    8*q*x*z^3 - q*y^4 - 5*q*y^2*z^2 - 7*q*z^4 + 17*r*x^4 + 4*r*x^3*y + 8*r*x^3*z +
    22*r*x^2*y*z - 6*r*x*y^3 - 56*r*x*y^2*z + 6*r*x*y*z^2 + 2*r*x*z^3 - 2*r*y^4 - 6*r*y^3*z
    + 5*r*y^2*z^2 + 8*r*y*z^3 - 2*r*z^4) + t^3*(p*x^4 - 2*p*x^3*y - 20*p*x^3*z - 5*p*x^2*y^2
    + 22*p*x^2*y*z + 2*p*x^2*z^2 - 6*p*x*y^3 + 8*p*x*y^2*z + 10*p*x*y*z^2 + 8*p*x*z^3 -
    6*p*y^4 - 8*p*y^3*z + 13*p*y^2*z^2 - 18*p*y*z^3 + p*z^4 - 2*q*x^4 - 8*q*x^3*y -
    12*q*x^3*z - 6*q*x^2*y^2 + 32*q*x^2*y*z - 18*q*x*y^3 + 10*q*x*y^2*z + 8*q*x*y*z^2 -
    6*q*x*z^3 + 4*q*y^3*z + 2*q*y^2*z^2 + 2*q*y*z^3 - 6*q*z^4 - 11*r*x^4 + 4*r*x^3*y -
    8*r*x^3*z + 12*r*x^2*y^2 + 12*r*x^2*y*z + 5*r*x^2*z^2 - 18*r*x*y^3 + 58*r*x*y^2*z -
    8*r*x*y*z^2 - 8*r*x*z^3 - 3*r*y^4 - 8*r*y^3*z - 15*r*y^2*z^2 - 10*r*y*z^3 - 2*r*z^4) +
    t^2*(p*x^4 + 4*p*x^3*y + 14*p*x^3*z + 26*p*x^2*y^2 - 18*p*x^2*y*z + 7*p*x^2*z^2 -
    2*p*x*y^3 + 10*p*x*y^2*z + 32*p*x*y*z^2 - 8*p*x*z^3 - 8*p*y^4 + 4*p*y^3*z - 15*p*y^2*z^2
    - 46*p*y*z^3 - p*z^4 + 4*q*x^4 + 8*q*x^3*y - 12*q*x^3*z - 2*q*x^2*y^2 - 20*q*x^2*y*z +
    30*q*x^2*z^2 - 46*q*x*y^3 + 4*q*x*y*z^2 + 10*q*x*z^3 + q*y^4 + 13*q*y^2*z^2 + 10*q*z^4 -
    25*r*x^4 - 8*r*x^3*y - 4*r*x^3*z - 2*r*x^2*y^2 - 20*r*x^2*y*z - 7*r*x^2*z^2 + 14*r*x*y^3
    + 74*r*x*y^2*z - 2*r*x*y*z^2 - r*y^4 + 2*r*y^3*z - 2*r*y^2*z^2 - 22*r*y*z^3 + 3*r*z^4) +
    t*(-2*p*x^3*y + 28*p*x^3*z - 3*p*x^2*y^2 - 2*p*x^2*y*z - 9*p*x^2*z^2 + 10*p*x*y^3 -
    12*p*x*y^2*z - 32*p*x*y*z^2 + 11*p*y^4 + 6*p*y^3*z - 7*p*y^2*z^2 + 12*p*y*z^3 + 2*q*x^4
    + 4*q*x^3*y + 22*q*x^3*z + 8*q*x^2*y^2 - 46*q*x^2*y*z + 4*q*x^2*z^2 + 14*q*x*y^3 -
    4*q*x*y^2*z - 2*q*x*y*z^2 - 2*q*x*z^3 + q*y^4 - 2*q*y^3*z - 10*q*y^2*z^2 + 11*q*z^4 +
    8*r*x^4 - 2*r*x^3*y + 6*r*x^3*z - 17*r*x^2*y^2 - 8*r*x^2*y*z - 11*r*x^2*z^2 + 20*r*x*y^3
    - 36*r*x*y^2*z - 2*r*x*y*z^2 + 6*r*x*z^3 + 2*r*y^4 + 9*r*y^2*z^2 + 24*r*y*z^3 + r*z^4))*ht

private theorem adj_scale (a x y z p q r : k) :
    adj x y z (a*p) (a*q) (a*r) = a*adj x y z p q r := by unfold adj; ring

private theorem ag_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    ag (row t x y z) (row t z x y) (row t y z x) =
      d t^8 * row t (ag x y z) (ag y z x) (ag z x y) := by
  unfold ag
  rw [grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x,
      adj_scale,adj_row t ht,←mul_assoc,←pow_add]

theorem phi14_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    phi14 (row t x y z) (row t z x y) (row t y z x) = d t^14 * phi14 x y z := by
  rw [border,border x y z,grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x,
    ag_row t ht x y z,ag_row t ht z x y,ag_row t ht y z x,scale,dot_row t ht]
  ring

variable [CharZero k]

theorem phi6_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    phi6 (row t x y z) (row t z x y) (row t y z x) = d t^6 * phi6 x y z := by
  apply mul_left_cancel₀ (show (6:k) ≠ 0 by norm_num)
  rw [euler,mul_left_comm (6:k),euler x y z,
    grad_row t ht x y z,grad_row t ht z x y,grad_row t ht y z x]
  have hs (a X Y Z P Q R : k) : dot X Y Z (a*P) (a*Q) (a*R) = a*dot X Y Z P Q R := by
    unfold dot
    ring
  rw [hs,dot_row t ht,←mul_assoc,←pow_add]

theorem d_ne (t : k) (ht : t^3+t^2-2*t-1 = 0) : d t ≠ 0 := by
  intro he
  unfold d at he
  have hz : (7:k) = 0 := by linear_combination (6+t-2*t^2)*he-(2*t-5)*ht
  norm_num at hz

omit [CharZero k] in
theorem no_zero (x y z : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0) :
    x*y*z ≠ 0 := by
  intro hz
  apply hh
  unfold klein at hf
  unfold phi6
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · subst x
      simp at hf
      rcases hf with h | h <;> simp [h]
    · subst y
      simp at hf
      rcases hf with h | h <;> simp [h]
  · subst z
    simp at hf
    rcases hf with h | h <;> simp [h]

def IsParam (j s : k) : Prop := (s^2+13*s+49)*(s^2+5*s+1)^3 = j*s

omit [CharZero k] in
theorem param_of_point (x y z j s : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7)
    (hs : s * phi6 x y z = 49 * (x*y*z)^2) : IsParam j s := by
  have hc := covariant_identity x y z hf (no_zero _ _ _ hf hh)
  let h := phi6 x y z
  let b := (x*y*z)^2
  change s*h = 49*b at hs
  have e1 : (s^2+13*s+49)*h^2 = 49*(h^2+13*h*b+49*b^2) := by
    linear_combination (s*h+49*b+13*h)*hs
  have e2 : (s^2+5*s+1)*h^2 = h^2+245*h*b+2401*b^2 := by
    linear_combination (s*h+49*b+5*h)*hs
  unfold IsParam
  apply mul_right_cancel₀ (show h^8 ≠ 0 from pow_ne_zero 8 hh)
  calc
    _ = ((s^2+13*s+49)*h^2)*((s^2+5*s+1)*h^2)^3 := by ring
    _ = 49 * (phi14 x y z ^ 3 * b) := by rw [e1,e2,hc,mul_assoc]
    _ = j*s*h^8 := by
      rw [hj]
      change 49 * (j*h^7*b) = _
      linear_combination -j*h^7*hs

theorem companion (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) :
    IsParam j ((cubic x y z)^2 / phi6 x y z) := by
  refine param_of_point (row t x y z) (row t z x y) (row t y z x) _ _
    ?_ ?_ ?_ ?_
  · rw [klein_row t ht,hf,mul_zero]
  · rw [phi6_row t ht]
    exact mul_ne_zero (pow_ne_zero _ (d_ne t ht)) hh
  · rw [phi14_row t ht,phi6_row t ht,mul_pow,hj]
    ring
  · rw [phi6_row t ht,mul_left_comm,div_mul_cancel₀ _ hh]
    rw [show (49:k) = 7^2 by norm_num,←mul_pow,triple t ht,mul_pow,←pow_mul]

omit [CharZero k] in
set_option maxHeartbeats 1500000 in
theorem diagonal (t : k) (ht : t^7=1) (x y z : k) :
    klein (t*x) (t^4*y) (t^2*z) = klein x y z ∧
    phi6 (t*x) (t^4*y) (t^2*z) = phi6 x y z ∧
    phi14 (t*x) (t^4*y) (t^2*z) = phi14 x y z := by
  refine ⟨?_,?_,?_⟩
  · unfold klein
    linear_combination (t^7*y^3*z + x^3*y + x*z^3 + y^3*z)*ht
  · unfold phi6
    linear_combination (t^14*x*y^5 + t^7*(-5*x^2*y^2*z^2 + x*y^5 + y*z^5) + x^5*z - 5*x^2*y^2*z^2 + x*y^5 +
      y*z^5)*ht
  · unfold phi14
    linear_combination (t^49*y^14 + t^42*(-34*x*y^11*z^2 + y^14) + t^35*(-250*x^4*y^9*z + 375*x^2*y^8*z^4 -
      34*x*y^11*z^2 + y^14 + 18*y^7*z^7) + t^28*(18*x^7*y^7 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z
      - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7)
      + t^21*(375*x^8*y^4*z^2 + 18*x^7*y^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z
      + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
      250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + t^14*(-34*x^11*y^2*z - 250*x^9*y*z^4 +
      375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
      250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 - 34*x^2*y*z^11 -
      34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + t^7*(x^14 - 34*x^11*y^2*z -
      250*x^9*y*z^4 + 375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 -
      126*x^5*y^6*z^3 - 250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 + 375*x^2*y^8*z^4 -
      34*x^2*y*z^11 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14) + x^14 -
      34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 + 18*x^7*y^7 + 18*x^7*z^7 -
      126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 - 250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
      375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 - 250*x*y^4*z^9 + y^14 + 18*y^7*z^7 +
      z^14)*ht

theorem companions [IsAlgClosed k] (x y z j : k) (hf : klein x y z = 0)
    (hh : phi6 x y z ≠ 0) (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7)
    (s : k) (hs : s^7 = 1) :
    IsParam j ((cubic (s*x) (s^4*y) (s^2*z))^2 / phi6 x y z) := by
  let P : k[X] := X^3+X^2-2*X-1
  have hp : P.natDegree = 3 := by unfold P; compute_degree!
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P (degree_ne_of_natDegree_ne (by rw [hp]; decide))
  simp only [IsRoot,P,eval_sub,eval_pow,eval_add,eval_mul,eval_X,eval_ofNat,eval_one] at ht
  obtain ⟨h1,h2,h3⟩ := diagonal s hs x y z
  rw [←h2]
  exact companion t ht _ _ _ _ (h1.trans hf) (by rwa [h2]) (by rwa [h3,h2])

end FctCubeSeven.Octic.Flex
