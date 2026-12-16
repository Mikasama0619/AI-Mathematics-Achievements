import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Source: Klein quartic and covariants of Poonen, Schaefer and Stoll,
sections 4 and 7. The parameter is obtained by taking the ratio of
the first two monomials in the Klein quartic. The factorization below
compares the two degree eight maps before any Galois descent. -/

namespace FctCubeSeven.Octic

open Polynomial

variable {k : Type} [Field k]

def klein (x y z : k) := x^3*y + y^3*z + z^3*x

def phi6 (x y z : k) := x^5*z + y^5*x + z^5*y - 5*x^2*y^2*z^2

def phi14 (x y z : k) :=
  x^14 - 34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 +
  18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
  250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
  375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
  250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14

private def aux (x y z : k) := (x^3*y)^2 + x^3*y*(y^3*z) + (y^3*z)^2

set_option maxHeartbeats 2400000 in
private theorem first_identity (x y z : k) (hf : klein x y z = 0) :
    (phi6 x y z ^ 2 + 13 * phi6 x y z * (x*y*z)^2 + 49 * ((x*y*z)^2)^2) *
      ((x*y*z)^2)^2 = aux x y z ^ 3 := by
  unfold klein at hf
  unfold phi6 aux
  linear_combination (-x^15*y^5 + x^13*y^4*z^3 - 2*x^12*y^7*z + x^10*y^6*z^4 -
    4*x^9*y^9*z^2 + 2*x^8*y^5*z^7 + 5*x^7*y^8*z^5 - 3*x^6*y^11*z^3 +
    2*x^5*y^7*z^8 + x^4*y^10*z^6 - 2*x^3*y^13*z^4 + x^3*y^6*z^11 -
    x^2*y^9*z^9 + x*y^12*z^7 - y^15*z^5) * hf

set_option maxHeartbeats 2400000 in
private theorem second_identity (x y z : k) (hf : klein x y z = 0) :
    phi14 x y z * (x*y*z)^2 = aux x y z *
      (phi6 x y z ^ 2 + 245 * phi6 x y z * (x*y*z)^2 + 2401 * ((x*y*z)^2)^2) := by
  unfold klein at hf
  unfold phi6 phi14 aux
  linear_combination (-270*x^10*y^3*z^3 - 2*x^9*y^6*z + 18*x^8*y^2*z^6 -
    790*x^7*y^5*z^4 - 217*x^6*y^8*z^2 - x^5*y^11 + 409*x^5*y^4*z^7 -
    557*x^4*y^7*z^5 - 269*x^3*y^10*z^3 - 35*x^3*y^3*z^10 -
    215*x^2*y^6*z^8 - 2*x*y^9*z^6 + x*y^2*z^13 - y^5*z^11) * hf

theorem covariant_identity (x y z : k) (hf : klein x y z = 0) (hn : x*y*z ≠ 0) :
    (phi14 x y z)^3 * (x*y*z)^2 =
      (phi6 x y z ^ 2 + 13 * phi6 x y z * (x*y*z)^2 + 49 * ((x*y*z)^2)^2) *
      (phi6 x y z ^ 2 + 245 * phi6 x y z * (x*y*z)^2 + 2401 * ((x*y*z)^2)^2)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hn))
  rw [mul_assoc,← pow_succ',← mul_pow,second_identity x y z hf,mul_pow,
    ← first_identity x y z hf,mul_right_comm]

variable [CharZero k]

theorem recover_j (t j h b u : k) (hb : b ≠ 0)
    (he : (t^2+13*t+49)*(t^2+5*t+1)^3 = j*t) (ht : t*h = 49*b)
    (hu : u^3*b = (h^2+13*h*b+49*b^2)*(h^2+245*h*b+2401*b^2)^3) :
    u^3=j*h^7 := by
  have e₁ : (t^2+13*t+49)*h^2 = 49*(h^2+13*h*b+49*b^2) := by
    linear_combination (t*h+49*b+13*h)*ht
  have e₂ : (t^2+5*t+1)*h^2 = h^2+245*h*b+2401*b^2 := by
    linear_combination (t*h+49*b+5*h)*ht
  apply mul_left_cancel₀ (show 49*b ≠ 0 by exact mul_ne_zero (by norm_num) hb)
  calc
    _ = 49*(u^3*b) := by ring
    _ = ((t^2+13*t+49)*h^2)*((t^2+5*t+1)*h^2)^3 := by
      rw [hu,e₁,e₂,← mul_assoc (49:k)]
    _ = ((t^2+13*t+49)*(t^2+5*t+1)^3)*h^8 := by ring
    _ = _ := by rw [he,← ht]; ring

private theorem ratio_exists [IsAlgClosed k] (t : k) (ht : t ≠ 0) :
    ∃ r : k, r ≠ 0 ∧ r+1 ≠ 0 ∧ t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by
  let p : k[X] := X^3 - C (5+49/t)*X^2 - C (8+49/t)*X - 1
  have hp : p.natDegree = 3 := by unfold p; compute_degree!
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [hp]; decide))
  simp only [IsRoot,p,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_one] at hr
  field_simp at hr
  have he : t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by linear_combination hr
  refine ⟨r,?_,?_,he⟩
  · intro h
    rw [h] at he
    exact ht (by linear_combination -he)
  · intro h
    rw [show r = -1 by linear_combination h] at he
    exact ht (by linear_combination he)

omit [CharZero k] in
private theorem ratio_identity (t r x y z : k)
    (he : t*(r^3-5*r^2-8*r-1) = 49*r*(r+1)) (hA : x^3*y = r*(y^3*z))
    (hf : klein x y z = 0) (hn : x*y*z ≠ 0) :
    t*phi6 x y z = 49*(x*y*z)^2 := by
  let A := x^3*y
  let B := y^3*z
  let D := z^3*x
  have hD : D = -(r+1)*B := by
    unfold klein at hf
    unfold D B
    linear_combination hf-hA
  have hi : phi6 x y z * (x*y*z)^2 = A^2*D+B^2*A+D^2*B-5*(A*B*D) := by
    unfold phi6 A B D
    ring
  have hq : (x*y*z)^2 * (x*y*z)^2 = A*B*D := by unfold A B D; ring
  change A = r*B at hA
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [mul_assoc t,mul_assoc (49:k),hi,hq,hA,hD]
  linear_combination -B^3*he

theorem parameter_lifts [IsAlgClosed k] (t j : k) (ht : t ≠ 0)
    (he : (t^2+13*t+49)*(t^2+5*t+1)^3 = j*t) :
    ∃ x y z : k, x*y*z ≠ 0 ∧ klein x y z = 0 ∧ phi6 x y z ≠ 0 ∧
      t * phi6 x y z = 49 * (x*y*z)^2 ∧ (phi14 x y z)^3 = j * (phi6 x y z)^7 := by
  obtain ⟨r,hr,hs,hi⟩ := ratio_exists t ht
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(r^2*(r+1))) (by decide : 0 < 7)
  have hu' : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at hu
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hr) hs)) hu.symm
  have hf : klein (r*u) r (u^3) = 0 := by
    unfold klein
    linear_combination r*u^3*hu
  have hn : (r*u)*r*u^3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr hu') hr)
    (pow_ne_zero 3 hu')
  have h := ratio_identity t r (r*u) r (u^3) hi (by ring) hf hn
  refine ⟨r*u,r,u^3,hn,hf,?_,h,?_⟩
  · intro h₀
    rw [h₀,mul_zero] at h
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn) h.symm
  · exact recover_j _ _ _ _ _ (pow_ne_zero _ hn) he h (covariant_identity _ _ _ hf hn)

end FctCubeSeven.Octic
