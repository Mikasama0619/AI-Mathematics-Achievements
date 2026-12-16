import Conjectures.Goldbach.FctCube7.OcticFlex

/- Source: the degree eight cover of the Klein quartic in
Poonen, Schaefer and Stoll. The involution exchanging the
coordinate triangle and its first companion also sends label
one to label five in the additive indexing modulo seven. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

def label (s x y z : k) := cubic (s*x) (s^4*y) (s^2*z)

theorem label_one (x y z : k) : label 1 x y z = cubic x y z := by
  simp [label]

theorem label_mul (s l x y z : k) : label s (l*x) (l^4*y) (l^2*z) = label (s*l) x y z := by
  simp only [label,mul_pow,mul_assoc]

theorem label_scale (s a x y z : k) : label s (a*x) (a*y) (a*z) = a^3*label s x y z := by
  unfold label cubic
  ring

theorem label_cycle (s x y z : k) (hs : s^7=1) : label s y z x = label (s^2) x y z := by
  have h₈ : (s^2)^4 = s := by rw [←pow_mul,show 2*4=7+1 by rfl,pow_succ,hs,one_mul]
  have h₄ : (s^2)^2 = s^4 := by ring
  unfold label
  rw [h₈,h₄]
  unfold cubic
  ring

private def blend (a b c e f g x y z : k) :=
  a*(2*y*z^2)+b*(2*x*y^2)+c*(y^2*z-x^3)+e*(2*z*x^2)+f*(z^2*x-y^3)+g*(x^2*y-z^3)+x*y*z

private theorem blend_eq (s x y z : k) (hs : s^7=1) :
    label s x y z = blend s (s^2) (s^3) (s^4) (s^5) (s^6) x y z := by
  unfold label cubic blend
  linear_combination (-s^5*y^3+s^3*y^2*z+2*(s^2*x*y^2+s*y*z^2)+x*y*z)*hs

private theorem blend_five (s x y z : k) (hs : s^7=1) :
    label (s^5) x y z = blend (s^5) (s^3) s (s^6) (s^4) (s^2) x y z := by
  have h : ∀ n m : ℕ, s^(7*n+m) = s^m := fun n m => by
    rw [pow_add,pow_mul,hs,one_pow,one_mul]
  rw [blend_eq _ _ _ _ (by rw [← pow_mul,Nat.mul_comm,pow_mul,hs,one_pow])]
  simp only [←pow_mul]
  rw [show s^(5*2)=s^3 from h 1 3,show s^(5*3)=s by simpa only [pow_one] using h 2 1,
    show s^(5*4)=s^6 from h 2 6,show s^(5*5)=s^4 from h 3 4,show s^(5*6)=s^2 from h 4 2]

theorem row_parameter (s : k) (hs : s^7=1) (hn : s ≠ 1) :
    (s+s^6)^3+(s+s^6)^2-2*(s+s^6)-1=0 := by
  have h : s*s+s^6*s-s^2-1 = 0 := by linear_combination hs
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  apply mul_left_cancel₀ (pow_ne_zero 3 (show s ≠ 0 by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at hs
    exact zero_ne_one hs))
  generalize ht : s+s^6 = t
  have he : s*t-s^2-1 = 0 := by rw [← ht]; linear_combination h
  linear_combination hs + (s-1)*(s^4+s^3*t+s^3+s^2*t^2+s^2*t+s*t+s+1)*he

set_option maxHeartbeats 5200000 in
private theorem row_blend (s t x y z : k) (ht : t^3+t^2-2*t-1=0) :
    blend (t^2-1-t*s) ((t^2-1)*s-t) s (t-s) ((1-t^2)*(s+1)) (t*s-1)
      (row t x y z) (row t z x y) (row t y z x) =
    -(d t)^3*blend s (t*s-1) ((t^2-1)*s-t) ((1-t^2)*(s+1)) (t^2-1-t*s) (t-s) x y z := by
  unfold blend row d
  linear_combination (-6*s*x^3 + 8*s*x^2*y - 10*s*x^2*z + 4*s*x*y*z + 6*s*x*z^2 + 10*s*y^2*z - 8*s*y*z^2 - 4*s*z^3 +
    t^5*(s*x^3 + 3*s*x^2*z - s*y^3 - 3*s*y^2*z - 2*x^2*y + 3*x^2*z - x*z^2) + t^4*(-3*s*x^3 +
    s*x^2*y - 9*s*x^2*z + s*x*y^2 + 4*s*x*y*z - s*x*z^2 + 2*s*y^3 + 6*s*y^2*z - s*y*z^2 + x^3 -
    9*x^2*z + 3*x*y^2 + 4*x*y*z - 3*y^3 + 3*y^2*z + z^3) + t^3*(-2*s*x^3 - 3*s*x^2*y - 2*s*x^2*z
    + 2*s*x*y^2 - 8*s*x*y*z + s*x*z^2 + 3*s*y^3 + 5*s*y^2*z + 3*s*y*z^2 + s*z^3 + 4*x^2*y + x^2*z
    + 3*x*y^2 - 6*x*y*z + 2*x*z^2 + y^3 - 3*y^2*z - y*z^2 - z^3) + t^2*(9*s*x^3 - 4*s*x^2*y +
    19*s*x^2*z - 5*s*x*y^2 - 6*s*x*y*z - s*x*z^2 - 4*s*y^3 - 13*s*y^2*z + 4*s*y*z^2 + s*z^3 -
    4*x^2*y + 24*x^2*z - 9*x*y^2 - x*y*z - 8*x*z^2 + 7*y^3 - 6*y^2*z - 3*y*z^2) + t*(s*x^3 +
    8*s*x^2*y - s*x^2*z - 6*s*x*y^2 + 10*s*x*y*z + 3*s*x*z^2 - 4*s*y^3 + s*y^2*z - 8*s*y*z^2 -
    4*s*z^3 - 4*x^3 - 2*x^2*y - 2*x^2*z + x*y*z - x*z^2 - 2*y^3 + 6*y^2*z - y*z^2 + 5*z^3) -
    2*x^3 - 3*x^2*y - 15*x^2*z + 15*x*y^2 - 6*x*y*z + 9*x*z^2 - 6*y^3 + 3*y^2*z + 3*y*z^2 + 2*z^3)*ht

theorem row_switch (s t x y z : k) (hs : s^7=1)
    (ht : t^3+t^2-2*t-1=0) (hst : t=s+s^6) :
    label (s^5) (row t x y z) (row t z x y) (row t y z x) =
    -(d t)^3*label s x y z := by
  have e₂ : s^2 = t*s-1 := by rw [hst]; linear_combination -hs
  have e₃ : s^3 = (t^2-1)*s-t := by linear_combination (s+t)*e₂
  have e₄ : s^4 = (1-t^2)*(s+1) := by
    linear_combination s*e₃+(t^2-1)*e₂+s*ht
  have e₅ : s^5 = t^2-1-t*s := by
    linear_combination s*e₄+(1-t^2)*e₂-s*ht
  have e₆ : s^6 = t-s := by linear_combination -hst
  rw [blend_five s _ _ _ hs,blend_eq s _ _ _ hs,e₂,e₃,e₄,e₅,e₆]
  exact row_blend s t x y z ht

end FctCubeSeven.Octic.Flex
