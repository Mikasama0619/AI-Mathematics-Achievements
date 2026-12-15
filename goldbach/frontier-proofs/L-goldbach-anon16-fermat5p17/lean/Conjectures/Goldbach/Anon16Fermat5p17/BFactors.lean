import Conjectures.Goldbach.Anon16Fermat5p17.BLucas
import Conjectures.Goldbach.Anon16Fermat5p17.BClass

/- Adapted from Goldbach Anon16Fermat5p13 BFactors at f3ac09af5d4b. -/
noncomputable section
namespace F517Real

def Kap : R := lam^7-7*lam^6+26*lam^5-55*lam^4+66*lam^3-42*lam^2+12*lam-1

def Q (b d : R) : R :=
  b^8+12*lam*b^7*d+42*lam^2*b^6*d^2+66*lam^3*b^5*d^3+
  55*lam^4*b^4*d^4+26*lam^5*b^3*d^5+7*lam^6*b^2*d^6+lam^7*b*d^7+Kap*d^8

def D (c : R) : R :=
  -8*c^7+84*lam*c^6-252*lam^2*c^5+330*lam^3*c^4-220*lam^4*c^3+
  78*lam^5*c^2-14*lam^6*c+lam^7

theorem Q_id (b d : R) : H b (lam*d)=17*Q b d := by
  unfold H Q Kap
  linear_combination d^8*lam_eq

theorem Q_coprime {b d z : R} (hc : IsCoprime z b) (hd : z ∣ d) :
    IsCoprime z (Q b d) := by
  obtain ⟨e,rfl⟩ := hd
  rw [show Q b (z*e)=b^8+z*(e*(12*lam*b^7+42*lam^2*b^6*(z*e)+66*lam^3*b^5*(z*e)^2+
      55*lam^4*b^4*(z*e)^3+26*lam^5*b^3*(z*e)^4+7*lam^6*b^2*(z*e)^5+
      lam^7*b*(z*e)^6+Kap*(z*e)^7)) by unfold Q; ring]
  exact hc.pow_right.add_mul_left_right _

def c2 : R := lam^7-13*lam^6+67*lam^5-174*lam^4+239*lam^3-166*lam^2+50*lam-4

theorem c2inv : c2*(4-lam)=1 := by unfold c2; linear_combination -lam_eq

theorem c2diff : IsUnit (1-c2) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-lam^7+14*lam^6-77*lam^5+211*lam^4-302*lam^3+216*lam^2-66*lam+7,?_⟩
  unfold c2
  linear_combination (lam^6-10*lam^5+37*lam^4-63*lam^3+50*lam^2-16*lam+2)*lam_eq

theorem Q_root1 : Q (-1) 1=0 ∧ IsUnit (D 1) := by
  constructor
  · unfold Q Kap; ring
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨lam^7-15*lam^6+90*lam^5-275*lam^4+450*lam^3-378*lam^2+140*lam-15,?_⟩
    unfold D
    linear_combination (lam^6-12*lam^5+55*lam^4-120*lam^3+126*lam^2-56*lam+7)*lam_eq

private theorem c2prod (i j : ℕ) :
    c2^i*(4-lam)^(i+j)=(4-lam)^j := by
  rw [pow_add,←mul_assoc,←mul_pow,c2inv,one_pow,one_mul]

set_option maxHeartbeats 1500000 in
theorem Q_root2 : Q (-c2) 1=0 ∧ IsUnit (D c2) := by
  have h : 4-lam ≠ 0 := fun hh => one_ne_zero (by rw [← c2inv,hh,mul_zero])
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 8 h)
    have hs : Q (-c2) 1*(4-lam)^8 = 1-12*lam*(4-lam)+42*lam^2*(4-lam)^2-
        66*lam^3*(4-lam)^3+55*lam^4*(4-lam)^4-26*lam^5*(4-lam)^5+
        7*lam^6*(4-lam)^6-lam^7*(4-lam)^7+Kap*(4-lam)^8 := by
      unfold Q
      linear_combination c2prod 8 0 - 12*lam*c2prod 7 1 + 42*lam^2*c2prod 6 2 -
        66*lam^3*c2prod 5 3 + 55*lam^4*c2prod 4 4 - 26*lam^5*c2prod 3 5 +
        7*lam^6*c2prod 2 6 - lam^7*c2prod 1 7
    rw [hs,zero_mul]
    unfold Kap
    linear_combination
      (lam^7-21*lam^6+194*lam^5-1025*lam^4+3346*lam^3-6734*lam^2+7708*lam-3855)*lam_eq
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨(4-lam)^7*(2-lam),?_⟩
    have hs : D c2*(4-lam)^7 = -8+84*lam*(4-lam)-252*lam^2*(4-lam)^2+
        330*lam^3*(4-lam)^3-220*lam^4*(4-lam)^4+78*lam^5*(4-lam)^5-
        14*lam^6*(4-lam)^6+lam^7*(4-lam)^7 := by
      unfold D
      linear_combination -8*c2prod 7 0 + 84*lam*c2prod 6 1 - 252*lam^2*c2prod 5 2 +
        330*lam^3*c2prod 4 3 - 220*lam^4*c2prod 3 4 + 78*lam^5*c2prod 2 5 -
        14*lam^6*c2prod 1 6
    rw [←mul_assoc,hs]
    linear_combination (lam^7-13*lam^6+66*lam^5-165*lam^4+210*lam^3-126*lam^2+28*lam-1)*lam_eq

set_option maxHeartbeats 2500000 in
theorem Q_factor {b d c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) (hb : IsCoprime b d) :
    ∃ z : R, Q b d = (b+c*d)*z ∧ IsCoprime (b+c*d) z := by
  let t := b+c*d
  let w := t^6 + (12*lam-8*c)*t^5*d + (28*c^2-84*lam*c+42*lam^2)*t^4*d^2 +
    (-56*c^3+252*lam*c^2-252*lam^2*c+66*lam^3)*t^3*d^3 +
    (70*c^4-420*lam*c^3+630*lam^2*c^2-330*lam^3*c+55*lam^4)*t^2*d^4 +
    (-56*c^5+420*lam*c^4-840*lam^2*c^3+660*lam^3*c^2-220*lam^4*c+26*lam^5)*t*d^5 +
    (28*c^6-252*lam*c^5+630*lam^2*c^4-660*lam^3*c^3+330*lam^4*c^2-78*lam^5*c+7*lam^6)*d^6
  refine ⟨D c*d^7+t*w,?_,?_⟩
  · have h0 := hc.1
    unfold w t Q D
    unfold Q at h0
    linear_combination d^8*h0
  · have h1 : IsCoprime t d := hb.add_mul_right_left _
    have h2 : IsCoprime t (D c) := by
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hc.2
      exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,hv]⟩
    exact (h2.mul_right h1.pow_right).add_mul_left_right _

theorem Q_extract {b d z : R} (hb : IsCoprime b d) (hz : Associated (z^17) (Q b d))
    {c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) : ∃ x : R, Associated (x^17) (b+c*d) := by
  let _ := pid
  obtain ⟨k,hk,hcp⟩ := Q_factor hc hb
  rw [hk] at hz
  exact exists_associated_pow_of_associated_pow_mul hcp hz

end F517Real
