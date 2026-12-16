import Conjectures.Goldbach.FctCube7.OcticFlex

/-!
A collision with the coordinate flex triangle is a branch point.
Using elementary symmetric functions and the alternating cubic,
the two collision signs force the quadratics over zero or the
quartic over 1728 respectively. The certificates are homogeneous
identities for the degree eight parameter in Poonen, Schaefer
and Stoll, section 7.
-/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

private def disc (u v p : k) := u^2*v^2-4*v^3-4*u^3*p-27*p^2+18*u*v*p
private def first (u v p w : k) := -p*u+u^2*v-2*v^2-u*w
private def second (u v p w : k) :=
  -13*p^2-p*u^3+7*p*u*v+u^4*v-4*u^2*v^2+2*v^3+(p+u^3-2*u*v)*w

set_option maxHeartbeats 1000000 in
private theorem symmetric (x y z : k) :
    let u := x+y+z
    let v := x*y+y*z+z*x
    let p := x*y*z
    let w := (x-y)*(y-z)*(z-x)
    w^2 = disc u v p ∧ 2*klein x y z = first u v p w ∧
    2*phi6 x y z = second u v p w ∧ 2*cubic x y z = -13*p-2*u^3+9*u*v+w := by
  dsimp only
  unfold disc first second klein phi6 cubic
  refine ⟨?_,?_,?_,?_⟩ <;> ring

variable [CharZero k]

set_option maxHeartbeats 5000000 in
private theorem over_zero (u v p w h : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : w = -p + 2*u^3 - 9*u*v) :
    h^2+245*h*p^2+2401*(p^2)^2 = 0 := by
  subst w
  unfold disc at hw
  unfold first at hf
  unfold second at hh
  have hA : -2*(u^4 - 5*u^2*v + v^2) = 0 := by linear_combination hf
  have hC : 4*(7*p^2 + u^6 - 9*u^4*v + 20*u^2*v^2 + v^3) = 0 := by linear_combination hw
  have hH : 2*(h + 7*p^2 - u^6 + 6*u^4*v - 7*u^2*v^2 - v^3) = 0 := by linear_combination hh
  apply mul_left_cancel₀ (show (8 : k) ≠ 0 by norm_num)
  rw [mul_zero]
  linear_combination
    (90*h*u^2 - 372*h*v + 784*p^2*u^2 - 4018*p^2*v - 56*u^2*v^3 + 238*v^4)*hA +
    (47*h + 539*p^2 + 49*u^2*v^2 - 112*v^3)*hC +
    (4*h + 294*p^2 + 98*u^2*v^2 - 462*v^3)*hH

set_option maxHeartbeats 5000000 in
private theorem over_special (u v p w h : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : w = 27*p + 2*u^3 - 9*u*v) :
    (49*p^2)^4+14*(49*p^2)^3*h+63*(49*p^2)^2*h^2+70*(49*p^2)*h^3-7*h^4 = 0 := by
  subst w
  unfold disc at hw
  unfold first at hf
  unfold second at hh
  have hA : -2*(14*p*u + u^4 - 5*u^2*v + v^2) = 0 := by linear_combination hf
  have hC : 4*(189*p^2 + 28*p*u^3 - 126*p*u*v + u^6 - 9*u^4*v + 20*u^2*v^2 + v^3) = 0 := by linear_combination hw
  have hH : 2*(h - 7*p^2 - 14*p*u^3 + 28*p*u*v - u^6 + 6*u^4*v - 7*u^2*v^2 - v^3) = 0 := by linear_combination hh
  apply mul_left_cancel₀ (show (1840 : k) ≠ 0 by norm_num)
  rw [mul_zero]
  linear_combination
    (-330984*h^3*u^2 + 1343256*h^3*v + 3767792*h^2*p^2*u^2 - 230731424*h^2*p^2*v -
        15334060*h^2*p*u^3*v + 60975600*h^2*p*u*v^2 + 435778*h^2*u^2*v^3 - 1951736*h^2*v^4
        + 289835784*h*p^4*u^2 - 8424811864*h*p^4*v - 563093692*h*p^3*u^3*v +
        2295980652*h*p^3*u*v^2 - 60551428*h*p^2*u^2*v^3 + 1486065462*h*p^2*v^4 +
        90477128*h*p*u^3*v^4 - 372392860*h*p*u*v^5 + 5954454*h*u^2*v^6 - 24588702*h*v^7 +
        757659560*p^6*u^2 - 20480337920*p^6*v - 1302206360*p^5*u^3*v +
        4794364820*p^5*u*v^2 - 1425905880*p^4*u^2*v^3 + 36555225000*p^4*v^4 +
        2424961980*p^3*u^3*v^4 - 10214910440*p^3*u*v^5 + 163748200*p^2*u^2*v^6 -
        2584988630*p^2*v^7 - 155029140*p*u^3*v^7 + 662223240*p*u*v^8 - 3827880*u^2*v^9 +
        16268490*v^10)*hA +
    (-168712*h^3 + 2258172*h^2*p^2 + 2361968*h^2*p*u^3 - 12345886*h^2*p*u*v -
        171932*h^2*u^2*v^2 + 539213*h^2*v^3 + 1453144*h*p^4 + 1453144*h*p^3*u^3 -
        293129760*h*p^3*u*v - 405720*h*p^2*u^2*v^2 - 33663091*h*p^2*v^3 -
        12718804*h*p*u^3*v^3 + 68990404*h*p*u*v^4 + 172809*h*u^2*v^5 + 2817693*h*v^6 -
        704381370*p^5*u*v - 26218920*p^4*u^2*v^2 - 27899620*p^4*v^3 + 1239276150*p^3*u*v^4
        - 12653270*p^2*u^2*v^5 + 103086935*p^2*v^6 - 68901840*p*u*v^7 + 3349395*u^2*v^8 -
        7655760*v^9)*hC +
    (-6440*h^3 + 66883656*h^2*p^2 + 4723936*h^2*p*u^3 - 23529520*h^2*p*u*v - 343864*h^2*u^2*v^2
        + 1674240*h^2*v^3 - 246241464*h*p^4 + 2906288*h*p^3*u^3 - 31884692*h*p^3*u*v -
        811440*h*p^2*u^2*v^2 - 360466946*h*p^2*v^3 - 25437608*h*p*u^3*v^3 +
        123816504*h*p*u*v^4 + 345618*h*u^2*v^5 - 1355922*h*v^6 - 757659560*p^6 -
        106556380*p^5*u*v - 52437840*p^4*u^2*v^2 + 1527420160*p^4*v^3 + 53590320*p^3*u*v^4
        - 25306540*p^2*u^2*v^5 + 118345290*p^2*v^6 + 17225460*p*u*v^7 + 6698790*u^2*v^8 -
        31580010*v^9)*hH

private theorem exclude (u v p w h q j t : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : 2*q = -13*p-2*u^3+9*u*v+w)
    (hn : h ≠ 0) (ht : t*h = 49*p^2) (he : IsParam j t)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) : q^2 ≠ 49*p^2 := by
  unfold IsParam at he
  have htn : t ≠ 0 := by
    intro hx
    rw [hx] at he
    norm_num at he
  intro hx
  rw [show (49:k) = 7^2 by norm_num,←mul_pow] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hq | hq
  · have hb := over_special u v p w h hw hf hh (by linear_combination 2*hq - hc)
    have hs : t^4+14*t^3+63*t^2+70*t-7 = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 hn)
      rw [zero_mul]
      calc
        _ = (t*h)^4+14*(t*h)^3*h+63*(t*h)^2*h^2+70*(t*h)*h^3-7*h^4 := by ring
        _ = 0 := by rw [ht]; exact hb
    apply hj1
    apply mul_right_cancel₀ htn
    calc
      j*t = (t^2+13*t+49)*(t^2+5*t+1)^3 := he.symm
      _ = 1728*t+(t^4+14*t^3+63*t^2+70*t-7)^2 := by ring
      _ = 1728*t := by rw [hs]; ring
  · have hb := over_zero u v p w h hw hf hh (by linear_combination 2*hq - hc)
    have hs : t^2+5*t+1 = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [zero_mul]
      linear_combination (t*h+49*p^2+5*h)*ht + hb
    exact mul_ne_zero hj0 htn (he.symm.trans (by rw [hs]; ring))

theorem away (x y z j : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    (cubic x y z)^2 ≠ 49*(x*y*z)^2 := by
  obtain ⟨hw,hf',hh',hc⟩ := symmetric x y z
  have ht := div_mul_cancel₀ (49*(x*y*z)^2) hh
  exact exclude _ _ _ _ _ _ _ _ hw (hf'.symm.trans (by rw [hf,mul_zero])) hh' hc
    hh ht (param_of_point x y z j _ hf hh hj ht) hj0 hj1

end FctCubeSeven.Octic.Flex
