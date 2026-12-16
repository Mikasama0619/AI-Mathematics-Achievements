import Conjectures.Goldbach.FctCube7.OcticLabels
import Conjectures.Goldbach.FctCube7.OcticAway

/- Source: unramified fibers of the level seven Klein quartic
in Poonen, Schaefer and Stoll, sections 4 and 7. The involution
and diagonal action reduce any collision of two labels to a
collision of the coordinate triangle and its first companion. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k] [CharZero k]

theorem separated (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) :
    label s x y z ^ 2 ≠ 49 * (x*y*z)^2 := by
  obtain ⟨f,h,g⟩ := diagonal s hs x y z
  have he : (s*x)*(s^4*y)*(s^2*z) = x*y*z := by
    linear_combination (x*y*z)*hs
  have hu := away (s*x) (s^4*y) (s^2*z) j (f.trans hf) (by rwa [h])
    (by rw [g,h,hj]) hj0 hj1
  rw [he] at hu
  exact hu

theorem companion_ne_triangle (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) :
    companionValue s x y z ≠ triangleValue x y z := by
  unfold companionValue triangleValue
  exact fun he => separated x y z j hf hh hj hj0 hj1 s hs ((div_left_inj₀ hh).mp he)

private theorem second_separated (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) (hs' : s ≠ 1) :
    companionValue s x y z ≠ companionValue 1 x y z := by
  let t := s+s^6
  have ht : t^3+t^2-2*t-1=0 := row_parameter s hs hs'
  have h₁ : klein (row t x y z) (row t z x y) (row t y z x) = 0 := by
    rw [klein_row t ht,hf,mul_zero]
  have h₂ : phi6 (row t x y z) (row t z x y) (row t y z x) ≠ 0 := by
    rw [phi6_row t ht]
    exact mul_ne_zero (pow_ne_zero _ (d_ne t ht)) hh
  have h₃ : phi14 (row t x y z) (row t z x y) (row t y z x)^3 =
      j*phi6 (row t x y z) (row t z x y) (row t y z x)^7 := by
    rw [phi14_row t ht,phi6_row t ht,mul_pow,hj]
    ring
  have h₅ : (s^5)^7=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]
  intro he
  unfold companionValue at he
  rw [label_one,div_left_inj₀ hh] at he
  apply separated _ _ _ j h₁ h₂ h₃ hj0 hj1 _ h₅
  rw [row_switch s t x y z hs ht rfl,show (49:k)=7^2 by norm_num,←mul_pow,
    triple t ht,mul_pow,he,mul_pow,neg_sq]

theorem companion_inj (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s t : k) (hs : s^7=1) (ht : t^7=1)
    (he : companionValue s x y z = companionValue t x y z) : s=t := by
  have ht' : t ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at ht
    exact zero_ne_one ht
  by_contra hst
  obtain ⟨f,h,g⟩ := diagonal t ht x y z
  apply second_separated (t*x) (t^4*y) (t^2*z) j (f.trans hf) (by rwa [h])
    (by rw [g,h,hj]) hj0 hj1 (s/t) (by rw [div_pow,hs,ht,div_one])
    (fun h' => hst ((div_eq_one_iff_eq ht').mp h'))
  rw [value_mul _ _ _ _ _ ht,value_mul _ _ _ _ _ ht,one_mul,div_mul_cancel₀ _ ht',he]

theorem unique_lift (x y z u v w j : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (ht : triangleValue u v w = triangleValue x y z)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z :=
  rigid_point _ _ _ _ _ _ hf hg hh hi (companion_inj _ _ _ _ hf hh hj hj0 hj1)
    ht h₁ a ha ha' h₂

end FctCubeSeven.Octic.Flex
