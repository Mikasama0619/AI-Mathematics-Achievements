import Conjectures.Goldbach.FctCube7.OcticPermutation
import Conjectures.Goldbach.FctCube7.OcticOrbit

/- Source: geometric level seven descent of Poonen, Schaefer
and Stoll, sections 5 and 7. For an unramified fiber, one
coordinate triangle and two ordered companions rigidify a point.
This argument uses the actual rational covariant expressions. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

def companionValue (s x y z : k) := (label s x y z)^2 / phi6 x y z

def triangleValue (x y z : k) := 49*(x*y*z)^2 / phi6 x y z

theorem value_mul (s l x y z : k) (hl : l^7=1) :
    companionValue s (l*x) (l^4*y) (l^2*z) = companionValue (s*l) x y z := by
  unfold companionValue
  rw [label_mul,(diagonal l hl x y z).2.1]

theorem value_cycle (s x y z : k) (hs : s^7=1) :
    companionValue s y z x = companionValue (s^2) x y z := by
  unfold companionValue
  rw [label_cycle s x y z hs]
  congr 1
  unfold phi6
  ring

theorem value_scale (s a x y z : k) (ha : a ≠ 0) :
    companionValue s (a*x) (a*y) (a*z) = companionValue s x y z := by
  have he : phi6 (a*x) (a*y) (a*z) = a^6*phi6 x y z := by unfold phi6; ring
  unfold companionValue
  rw [he,label_scale,mul_pow,←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ha)

private theorem powers (s : k) (hs : s^7=1) (n : ℕ) : (s^n)^7 = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]

private theorem rigidity (x y z u v w : k)
    (hsep : ∀ a b : k, a^7=1 → b^7=1 →
      companionValue a x y z = companionValue b x y z → a=b)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z)
    (h : DiagonalOrbit x y z u v w ∨ DiagonalOrbit y z x u v w ∨ DiagonalOrbit z x y u v w) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z := by
  have h₀ : a ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at ha
    exact zero_ne_one ha
  have hc : a^2 ≠ a := by
    intro he
    exact ha' (mul_left_cancel₀ h₀ (by rw [←pow_two,he,mul_one]))
  have hd : (a^2)^2 ≠ a := by
    intro he
    apply hc
    calc
      a^2 = ((a^2)^2)^2 := by rw [he]
      _ = a^8 := by ring
      _ = a := by rw [show (8:ℕ)=7+1 by rfl,pow_succ,ha,one_mul]
  rcases h with ⟨l,r,hl,hr,rfl,rfl,rfl⟩|⟨l,r,hl,hr,rfl,rfl,rfl⟩|⟨l,r,hl,hr,rfl,rfl,rfl⟩
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul] at h₁
    have hl₁ := hsep _ _ hl (one_pow 7) h₁
    subst l
    exact ⟨r,hr,by simp,by simp,by simp⟩
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul,value_cycle _ _ _ _ hl] at h₁
    have hl₁ := hsep _ _ (powers _ hl 2) (one_pow 7) h₁
    rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,
      value_cycle _ _ _ _ (by rw [mul_pow,ha,hl,one_mul]),mul_pow,hl₁,mul_one] at h₂
    exact (hc (hsep _ _ (powers _ ha 2) ha h₂)).elim
  · rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,one_mul,value_cycle _ _ _ _ hl,
      value_cycle _ _ _ _ (powers _ hl 2)] at h₁
    have hl₁ := hsep _ _ (powers _ (powers _ hl 2) 2) (one_pow 7) h₁
    have hp : (a*l)^7 = 1 := by rw [mul_pow,ha,hl,one_mul]
    rw [value_scale _ _ _ _ _ hr,value_mul _ _ _ _ _ hl,
      value_cycle _ _ _ _ hp,value_cycle _ _ _ _ (powers _ hp 2),mul_pow,mul_pow,hl₁,mul_one] at h₂
    exact (hd (hsep _ _ (powers _ (powers _ ha 2) 2) ha h₂)).elim

variable [CharZero k]

theorem rigid_point (x y z u v w : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (hsep : ∀ a b : k, a^7=1 → b^7=1 →
      companionValue a x y z = companionValue b x y z → a=b)
    (ht : triangleValue u v w = triangleValue x y z)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z := by
  unfold triangleValue at ht
  rw [div_eq_div_iff hi hh] at ht
  apply rigidity _ _ _ _ _ _ hsep h₁ a ha ha' h₂
  apply same_triangle_orbit _ _ _ _ _ _ (no_zero x y z hf hh) (no_zero u v w hg hi) hf hg
  apply mul_left_cancel₀ (show (49:k) ≠ 0 by norm_num)
  linear_combination ht

end FctCubeSeven.Octic.Flex
