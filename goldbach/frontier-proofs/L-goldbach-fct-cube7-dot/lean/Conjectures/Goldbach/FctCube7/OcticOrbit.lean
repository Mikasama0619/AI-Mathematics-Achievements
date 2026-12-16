import Conjectures.Goldbach.FctCube7.OcticKlein

/- Source: direct geometry of the degree eight cover in
Poonen, Schaefer and Stoll, sections 4 and 7. At fixed parameter,
the seven diagonal scalings and the three cyclic permutations
generate all geometric lifts without assuming any Galois theorem. -/

namespace FctCubeSeven.Octic

variable {k : Type} [Field k]

private def numerator (a b c : k) := a^2*c+b^2*a+c^2*b-5*(a*b*c)

private theorem numerator_eq (x y z : k) :
    numerator (x^3*y) (y^3*z) (z^3*x) = phi6 x y z * (x*y*z)^2 := by
  unfold numerator phi6
  ring

private theorem cross_product (a b c d e f : k)
    (h : a+b+c=0) (h' : d+e+f=0)
    (he : numerator a b c * (d*e*f) = numerator d e f * (a*b*c)) :
    a*e=d*b ∨ b*e=d*c ∨ c*e=d*a := by
  have hd : (a*e-d*b)*(b*e-d*c)*(c*e-d*a) = 0 := by
    rw [show c = -(a+b) by linear_combination h,
      show f = -(d+e) by linear_combination h'] at he
    rw [show c = -(a+b) by linear_combination h]
    unfold numerator at he
    linear_combination -he
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hd

private theorem factors_match (x y z u v w : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (ht : phi6 x y z * (u*v*w)^2 = phi6 u v w * (x*y*z)^2) :
    (x^3*y)*(v^3*w) = (u^3*v)*(y^3*z) ∨
    (y^3*z)*(v^3*w) = (u^3*v)*(z^3*x) ∨
    (z^3*x)*(v^3*w) = (u^3*v)*(x^3*y) := by
  apply cross_product _ _ _ _ _ _ hf hg
  rw [numerator_eq,numerator_eq]
  linear_combination ((x*y*z)^2*(u*v*w)^2)*ht

private theorem multipliers (x y z a b c : k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : klein x y z = 0) (hg : klein (a*x) (b*y) (c*z) = 0)
    (h : (x^3*y)*((b*y)^3*(c*z)) = ((a*x)^3*(b*y))*(y^3*z)) :
    a^3=b^2*c ∧ c^3=a^2*b := by
  unfold klein at hf hg
  have h₁ : a^3=b^2*c := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 hx))
      (mul_ne_zero (pow_ne_zero 4 hy) hz))
    linear_combination -h
  refine ⟨h₁,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hx) (pow_ne_zero 3 hz))
  linear_combination hg - a^3*b*hf + b*y^3*z*h₁

/-- A projective rescaling composed with a diagonal symmetry. -/
def DiagonalOrbit (x y z u v w : k) : Prop :=
  ∃ l d : k, l^7=1 ∧ d ≠ 0 ∧ u=d*(l*x) ∧ v=d*(l^4*y) ∧ w=d*(l^2*z)

private theorem diagonal_lift (x y z u v w : k)
    (hn : x*y*z ≠ 0) (hn' : u*v*w ≠ 0)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (h : (x^3*y)*(v^3*w) = (u^3*v)*(y^3*z)) : DiagonalOrbit x y z u v w := by
  simp only [mul_ne_zero_iff] at hn hn'
  obtain ⟨⟨hx,hy⟩,hz⟩ := hn
  obtain ⟨⟨hu,hv⟩,hw⟩ := hn'
  let a := u/x
  let b := v/y
  let c := w/z
  have ha := div_ne_zero hu hx
  have hb := div_ne_zero hv hy
  have hc := div_ne_zero hw hz
  have hu' : u=a*x := (div_mul_cancel₀ _ hx).symm
  have hv' : v=b*y := (div_mul_cancel₀ _ hy).symm
  have hw' : w=c*z := (div_mul_cancel₀ _ hz).symm
  rw [hu',hv',hw'] at hg h
  obtain ⟨h₁,h₂⟩ := multipliers x y z a b c hx hy hz ha hb hf hg h
  let l := c/a
  have hl : l ≠ 0 := div_ne_zero hc ha
  have hlc : c=l*a := (div_mul_cancel₀ _ ha).symm
  have hlb : b=l^3*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [hlc] at h₂
    linear_combination -h₂
  refine ⟨l,a/l,?_,div_ne_zero ha hl,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    rw [hlb,hlc] at h₁
    linear_combination -h₁
  · rw [hu']
    field_simp
  · rw [hv',hlb]
    field_simp
  · rw [hw',hlc]
    field_simp

theorem same_triangle_orbit (x y z u v w : k)
    (hn : x*y*z ≠ 0) (hn' : u*v*w ≠ 0)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (ht : phi6 x y z * (u*v*w)^2 = phi6 u v w * (x*y*z)^2) :
    DiagonalOrbit x y z u v w ∨ DiagonalOrbit y z x u v w ∨ DiagonalOrbit z x y u v w := by
  rcases factors_match x y z u v w hf hg ht with h|h|h
  · exact Or.inl (diagonal_lift x y z u v w hn hn' hf hg h)
  · refine Or.inr (Or.inl (diagonal_lift y z x u v w ?_ hn' ?_ hg h))
    · rwa [show y*z*x=x*y*z by ring]
    · unfold klein at hf ⊢
      linear_combination hf
  · refine Or.inr (Or.inr (diagonal_lift z x y u v w ?_ hn' ?_ hg h))
    · rwa [show z*x*y=x*y*z by ring]
    · unfold klein at hf ⊢
      linear_combination hf

end FctCubeSeven.Octic
