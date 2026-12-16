import Conjectures.Goldbach.FctCube7.OcticAction
import Conjectures.Goldbach.FctCube7.OcticFiber

/-!
The nonaffine generator of the projective group on the eight
triangles. The real cubic involution induces inversion followed
by multiplication by five. Its determinant after normalization
is minus one; the three even covariants are unchanged.
Source: the Klein quartic action of Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.Octic.Flex
open Matrix

variable {k : Type} [Field k]

def reverseIndex : Idx → Idx
  | none => some 0
  | some i => if i = 0 then none else some (5*i^5)

def rawM (t : k) : Matrix (Fin 3) (Fin 3) k :=
  !![1,t,1-t^2; t,1-t^2,1; 1-t^2,1,t]

def reflectionM (t : k) := (d t)⁻¹ • rawM t

theorem raw_vec (t : k) (v : Fin 3 → k) :
    rawM t *ᵥ v =
      ![row t (v 0) (v 1) (v 2),row t (v 2) (v 0) (v 1),row t (v 1) (v 2) (v 0)] := by
  ext i
  fin_cases i <;> simp [rawM,row,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem raw_det (t : k) (ht : t^3+t^2-2*t-1 = 0) : (rawM t).det = -(d t)^3 := by
  simp [det_fin_three,rawM,d]
  linear_combination (3*t^2-3*t-6)*ht

theorem square_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    row t (row t x y z) (row t z x y) (row t y z x) = (d t)^2*x := by
  unfold row d
  linear_combination (2*x-y-z)*ht

theorem triangle_scale (a x y z : k) (ha : a ≠ 0) :
    triangleValue (a*x) (a*y) (a*z) = triangleValue x y z := by
  have hf : phi6 (a*x) (a*y) (a*z) = a^6 * phi6 x y z := by unfold phi6; ring
  have hb : 49*((a*x)*(a*y)*(a*z))^2 = a^6 * (49*(x*y*z)^2) := by ring
  unfold triangleValue
  rw [hf,hb]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ha)

theorem label_scale_all (ζ a : k) (v : Fin 3 → k) (i : Idx) (ha : a ≠ 0) :
    atLabel ζ (a • v) i = atLabel ζ v i := by
  cases i with
  | none => exact triangle_scale a _ _ _ ha
  | some i => exact value_scale _ a _ _ _ ha

private def Switch (t a b : k) : Prop :=
  ∀ x y z, companionValue a (row t x y z) (row t z x y) (row t y z x) =
    companionValue b x y z

private theorem switch_sq (t a b : k) (ha : a^7=1) (hb : b^7=1) (h : Switch t a b) :
    Switch t (a^2) (b^4) := by
  intro x y z
  rw [← value_cycle _ _ _ _ ha,h,value_cycle _ _ _ _ hb,
    value_cycle _ _ _ _ (pow_seven _ hb 2),←pow_mul]

variable [CharZero k]

theorem reverse_zero (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    companionValue 1 (row t x y z) (row t z x y) (row t y z x) = triangleValue x y z := by
  rw [← triangle_row t _ _ _ ht,square_row t ht,square_row t ht,square_row t ht]
  exact triangle_scale _ _ _ _ (pow_ne_zero _ (d_ne t ht))

private theorem switch_reverse (t a b : k) (ht : t^3+t^2-2*t-1 = 0) (h : Switch t a b) :
    Switch t b a := by
  intro x y z
  rw [← h,square_row t ht,square_row t ht,square_row t ht]
  exact value_scale _ _ _ _ _ (pow_ne_zero _ (d_ne t ht))

private theorem switch_one (ζ t : k) (hζ : ζ^7=1)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^5) ζ := by
  intro x y z
  unfold companionValue
  rw [row_switch ζ t x y z hζ ht he,phi6_row t ht,mul_pow,neg_sq,←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 (d_ne t ht))

omit [CharZero k] in
private theorem at_vec_some (ζ x y z : k) (i : ZMod 7) (n : ℕ) (hi : i.val=n) :
    atLabel ζ ![x,y,z] (some i) = companionValue (ζ^n) x y z := by
  rw [atLabel,hi]
  rfl

omit [CharZero k] in
private theorem at_some (ζ : k) (v : Fin 3 → k) (i : ZMod 7) (n : ℕ) (hi : i.val=n) :
    atLabel ζ v (some i) = companionValue (ζ^n) (v 0) (v 1) (v 2) := by
  rw [atLabel,hi]

omit [CharZero k] in
private theorem at_vec_none (ζ x y z : k) :
    atLabel ζ ![x,y,z] none = triangleValue x y z := rfl

private theorem switch_three (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^3) (ζ^4) := by
  have h := switch_sq t (ζ^5) ζ (pow_seven ζ hζ.pow_eq_one 5) hζ.pow_eq_one
    (switch_one ζ t hζ.pow_eq_one ht he)
  rw [show (ζ^5)^2 = ζ^3 by
    rw [←pow_mul]
    exact (pow_residue ζ hζ 10).symm] at h
  exact h

private theorem switch_six (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^6) (ζ^2) := by
  have h := switch_sq t (ζ^3) (ζ^4) (pow_seven ζ hζ.pow_eq_one 3)
    (pow_seven ζ hζ.pow_eq_one 4) (switch_three ζ t hζ ht he)
  rw [show (ζ^3)^2 = ζ^6 by ring,show (ζ^4)^4 = ζ^2 by
    rw [←pow_mul]
    exact (pow_residue ζ hζ 16).symm] at h
  exact h

private theorem reverse_table (i : ZMod 7) :
    (i.val=0 ∧ reverseIndex (some i) = none) ∨
    (i.val=1 ∧ reverseIndex (some i) = some 5) ∨
    (i.val=2 ∧ reverseIndex (some i) = some 6) ∨
    (i.val=3 ∧ reverseIndex (some i) = some 4) ∨
    (i.val=4 ∧ reverseIndex (some i) = some 3) ∨
    (i.val=5 ∧ reverseIndex (some i) = some 1) ∨
    (i.val=6 ∧ reverseIndex (some i) = some 2) := by
  revert i
  decide +kernel

theorem reverse_labels (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) (v : Fin 3 → k) (i : Idx) :
    atLabel ζ (rawM t *ᵥ v) i = atLabel ζ v (reverseIndex i) := by
  have h₁ := switch_one ζ t hζ.pow_eq_one ht he
  have h₃ := switch_three ζ t hζ ht he
  have h₆ := switch_six ζ t hζ ht he
  rw [raw_vec]
  cases i with
  | none =>
    rw [show reverseIndex none = some 0 by rfl,at_vec_none,at_some ζ v 0 0 rfl,pow_zero]
    exact triangle_row t (v 0) (v 1) (v 2) ht
  | some i =>
    rcases reverse_table i with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
    · rw [e,at_vec_some _ _ _ _ _ _ h,pow_zero,atLabel]
      exact reverse_zero t ht (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 5 5 (by decide),pow_one]
      exact switch_reverse t (ζ^5) ζ ht h₁ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 6 6 (by decide)]
      exact switch_reverse t (ζ^6) (ζ^2) ht h₆ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 4 4 (by decide)]
      exact h₃ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 3 3 (by decide)]
      exact switch_reverse t (ζ^3) (ζ^4) ht h₃ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 1 1 (by decide),pow_one]
      exact h₁ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 2 2 (by decide)]
      exact h₆ (v 0) (v 1) (v 2)

omit [CharZero k] in
private theorem invariant_four (a x y z : k) :
    klein (a*x) (a*y) (a*z) = a^4 * klein x y z := by unfold klein; ring

omit [CharZero k] in
private theorem invariant_six (a x y z : k) :
    phi6 (a*x) (a*y) (a*z) = a^6 * phi6 x y z := by unfold phi6; ring

omit [CharZero k] in
private theorem invariant_fourteen (a x y z : k) :
    phi14 (a*x) (a*y) (a*z) = a^14 * phi14 x y z := by unfold phi14; ring

theorem compatible_reverse (ζ : k) (hζ : IsPrimitiveRoot ζ 7) :
    CompanionCompatible ζ (reflectionM (ζ+ζ^6)) reverseIndex := by
  let t := ζ+ζ^6
  have ht : t^3+t^2-2*t-1 = 0 := row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))
  have hd := d_ne t ht
  change CompanionCompatible ζ (reflectionM t) reverseIndex
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,reflectionM,det_smul,Fintype.card_fin,raw_det _ ht]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd))
      (neg_ne_zero.mpr (pow_ne_zero _ hd))))
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_four,klein_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_six,phi6_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_fourteen,phi14_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v i
    rw [reflectionM,smul_mulVec,label_scale_all _ _ _ _ (inv_ne_zero hd)]
    exact reverse_labels ζ t hζ ht rfl v i

end FctCubeSeven.Octic.Flex
