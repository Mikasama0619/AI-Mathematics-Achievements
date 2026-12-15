import Conjectures.Goldbach.Anon16Fermat5p17.Sel026
import Mathlib.RingTheory.ClassGroup.Basic

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A042 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part042 by bangbangcow. -/
namespace F517Residue.Special
open Polynomial F517Half F517Half.GoodTwo
open scoped nonZeroDivisors
noncomputable section

open FractionalIdeal in
theorem dedekind_of_inverses {R : Type*} [CommRing R] [IsDomain R]
    (hs : ∀ I : Ideal R, I ≠ ⊥ → ∃ (J : Ideal R) (d : R), d ≠ 0 ∧ I*J = Ideal.span {d}) :
    IsDedekindDomain R := by
  let L := FractionRing R
  apply (isDedekindDomain_iff_mul_inv_cancel (K := L)).mpr
  intro I hi
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit L).mpr
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ ⊥ := by
    intro h
    apply hi
    rw [hJ,h,coeIdeal_bot,mul_zero]
    rfl
  obtain ⟨Q,d,hd,he⟩ := hs J hj
  have hu (r : R) (hr : r ≠ 0) : IsUnit (algebraMap R L r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  rw [hJ]
  refine IsUnit.mul (((hu a ha).inv).map (spanSingleton R⁰)) ?_
  apply isUnit_of_mul_isUnit_left (y := (Q : FractionalIdeal R⁰ L))
  rw [← coeIdeal_mul,he,coeIdeal_span_singleton]
  exact (hu d hd).map (spanSingleton R⁰)

abbrev f : K[X] := X^17 + 1
abbrev S := Curve f
abbrev e := embed f
abbrev Y := sectionY f
abbrev N (v : K[X]) := v^2 + v + f

theorem seventeenDegree : f.natDegree = 17 := by
  unfold f
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem domain : IsDomain S := ASDomain seventeenDegree
local instance : IsDomain S := domain
theorem dedekind : IsDedekindDomain S := dedekind_of_inverses (ASInverse seventeenDegree)
local instance : IsDedekindDomain S := dedekind

theorem monic_of_ne {p : K[X]} (hp : p ≠ 0) : p.Monic := by
  have h : ∀ c : K, c ≠ 0 → c = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hp)

theorem Y_ne (v : K[X]) : Y v ≠ 0 :=
  fun h => one_ne_zero (show (1 : K[X]) = 0 from congrArg QuadraticAlgebra.im h)

theorem e_ne {u : K[X]} (hu : u ≠ 0) : e u ≠ 0 :=
  fun h => hu (congrArg QuadraticAlgebra.re h)

theorem N_eq (v : K[X]) : N v = QuadraticAlgebra.norm (Y v) := by
  rw [QuadraticAlgebra.norm_def]
  change v^2+v+f = (-v)*(-v)+1*(-v)*1-f*1*1
  rw [CharTwo.neg_eq, CharTwo.sub_eq_add]
  ring

theorem N_ne (v : K[X]) : N v ≠ 0 := N_eq v ▸ ASNormNe seventeenDegree (Y_ne v)

theorem e_N (v : K[X]) : e (N v) = Y v * star (Y v) := by
  rw [N_eq]
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star _

theorem star_Y (v : K[X]) : star (Y v) = Y (v+1) := by
  change star (⟨-v,1⟩ : S) = ⟨-(v+1),1⟩
  rw [QuadraticAlgebra.star_mk]
  apply QuadraticAlgebra.ext
  · change -v+1*1 = -(v+1)
    rw [CharTwo.neg_eq,CharTwo.neg_eq,mul_one]
  · exact CharTwo.neg_eq _

theorem Y_sum (v : K[X]) : Y v + Y (v+1) = 1 := by
  apply QuadraticAlgebra.ext
  · change -v + -(v+1) = 1
    rw [CharTwo.neg_eq,CharTwo.neg_eq,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · exact CharTwo.add_self_eq_zero _

theorem N_shift (v : K[X]) : N (v+1) = N v := by
  rw [N_eq,N_eq, ← star_Y, QuadraticAlgebra.norm_star]

abbrev I (u v : K[X]) := pairIdeal f u v

theorem conjugate_pair {u v : K[X]} (h : u ∣ N v) :
    I u v * I u (v+1) = Ideal.span {e u} := by
  apply Ideals.productPair
  · change e u ∣ Y v * Y (v+1)
    rw [← star_Y, ← e_N]
    exact map_dvd e h
  · rw [Y_sum]
    exact isUnit_one

theorem pair_drop {u g v : K[X]} (h : N v = u*g) :
    I u v * I g v = Ideal.span {Y v} := by
  have hl : e u * e g = Y v * Y (v+1) := by rw [← map_mul, ← h, e_N, star_Y]
  apply le_antisymm
  · unfold I pairIdeal
    rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,hl⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : e u * e g ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : Y v * Y v ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have ht := (I u v * I g v).add_mem h2 h1
    rwa [hl, ← mul_add, Y_sum, mul_one] at ht

theorem pair_congr {u v w : K[X]} (h : u ∣ v-w) : I u v = I u w := by
  obtain ⟨z,hz⟩ := h
  have he : Y v = Y w + e u * e (-z) := by
    rw [← map_mul]
    apply QuadraticAlgebra.ext
    · change -v = -w + u * (-z)
      linear_combination -hz
    · change (1:K[X]) = 1+0
      rw [add_zero]
  change Ideal.span {e u,Y v} = Ideal.span {e u,Y w}
  rw [he,Ideal.span_pair_add_left_mul]

theorem pair_ne (u v : K[X]) : I u v ≠ 0 := by
  intro h
  have h0 : Y v ∈ I u v := Ideal.subset_span (by simp)
  rw [h] at h0
  exact Y_ne v h0

def pair0 (u v : K[X]) : (Ideal S)⁰ :=
  ⟨I u v, mem_nonZeroDivisors_of_ne_zero (pair_ne u v)⟩

def cl (u v : K[X]) := ClassGroup.mk0 (pair0 u v)

theorem cl_congr {u v w : K[X]} (h : u ∣ v-w) : cl u v = cl u w :=
  congrArg ClassGroup.mk0 (Subtype.ext (pair_congr h))

theorem cl_drop {u g v : K[X]} (h : N v = u*g) : cl u v = (cl g v)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,Y_ne v,pair_drop h⟩

theorem cl_shift {u v : K[X]} (h : u ∣ N v) : cl u v = (cl u (v+1))⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr
    ⟨_,e_ne (ne_zero_of_dvd_ne_zero (N_ne _) h),conjugate_pair h⟩

end
end F517Residue.Special
