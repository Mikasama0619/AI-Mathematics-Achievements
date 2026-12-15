import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.IsPrincipal

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A004 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part004 by bangbangcow. -/
namespace F517Half.Ideals
open Polynomial

theorem productPair {R : Type*} [CommRing R] {u v w : R}
    (h : u ∣ v*w) (hs : IsUnit (v+w)) :
    Ideal.span {u,v} * Ideal.span {u,w} = Ideal.span {u} := by
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hr with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact h
  · let I : Ideal R := Ideal.span {u,v}
    let J : Ideal R := Ideal.span {u,w}
    have h1 : v*u ∈ I*J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : u*w ∈ I*J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hh : (v+w)*u ∈ I*J := by
      rw [add_mul, mul_comm w]
      exact (I*J).add_mem h1 h2
    obtain ⟨a,ha⟩ := hs.exists_left_inv
    rw [Ideal.span_singleton_le_iff_mem]
    have ht := (I*J).mul_mem_left a hh
    rwa [← mul_assoc, ha, one_mul] at ht

abbrev Curve (f : ℚ[X]) := QuadraticAlgebra ℚ[X] f 0
noncomputable abbrev embed (f : ℚ[X]) : ℚ[X] →+* Curve f := algebraMap _ _
noncomputable abbrev conjugate (f : ℚ[X]) : Curve f ≃ₐ[ℚ[X]] Curve f := QuadraticAlgebra.starAlgEquiv
noncomputable def linear (f : ℚ[X]) (y : ℚ) : Curve f := ⟨-C y, 1⟩
noncomputable def pointIdeal (f : ℚ[X]) (x y : ℚ) : Ideal (Curve f) :=
  Ideal.span {embed f (X-C x), linear f y}

private theorem normLinear (f : ℚ[X]) (y : ℚ) :
    QuadraticAlgebra.norm (linear f y) = C y ^2 - f := by
  rw [QuadraticAlgebra.norm_def]
  change (-C y)*(-C y) + 0*(-C y)*1 - f*1*1 = _
  ring

theorem productConjugate (f : ℚ[X]) {x y : ℚ} (hp : f.eval x = y^2) (hy : y ≠ 0) :
    pointIdeal f x y * Ideal.map (conjugate f) (pointIdeal f x y) =
    Ideal.span {embed f (X-C x)} := by
  have h1 : conjugate f (embed f (X-C x)) = embed f (X-C x) :=
    (conjugate f).commutes _
  unfold pointIdeal
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, h1]
  apply productPair
  · have hdiv : X-C x ∣ C y^2 - f := by
      rw [dvd_iff_isRoot]
      change (C y^2 - f).eval x = 0
      simp [hp]
    change embed f (X-C x) ∣ linear f y * star (linear f y)
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, normLinear]
    exact map_dvd (embed f) hdiv
  · have hh : linear f y + conjugate f (linear f y) = embed f (C (-(y+y))) := by
      change (⟨-C y,1⟩ : Curve f) + star (⟨-C y,1⟩ : Curve f) =
        (⟨C (-(y+y)), 0⟩ : Curve f)
      rw [QuadraticAlgebra.star_mk]
      ext <;> simp
    rw [hh]
    have hy' : -(y+y) ≠ 0 := by exact neg_ne_zero.mpr (by rw [← two_mul]; exact mul_ne_zero (by norm_num) hy)
    exact ((isUnit_iff_ne_zero.mpr hy').map C).map (embed f)

theorem reflectDvd (f p q : ℚ[X]) (h : embed f p ∣ embed f q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  rw [QuadraticAlgebra.re_mul] at hh
  change q = p * z.re + f * 0 * z.im at hh
  simpa using hh

theorem powerNorm (f : ℚ[X]) {x y : ℚ} (hp : f.eval x = y^2) (hy : y ≠ 0)
    (n : ℕ) (h : Submodule.IsPrincipal ((pointIdeal f x y)^n : Ideal (Curve f))) :
    ∃ (A B : ℚ[X]) (c : ℚ), c ≠ 0 ∧ A^2 - f * B^2 = C c * (X-C x)^n := by
  let z := Submodule.IsPrincipal.generator ((pointIdeal f x y)^n : Ideal (Curve f))
  have hz : Ideal.span {z} = (pointIdeal f x y)^n := Ideal.span_singleton_generator _
  have hstar := congrArg (Ideal.map (conjugate f)) hz
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at hstar
  have hbase : Ideal.span {embed f (QuadraticAlgebra.norm z)} =
      Ideal.span {embed f ((X-C x)^n)} := by
    change Ideal.span {algebraMap ℚ[X] (Curve f) (QuadraticAlgebra.norm z)} = _
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change Ideal.span {z * conjugate f z} = _
    rw [← Ideal.span_singleton_mul_span_singleton, hz, hstar, ← mul_pow,
      productConjugate f hp hy, Ideal.span_singleton_pow, map_pow]
  have hass := associated_of_dvd_dvd
    (reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hbase.le))
    (reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hbase.ge))
  obtain ⟨w,hw⟩ := hass
  obtain ⟨c,hc,hc'⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨z.re,z.im,c,hc.ne_zero,?_⟩
  rw [hc',mul_comm (w : ℚ[X]),hw,QuadraticAlgebra.norm_def]
  ring

end F517Half.Ideals
