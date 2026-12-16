import Conjectures.Goldbach.FctCube7.XSevenAlg
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/- Source: Poonen, Schaefer and Stoll, Twists of X(7), reducible branch.
This file proves the parametrization from the group law on a short model,
using cyclic symmetry under replacing a generator by twice itself. -/

namespace CubeSeven.XSeven

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K : Type*} [Field K] {E : Affine K}

private noncomputable def xc (P : E.Point) := P.xRep 0

private theorem xc_neg (P : E.Point) : xc (-P) = xc P := by
  unfold xc
  rw [Point.xRep_neg]

private theorem xc_inj {P Q : E.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : xc P = xc Q) :
    P = Q ∨ P = -Q := by
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  rcases P with _ | ⟨r, u, hu⟩
  · exact False.elim (hP rfl)
  rcases Q with _ | ⟨s, v, hv⟩
  · exact False.elim (hQ rfl)
  change r = s at hx
  subst s
  rfl

set_option maxHeartbeats 1600000 in
private theorem chord_points (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P Q : E.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : xc P ≠ xc Q) :
    2 * (xc P ^ 3 + E.a₄ * xc P + E.a₆ + (xc Q ^ 3 + E.a₄ * xc Q + E.a₆)) =
      (xc (P + Q) + xc (P - Q) + 2 * (xc P + xc Q)) * (xc P - xc Q) ^ 2 := by
  classical
  rcases P with _ | ⟨r, u, hu⟩
  · exact False.elim (hP rfl)
  rcases Q with _ | ⟨s, v, hv⟩
  · exact False.elim (hQ rfl)
  change r ≠ s at hne
  have ha := congrFun (Point.xRep_add_of_X_ne hu hv hne) 0
  have hb := congrFun (Point.xRep_sub_of_X_ne hu hv hne) 0
  let P := Point.some r u hu
  let Q := Point.some s v hv
  change xc (P + Q) = ((u - v)^2 + E.a₁ * (u - v) * (r - s) -
    (E.a₂ + r + s) * (r - s)^2) / (r - s)^2 at ha
  change xc (P - Q) = ((u + v + E.a₁ * s + E.a₃)^2 +
    E.a₁ * (u + v + E.a₁ * s + E.a₃) * (r - s) - (E.a₂ + r + s) * (r - s)^2) /
      (r - s)^2 at hb
  have he := (E.equation_iff r u).mp hu.1
  have hf := (E.equation_iff s v).mp hv.1
  simp only [h1, h2, h3, zero_mul, add_zero, zero_add] at ha hb he hf
  have hsq := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  rw [eq_div_iff hsq] at ha hb
  change 2 * (r ^ 3 + E.a₄ * r + E.a₆ + (s ^ 3 + E.a₄ * s + E.a₆)) =
      (xc (P + Q) + xc (P - Q) + 2 * (r + s)) * (r - s) ^ 2
  linear_combination -ha - hb - 2 * he - 2 * hf

private theorem dbl_ne {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0) : P + P ≠ 0 := by
  intro e
  apply hP
  calc
    P = 7 • P - 3 • (P + P) := by abel
    _ = 0 := by rw [h7, e, smul_zero, sub_self]

private theorem cycle {P : E.Point} (h7 : (7 : ℕ) • P = 0) :
    ((P + P) + (P + P)) + ((P + P) + (P + P)) = P := by
  calc
    _ = 7 • P + P := by abel
    _ = P := by rw [h7, zero_add]

private theorem one_chord (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0) :
    xc P ≠ xc (P + P) ∧ chord E.a₄ E.a₆ (xc P) (xc (P + P)) (xc ((P + P) + (P + P))) = 0 := by
  have hQ := dbl_ne hP h7
  have hne : xc P ≠ xc (P + P) := by
    intro hx
    rcases xc_inj hP hQ hx with e | e
    · exact hP (add_left_cancel (show P + P = P + 0 by rw [← e, add_zero]))
    · have h3P : P + (P + P) = 0 := eq_neg_iff_add_eq_zero.mp e
      apply hP
      calc
        P = 7 • P - 2 • (P + (P + P)) := by abel
        _ = 0 := by rw [h7, h3P, smul_zero, sub_self]
  have h := chord_points h1 h2 h3 hP hQ hne
  have e : P + (P + P) = -((P + P) + (P + P)) := by
    calc
      _ = 7 • P - ((P + P) + (P + P)) := by abel
      _ = _ := by rw [h7, zero_sub]
  rw [e, xc_neg, show P - (P + P) = -P by abel, xc_neg] at h
  refine ⟨hne, ?_⟩
  unfold chord
  linear_combination h

private noncomputable def invariant (P : E.Point) :=
  parameter (xc P) (xc (P + P)) (xc ((P + P) + (P + P)))

private theorem invariant_neg (P : E.Point) : invariant (-P) = invariant P := by
  have h : -P + -P = -(P + P) := by abel
  unfold invariant
  rw [h, show -(P + P) + -(P + P) = -((P + P) + (P + P)) by abel, xc_neg, xc_neg, xc_neg]

private theorem invariant_double {P : E.Point} (h7 : (7 : ℕ) • P = 0) :
    invariant (P + P) = invariant P := by
  unfold invariant parameter
  rw [cycle h7]
  ring

private theorem invariant_mul {P : E.Point} (h7 : (7 : ℕ) • P = 0)
    {n : ℕ} (hn : n • P ≠ 0) : invariant (n • P) = invariant P := by
  have h₄ := invariant_double (P := P + P) (by rw [smul_add, h7, zero_add])
  have h₂ := invariant_double h7
  have hmod : (n % 7) • P = n • P := by
    calc
      _ = (n % 7 + 7 * (n / 7)) • P := by
        rw [add_smul, mul_comm 7, mul_smul, h7, smul_zero, add_zero]
      _ = n • P := by rw [Nat.mod_add_div]
  rw [← hmod] at hn ⊢
  have hk := Nat.mod_lt n (by decide : 0 < 7)
  generalize n % 7 = k at hk hn ⊢
  interval_cases k
  · exact False.elim (hn (zero_smul _ _))
  · rw [one_smul]
  · rw [two_smul, h₂]
  · have he : (3 : ℕ) • P = -((P + P) + (P + P)) := by
      calc
        _ = 7 • P - ((P + P) + (P + P)) := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg, h₄, h₂]
  · rw [show (4 : ℕ) • P = (P + P) + (P + P) by abel, h₄, h₂]
  · have he : (5 : ℕ) • P = -(P + P) := by
      calc
        _ = 7 • P - (P + P) := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg, h₂]
  · have he : (6 : ℕ) • P = -P := by
      calc
        _ = 7 • P - P := by abel
        _ = _ := by rw [h7, zero_sub]
    rw [he, invariant_neg]

set_option maxHeartbeats 1600000 in
private theorem invariant_j [CharZero K] (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {P : E.Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0)
    (j : K) (hΔ : disc E.a₄ E.a₆ ≠ 0) (hj : j * disc E.a₄ E.a₆ = (-48 * E.a₄) ^ 3) :
    let t := invariant P
    t ≠ 0 ∧ j * t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 := by
  have hQ := dbl_ne hP h7
  have h7Q : (7 : ℕ) • (P + P) = 0 := by rw [smul_add, h7, zero_add]
  have hR := dbl_ne hQ h7Q
  have h7R : (7 : ℕ) • ((P + P) + (P + P)) = 0 := by rw [smul_add, h7Q, zero_add]
  obtain ⟨hr, h⟩ := one_chord h1 h2 h3 hP h7
  obtain ⟨hs, i⟩ := one_chord h1 h2 h3 hQ h7Q
  obtain ⟨hw, k⟩ := one_chord h1 h2 h3 hR h7R
  rw [cycle h7] at i hw k
  exact chord_parameter _ _ _ _ _ _ hr hs hw h i k hΔ hj

abbrev Kbar := AlgebraicClosure ℚ

def StableSeven (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P : (W.toAffine.baseChange Kbar).Point, P ≠ 0 ∧ (7 : ℕ) • P = 0 ∧
    ∀ g : Kbar ≃ₐ[ℚ] Kbar, ∃ n : ℕ, Point.map (W' := W.toAffine) g.toAlgHom P = n • P

private theorem map_xc {W : WeierstrassCurve ℚ} (g : Kbar ≃ₐ[ℚ] Kbar)
    (P : (W.toAffine.baseChange Kbar).Point) :
    g (xc P) = xc (Point.map (W' := W.toAffine) g.toAlgHom P) := by
  cases P
  · exact map_one g
  · rfl

private theorem rational_invariant {W : WeierstrassCurve ℚ}
    {P : (W.toAffine.baseChange Kbar).Point} (hP : P ≠ 0) (h7 : (7 : ℕ) • P = 0)
    (hst : ∀ g : Kbar ≃ₐ[ℚ] Kbar, ∃ n : ℕ, Point.map (W' := W.toAffine) g.toAlgHom P = n • P) :
    ∃ t : ℚ, algebraMap ℚ Kbar t = invariant P := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (invariant P)).mpr
  intro g
  let f := Point.map (W' := W.toAffine) g.toAlgHom
  have he : g (invariant P) = invariant (f P) := by
    unfold invariant parameter
    simp only [f, map_sub, map_add, map_div₀, map_ofNat, map_xc (W := W)]
  rw [he]
  obtain ⟨n, hn⟩ := hst g
  have hne : f P ≠ 0 := by
    rw [← map_zero f]
    exact (Point.map_injective (W' := W.toAffine) g.toAlgHom).ne hP
  change f P = n • P at hn
  rw [hn] at hne ⊢
  exact invariant_mul h7 hne

set_option maxHeartbeats 2000000 in
theorem stable_parameter (W : WeierstrassCurve ℚ)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (j : ℚ)
    (hΔ : disc W.a₄ W.a₆ ≠ 0) (hj : j * disc W.a₄ W.a₆ = (-48 * W.a₄) ^ 3)
    (hs : StableSeven W) :
    ∃ t : ℚ, t ≠ 0 ∧ j = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t := by
  obtain ⟨P, hP, h7, hst⟩ := hs
  obtain ⟨t, ht⟩ := rational_invariant (W := W) hP h7 hst
  let f := algebraMap ℚ Kbar
  have hz : f (disc W.a₄ W.a₆) ≠ 0 := (map_ne_zero f).mpr hΔ
  have he := congrArg f hj
  simp only [disc, map_mul, map_add, map_pow, map_neg, map_ofNat] at hz he
  have h := invariant_j (E := W.toAffine.baseChange Kbar) (by change f W.a₁ = 0; rw [h1, map_zero])
    (by change f W.a₂ = 0; rw [h2, map_zero]) (by change f W.a₃ = 0; rw [h3, map_zero])
    hP h7 (f j) hz he
  dsimp only at h
  rw [← ht] at h
  have ht0 : t ≠ 0 := fun h0 => h.1 (by rw [h0, map_zero])
  refine ⟨t, ht0, (eq_div_iff ht0).mpr ?_⟩
  apply (algebraMap ℚ Kbar).injective
  simp only [map_mul, map_pow, map_add, map_ofNat]
  exact h.2

end CubeSeven.XSeven
