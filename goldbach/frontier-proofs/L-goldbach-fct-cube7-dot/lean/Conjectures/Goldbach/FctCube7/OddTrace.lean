import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The Brauer–Nesbitt argument in Poonen, Schaefer and Stoll, section 6.
An elementary two dimensional proof using the two eigenlines of
complex conjugation. The source representation has no invariant line.
It suffices to compare traces everywhere and the determinant at one
element. No semisimplicity assumption on the target is needed.
-/

namespace FctCubeSeven.OddTrace

open Matrix

variable {K : Type*} [Field K] {G : Type*} [Monoid G]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def NoLine (ρ : G →* Mat K) : Prop :=
  ∀ v : Fin 2 → K, v ≠ 0 → ∃ g : G, ∀ a : K, ρ g *ᵥ v ≠ a • v

private def sign (K : Type*) [Field K] : Mat K := !![1, 0; 0, -1]

private theorem split (two : (2 : K) ≠ 0) (C : Mat K)
    (ht : C.trace = 0) (hd : C.det = -1) :
    ∃ P : Mat K, IsUnit P.det ∧ C * P = P * sign K := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  by_cases h : 1 + C 0 0 = 0
  · refine ⟨!![C 0 1, 1 - C 0 0; 1 - C 0 0, -C 1 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      intro e
      apply mul_ne_zero two two
      linear_combination hd - C 0 0 * ht - e + 2 * h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sign, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hd - C 0 0 * ht
      · linear_combination ht - hd
      · linear_combination -C 1 0 * ht
  · refine ⟨!![1 + C 0 0, -C 0 1; C 1 0, 1 + C 0 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      intro e
      apply mul_ne_zero two h
      linear_combination hd - C 0 0 * ht + e
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sign, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hd + C 0 0 * ht
      · ring
      · linear_combination C 1 0 * ht
      · linear_combination hd + ht

private noncomputable def conj (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) :
    G →* Mat K where
  toFun g := P⁻¹ * ρ g * P
  map_one' := by rw [map_one, mul_one, P.nonsing_inv_mul hp]
  map_mul' x y := by
    rw [map_mul, Matrix.mul_assoc _ _ (P⁻¹ * ρ y * P),
      ← Matrix.mul_assoc P (P⁻¹ * ρ y), P.mul_nonsing_inv_cancel_left _ hp,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem conj_trace (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) (g : G) :
    (conj P hp ρ g).trace = (ρ g).trace := by
  change (P⁻¹ * ρ g * P).trace = _
  rw [Matrix.trace_mul_cycle, P.mul_nonsing_inv hp, one_mul]

private theorem conj_rel (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K) (g : G) :
    P * conj P hp ρ g = ρ g * P := by
  change P * (P⁻¹ * ρ g * P) = _
  rw [← Matrix.mul_assoc, P.mul_nonsing_inv_cancel_left _ hp]

private theorem conj_sign (P : Mat K) (hp : IsUnit P.det) (ρ : G →* Mat K)
    (c : G) (hc : ρ c * P = P * sign K) : conj P hp ρ c = sign K := by
  change P⁻¹ * ρ c * P = _
  rw [Matrix.mul_assoc, hc, P.nonsing_inv_mul_cancel_left _ hp]

private theorem conj_noLine (P : Mat K) (hp : IsUnit P.det) {ρ : G →* Mat K}
    (h : NoLine ρ) : NoLine (conj P hp ρ) := by
  intro v hv
  have hpv : P *ᵥ v ≠ 0 := by
    intro e
    apply hv
    have e' := congrArg P⁻¹.mulVec e
    rwa [mulVec_mulVec, P.nonsing_inv_mul hp, one_mulVec, mulVec_zero] at e'
  obtain ⟨g,hg⟩ := h _ hpv
  refine ⟨g,fun a ha => hg a ?_⟩
  rw [mulVec_mulVec, ← conj_rel P hp ρ g, ← mulVec_mulVec, ha, Matrix.mulVec_smul]

private theorem legs {ρ : G →* Mat K} (h : NoLine ρ) :
    (∃ g, ρ g 0 1 ≠ 0) ∧ (∃ g, ρ g 1 0 ≠ 0) := by
  constructor
  · obtain ⟨g,hg⟩ := h ![0,1] (by intro e; simpa using congrFun e 1)
    refine ⟨g, fun e => hg (ρ g 1 1) ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e]
  · obtain ⟨g,hg⟩ := h ![1,0] (by intro e; simpa using congrFun e 0)
    refine ⟨g, fun e => hg (ρ g 0 0) ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e]

private theorem diagonal_eq (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (c : G) (hc : ρ c = sign K) (hc' : σ c = sign K)
    (ht : ∀ g, (ρ g).trace = (σ g).trace) (g : G) :
    ρ g 0 0 = σ g 0 0 ∧ ρ g 1 1 = σ g 1 1 := by
  have h₁ := ht g
  have h₂ := ht (c * g)
  rw [map_mul, map_mul, hc, hc'] at h₂
  simp [sign, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h₁ h₂
  constructor
  · apply mul_left_cancel₀ two
    linear_combination h₁ + h₂
  · apply mul_left_cancel₀ two
    linear_combination h₁ - h₂

private theorem signs_equiv (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (c : G) (hc : ρ c = sign K) (hc' : σ c = sign K)
    (ht : ∀ g, (ρ g).trace = (σ g).trace) (hirr : NoLine ρ) :
    ∃ D : Mat K, IsUnit D.det ∧ ∀ g, D * ρ g = σ g * D := by
  have diag := diagonal_eq two c hc hc' ht
  have off (g h : G) : ρ g 0 1 * ρ h 1 0 = σ g 0 1 * σ h 1 0 := by
    have d := (diag (g * h)).1
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, (diag g).1, (diag h).1] at d
    exact add_left_cancel d
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := legs hirr
  have hn : σ r 0 1 ≠ 0 := left_ne_zero_of_mul (by rw [← off r s]; exact mul_ne_zero hr hs)
  refine ⟨!![σ r 0 1, 0; 0, ρ r 0 1], ?_, ?_⟩
  · simpa [Matrix.det_fin_two_of, isUnit_iff_ne_zero] using mul_ne_zero hn hr
  intro g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (diag g).1, (diag g).2]
  · exact mul_comm _ _
  · apply mul_right_cancel₀ hs
    rw [mul_assoc, off g s, mul_assoc, off r s, mul_left_comm]
  · rw [off r g, mul_comm]
  · exact mul_comm _ _

theorem trace_intertwiner (two : (2 : K) ≠ 0) {ρ σ : G →* Mat K}
    (hirr : NoLine ρ) (ht : ∀ g, (ρ g).trace = (σ g).trace)
    (c : G) (htr : (ρ c).trace = 0)
    (hd : (ρ c).det = -1) (hd' : (σ c).det = -1) :
    ∃ T : Mat K, IsUnit T.det ∧ ∀ g, T * ρ g = σ g * T := by
  obtain ⟨P,hp,ep⟩ := split two _ htr hd
  obtain ⟨Q,hq,eq⟩ := split two _ ((ht c).symm.trans htr) hd'
  have htc (g : G) : (conj P hp ρ g).trace = (conj Q hq σ g).trace := by
    rw [conj_trace, conj_trace, ht]
  obtain ⟨D,hdD,e⟩ := signs_equiv two c (conj_sign _ _ _ c ep) (conj_sign _ _ _ c eq)
    htc (conj_noLine P hp hirr)
  refine ⟨Q * D * P⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hq.mul hdD).mul (P.isUnit_nonsing_inv_det hp)
  intro g
  have hv : P⁻¹ * ρ g = conj P hp ρ g * P⁻¹ := by
    change _ = P⁻¹ * ρ g * P * P⁻¹
    rw [P.mul_nonsing_inv_cancel_right _ hp]
  rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, Matrix.mul_assoc Q D,
    e, ← Matrix.mul_assoc Q, conj_rel, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end FctCubeSeven.OddTrace
