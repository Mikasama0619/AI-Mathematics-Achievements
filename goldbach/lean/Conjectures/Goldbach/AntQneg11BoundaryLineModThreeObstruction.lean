import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg11BoundaryLineModThreeObstruction : (by
  classical
  exact ∀ a : ℤ,
    (∃ p q : QuadraticAlgebra ℤ (-3) 1,
      Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
      p + q = ⟨a, 2⟩) →
    a % 3 = 2) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-3) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hcontra_fac : ∀ p u v : QuadraticAlgebra ℤ (-3) 1,
      Prime p → p = u * v → 5 ≤ QuadraticAlgebra.norm p → QuadraticAlgebra.norm u = 3 → False := by
    intro p u v hp hfac hnp hnu
    have hdvd : p ∣ u * v := ⟨1, by rw [mul_one, hfac]⟩
    rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hmu : QuadraticAlgebra.norm u = QuadraticAlgebra.norm p * QuadraticAlgebra.norm c := by
        rw [hc, map_mul QuadraticAlgebra.norm]
      have hnc := hnn c
      have : QuadraticAlgebra.norm c = 0 ∨ 1 ≤ QuadraticAlgebra.norm c := by omega
      rcases this with hc0 | hc1
      · rw [hc0, mul_zero] at hmu; omega
      · nlinarith
    · have hmv : QuadraticAlgebra.norm v = QuadraticAlgebra.norm p * QuadraticAlgebra.norm c := by
        rw [hc, map_mul QuadraticAlgebra.norm]
      have hmp : QuadraticAlgebra.norm p = QuadraticAlgebra.norm u * QuadraticAlgebra.norm v := by
        rw [hfac, map_mul QuadraticAlgebra.norm]
      rw [hnu, hmv] at hmp
      have hnc := hnn c
      have : QuadraticAlgebra.norm c = 0 ∨ 1 ≤ QuadraticAlgebra.norm c := by omega
      rcases this with hc0 | hc1
      · rw [hc0, mul_zero, mul_zero] at hmp; omega
      · nlinarith
  have hstep : ∀ p : QuadraticAlgebra ℤ (-3) 1,
      Prime p → 0 < p.re → p.im = 1 → p.re - 3 * (p.re / 3) = 1 := by
    intro p hp hpre hpim
    have hnp : 5 ≤ QuadraticAlgebra.norm p := by
      have hf := hformula p
      rw [hpim] at hf
      nlinarith
    set q0 := p.re / 3
    set r := p.re - 3 * q0
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · exfalso
      apply hcontra_fac p ⟨0, 1⟩ ⟨1 + q0, -q0⟩ hp
      · ext <;> simp <;> omega
      · exact hnp
      · simp [QuadraticAlgebra.norm]
    · exact hr1
    · exfalso
      apply hcontra_fac p ⟨1, -1⟩ ⟨-1, q0 + 1⟩ hp
      · ext <;> simp <;> omega
      · exact hnp
      · simp [QuadraticAlgebra.norm]
  rintro a ⟨p, q, hp, hq, hpre, hpim, hqre, hqim, hpq⟩
  have hre_sum : p.re + q.re = a := by
    have := congrArg QuadraticAlgebra.re hpq
    simpa using this
  have him_sum : p.im + q.im = 2 := by
    have := congrArg QuadraticAlgebra.im hpq
    simpa using this
  have hp1 : p.im = 1 := by omega
  have hq1 : q.im = 1 := by omega
  have hpr := hstep p hp hpre hp1
  have hqr := hstep q hq hqre hq1
  omega
