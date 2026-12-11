import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg11TernaryBoundaryLinesModThree : (by
  classical
  exact ∀ a : ℤ,
    ((∃ p q r : QuadraticAlgebra ℤ (-3) 1,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
        p + q + r = ⟨a, 3⟩) → a % 3 = 0) ∧
    ((∃ p q r : QuadraticAlgebra ℤ (-3) 1,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
        p + q + r = ⟨a, 4⟩) → a % 3 = 1)) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z
    simp [QuadraticAlgebra.norm]
    ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-3) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hunit_iff : ∀ z : QuadraticAlgebra ℤ (-3) 1, IsUnit z → QuadraticAlgebra.norm z = 1 := by
    rintro z ⟨u, rfl⟩
    have hmul : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-3) 1) *
        QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 1 := by
      rw [← map_mul QuadraticAlgebra.norm]
      simp
    have h1 := hnn (u : QuadraticAlgebra ℤ (-3) 1)
    have h2 := hnn ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1)
    have hp2 : 1 ≤ QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) := by
      by_contra hlt
      have hz : QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-3) 1)ˣ) : QuadraticAlgebra ℤ (-3) 1) = 0 := by omega
      rw [hz, mul_zero] at hmul
      omega
    nlinarith
  have hnot_dvd_gt3 : ∀ p d : QuadraticAlgebra ℤ (-3) 1,
      Prime p → QuadraticAlgebra.norm d = 3 → 4 ≤ QuadraticAlgebra.norm p → ¬ (d ∣ p) := by
    intro p d hp hd hnp ⟨c, hc⟩
    have hm : QuadraticAlgebra.norm p = 3 * QuadraticAlgebra.norm c := by
      rw [hc, map_mul QuadraticAlgebra.norm, hd]
    have hpdvd : p ∣ d * c := ⟨1, by rw [mul_one, hc]⟩
    rcases hp.dvd_or_dvd hpdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmk : QuadraticAlgebra.norm d = QuadraticAlgebra.norm p * QuadraticAlgebra.norm k := by
        rw [hk, map_mul QuadraticAlgebra.norm]
      rw [hd] at hmk
      have hnk := hnn k
      have hnk1 : 1 ≤ QuadraticAlgebra.norm k := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm k = 0 := by omega
        rw [hz, mul_zero] at hmk; omega
      nlinarith
    · have hmc : QuadraticAlgebra.norm c = QuadraticAlgebra.norm p * QuadraticAlgebra.norm k := by
        rw [hk, map_mul QuadraticAlgebra.norm]
      rw [hmc] at hm
      have hnk := hnn k
      have hnk1 : 1 ≤ QuadraticAlgebra.norm k := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm k = 0 := by omega
        rw [hz, mul_zero, mul_zero] at hm; omega
      nlinarith
  have hdvd_w : ∀ z : QuadraticAlgebra ℤ (-3) 1, 3 ∣ z.re → (⟨0, 1⟩ : QuadraticAlgebra ℤ (-3) 1) ∣ z := by
    intro z ⟨t, ht⟩
    refine ⟨⟨z.im + t, -t⟩, ?_⟩
    ext <;> simp <;> omega
  have hdvd_1mw : ∀ z : QuadraticAlgebra ℤ (-3) 1, 3 ∣ (z.re + z.im) → (⟨1, -1⟩ : QuadraticAlgebra ℤ (-3) 1) ∣ z := by
    intro z ⟨t, ht⟩
    refine ⟨⟨-z.im, t⟩, ?_⟩
    ext <;> simp <;> omega
  have him1 : ∀ p : QuadraticAlgebra ℤ (-3) 1, Prime p → 0 < p.re → p.im = 1 → p.re - 3 * (p.re / 3) = 1 := by
    intro p hp hre him
    have hnp : 4 ≤ QuadraticAlgebra.norm p := by
      have hf := hformula p
      rw [him] at hf
      nlinarith
    have hr : p.re - 3 * (p.re / 3) = 0 ∨ p.re - 3 * (p.re / 3) = 1 ∨ p.re - 3 * (p.re / 3) = 2 := by omega
    rcases hr with h0 | h1 | h2
    · exfalso
      apply hnot_dvd_gt3 p ⟨0, 1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp
      exact hdvd_w p ⟨p.re / 3, by omega⟩
    · exact h1
    · exfalso
      apply hnot_dvd_gt3 p ⟨1, -1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp
      exact hdvd_1mw p ⟨p.re / 3 + 1, by omega⟩
  have him2 : ∀ p : QuadraticAlgebra ℤ (-3) 1, Prime p → 0 < p.re → p.im = 2 → p.re - 3 * (p.re / 3) = 2 := by
    intro p hp hre him
    have hnp : 4 ≤ QuadraticAlgebra.norm p := by
      have hf := hformula p
      rw [him] at hf
      nlinarith
    have hr : p.re - 3 * (p.re / 3) = 0 ∨ p.re - 3 * (p.re / 3) = 1 ∨ p.re - 3 * (p.re / 3) = 2 := by omega
    rcases hr with h0 | h1 | h2
    · exfalso
      apply hnot_dvd_gt3 p ⟨0, 1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp
      exact hdvd_w p ⟨p.re / 3, by omega⟩
    · exfalso
      apply hnot_dvd_gt3 p ⟨1, -1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp
      exact hdvd_1mw p ⟨p.re / 3 + 1, by omega⟩
    · exact h2
  intro a
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, hpr, hpi, hqr, hqi, hrr, hri, hsum⟩
    have hre_s : p.re + q.re + r.re = a := by
      have := congrArg QuadraticAlgebra.re hsum; simpa [add_assoc] using this
    have him_s : p.im + q.im + r.im = 3 := by
      have := congrArg QuadraticAlgebra.im hsum; simpa [add_assoc] using this
    have hp1 := him1 p hp hpr (by omega)
    have hq1 := him1 q hq hqr (by omega)
    have hr1 := him1 r hr hrr (by omega)
    omega
  · rintro ⟨p, q, r, hp, hq, hr, hpr, hpi, hqr, hqi, hrr, hri, hsum⟩
    have hre_s : p.re + q.re + r.re = a := by
      have := congrArg QuadraticAlgebra.re hsum; simpa [add_assoc] using this
    have him_s : p.im + q.im + r.im = 4 := by
      have := congrArg QuadraticAlgebra.im hsum; simpa [add_assoc] using this
    have hcases : (p.im = 2 ∧ q.im = 1 ∧ r.im = 1) ∨
        (p.im = 1 ∧ q.im = 2 ∧ r.im = 1) ∨
        (p.im = 1 ∧ q.im = 1 ∧ r.im = 2) := by omega
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := him2 p hp hpr h1; have := him1 q hq hqr h2; have := him1 r hr hrr h3; omega
    · have := him1 p hp hpr h1; have := him2 q hq hqr h2; have := him1 r hr hrr h3; omega
    · have := him1 p hp hpr h1; have := him1 q hq hqr h2; have := him2 r hr hrr h3; omega
