import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntWaringQneg7KPrimeSquaresObstruction : (by
  classical
  exact ∀ (z : QuadraticAlgebra ℤ (-2) 1),
    (z.re % 8 ≠ 3 ∨ z.im % 8 ≠ 0) →
    ¬ ∃ p q r : QuadraticAlgebra ℤ (-2) 1,
      Prime p ∧ Prime q ∧ Prime r ∧
      2 < QuadraticAlgebra.norm p ∧
      2 < QuadraticAlgebra.norm q ∧
      2 < QuadraticAlgebra.norm r ∧
      p ^ 2 + q ^ 2 + r ^ 2 = z) := by
  have hformula : ∀ w : QuadraticAlgebra ℤ (-2) 1,
      4 * QuadraticAlgebra.norm w = (2 * w.re + w.im) ^ 2 + 7 * w.im ^ 2 := by
    intro w
    simp [QuadraticAlgebra.norm]
    ring
  have hnn : ∀ w : QuadraticAlgebra ℤ (-2) 1, 0 ≤ QuadraticAlgebra.norm w :=
    fun w => by have := hformula w; nlinarith
  have hnot_dvd_gt2 : ∀ p d : QuadraticAlgebra ℤ (-2) 1,
      Prime p → QuadraticAlgebra.norm d = 2 → 2 < QuadraticAlgebra.norm p → ¬ (d ∣ p) := by
    intro p d hp hd hnp ⟨c, hc⟩
    have hm : QuadraticAlgebra.norm p = 2 * QuadraticAlgebra.norm c := by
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
  have hdvd_w : ∀ w : QuadraticAlgebra ℤ (-2) 1, 2 ∣ w.re → (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ w := by
    intro w ⟨t, ht⟩
    refine ⟨⟨w.im + t, -t⟩, ?_⟩
    ext <;> (simp; try omega)
  have hdvd_1mw : ∀ w : QuadraticAlgebra ℤ (-2) 1, 2 ∣ (w.re + w.im) → (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ w := by
    intro w ⟨t, ht⟩
    refine ⟨⟨-w.im, t⟩, ?_⟩
    ext <;> (simp; try omega)
  have hsq_mod8 : ∀ p : QuadraticAlgebra ℤ (-2) 1, Prime p → 2 < QuadraticAlgebra.norm p →
      (∃ u : ℤ, (p ^ 2).re = 8 * u + 1) ∧ (∃ v : ℤ, (p ^ 2).im = 8 * v) := by
    intro p hp hnp
    have hre_odd : ¬ (2 ∣ p.re) := fun h =>
      hnot_dvd_gt2 p ⟨0, 1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp (hdvd_w p h)
    have hsum_odd : ¬ (2 ∣ (p.re + p.im)) := fun h =>
      hnot_dvd_gt2 p ⟨1, -1⟩ hp (by simp [QuadraticAlgebra.norm]) hnp (hdvd_1mw p h)
    have ha : ∃ a : ℤ, p.re = 2 * a + 1 := by
      have h : p.re - 2 * (p.re / 2) = 0 ∨ p.re - 2 * (p.re / 2) = 1 := by omega
      rcases h with h0 | h1
      · exact (hre_odd ⟨p.re / 2, by omega⟩).elim
      · exact ⟨p.re / 2, by omega⟩
    rcases ha with ⟨a, ha⟩
    have hb : ∃ b : ℤ, p.im = 2 * b := by
      have h : p.im - 2 * (p.im / 2) = 0 ∨ p.im - 2 * (p.im / 2) = 1 := by omega
      rcases h with h0 | h1
      · exact ⟨p.im / 2, by omega⟩
      · exact (hsum_odd ⟨a + p.im / 2 + 1, by omega⟩).elim
    rcases hb with ⟨b, hb⟩
    have hre_sq : (p ^ 2).re = 4 * (a * (a + 1)) + 1 - 8 * b ^ 2 := by
      rw [sq]
      simp [ha, hb]
      ring
    have him_sq : (p ^ 2).im = 4 * (b * (2 * a + 1 + b)) := by
      rw [sq]
      simp [ha, hb]
      ring
    have ha_even : ∃ t : ℤ, a * (a + 1) = 2 * t := by
      let qa : ℤ := a / 2
      have h : a = 2 * qa ∨ a = 2 * qa + 1 := by omega
      rcases h with h0 | h1
      · refine ⟨qa * (2 * qa + 1), ?_⟩
        rw [h0]; ring
      · refine ⟨(2 * qa + 1) * (qa + 1), ?_⟩
        rw [h1]; ring
    have hb_even : ∃ t : ℤ, b * (2 * a + 1 + b) = 2 * t := by
      let qb : ℤ := b / 2
      have h : b = 2 * qb ∨ b = 2 * qb + 1 := by omega
      rcases h with h0 | h1
      · refine ⟨qb * (2 * a + 1 + 2 * qb), ?_⟩
        rw [h0]; ring
      · refine ⟨(2 * qb + 1) * (a + qb + 1), ?_⟩
        rw [h1]; ring
    rcases ha_even with ⟨ta, hta⟩
    rcases hb_even with ⟨tb, htb⟩
    exact ⟨⟨ta - b ^ 2, by linarith⟩, ⟨tb, by linarith⟩⟩
  intro z hz
  rintro ⟨p, q, r, hp, hq, hr, hnp, hnq, hnr, hsum⟩
  rcases hsq_mod8 p hp hnp with ⟨⟨up, hup⟩, ⟨vp, hvp⟩⟩
  rcases hsq_mod8 q hq hnq with ⟨⟨uq, huq⟩, ⟨vq, hvq⟩⟩
  rcases hsq_mod8 r hr hnr with ⟨⟨ur, hur⟩, ⟨vr, hvr⟩⟩
  have hre : z.re = (p ^ 2).re + (q ^ 2).re + (r ^ 2).re := by
    have := congrArg QuadraticAlgebra.re hsum
    simpa [add_assoc] using this.symm
  have him : z.im = (p ^ 2).im + (q ^ 2).im + (r ^ 2).im := by
    have := congrArg QuadraticAlgebra.im hsum
    simpa [add_assoc] using this.symm
  rcases hz with hre_ne | him_ne <;> omega
