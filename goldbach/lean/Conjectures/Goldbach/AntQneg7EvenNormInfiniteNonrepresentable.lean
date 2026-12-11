import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentable : (by
  classical
  exact ∀ t : ℤ, 1 ≤ t →
    QuadraticAlgebra.norm (⟨66 * t + 2, 1⟩ : QuadraticAlgebra ℤ (-2) 1) % 2 = 0 ∧
    ¬ ∃ p q : QuadraticAlgebra ℤ (-2) 1,
      Prime p ∧ Prime q ∧ p + q = ⟨66 * t + 2, 1⟩) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-2) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-2) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hnot_prime_of_mul : ∀ a b : QuadraticAlgebra ℤ (-2) 1,
      2 ≤ QuadraticAlgebra.norm a → 2 ≤ QuadraticAlgebra.norm b → ¬ Prime (a * b) := by
    intro a b ha hb hp
    have hnab : QuadraticAlgebra.norm (a * b) = QuadraticAlgebra.norm a * QuadraticAlgebra.norm b :=
      map_mul QuadraticAlgebra.norm a b
    have hpdvd : a * b ∣ a * b := dvd_refl _
    rcases hp.dvd_or_dvd hpdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hm := congrArg QuadraticAlgebra.norm hc
      rw [map_mul QuadraticAlgebra.norm, hnab] at hm
      have hnc := hnn c
      have hnc1 : 1 ≤ QuadraticAlgebra.norm c := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm c = 0 := by omega
        rw [hz, mul_zero] at hm; omega
      have hbc : 2 ≤ QuadraticAlgebra.norm b * QuadraticAlgebra.norm c := by nlinarith
      have hmul : QuadraticAlgebra.norm a * (QuadraticAlgebra.norm b * QuadraticAlgebra.norm c) = QuadraticAlgebra.norm a := by
        linarith
      nlinarith
    · have hm := congrArg QuadraticAlgebra.norm hc
      rw [map_mul QuadraticAlgebra.norm, hnab] at hm
      have hnc := hnn c
      have hnc1 : 1 ≤ QuadraticAlgebra.norm c := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm c = 0 := by omega
        rw [hz, mul_zero] at hm; omega
      have hac : 2 ≤ QuadraticAlgebra.norm a * QuadraticAlgebra.norm c := by nlinarith
      have hmul : QuadraticAlgebra.norm b * (QuadraticAlgebra.norm a * QuadraticAlgebra.norm c) = QuadraticAlgebra.norm b := by
        linarith
      nlinarith
  have hdvd_w : ∀ z : QuadraticAlgebra ℤ (-2) 1, 2 ∣ z.re → (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
    intro z ⟨s, hs⟩
    refine ⟨⟨z.im + s, -s⟩, ?_⟩
    ext <;> (simp; try omega)
  have hdvd_1mw : ∀ z : QuadraticAlgebra ℤ (-2) 1, 2 ∣ (z.re + z.im) → (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
    intro z ⟨s, hs⟩
    refine ⟨⟨-z.im, s⟩, ?_⟩
    ext <;> (simp; try omega)
  have hnorm2_list : ∀ z : QuadraticAlgebra ℤ (-2) 1, QuadraticAlgebra.norm z = 2 →
      z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, -1⟩ ∨ z = ⟨-1, 1⟩ := by
    intro z hn2
    have hf := hformula z
    rw [hn2] at hf
    have him_sq : z.im ^ 2 ≤ 1 := by nlinarith
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
      have : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases him_cases with h | h | h
    · rw [h] at hf
      have hre_cases : z.re = 0 ∨ z.re = 1 := by
        have : (2 * z.re - 1) ^ 2 = 1 := by linarith
        have : (2 * z.re - 2) * (2 * z.re) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> omega
      rcases hre_cases with hr | hr
      · right; left; ext <;> simp [h, hr]
      · right; right; left; ext <;> simp [h, hr]
    · exfalso
      rw [h] at hf
      have : z.re ^ 2 = 2 := by linarith
      have : z.re ≤ 1 → -1 ≤ z.re → z.re ^ 2 ≤ 1 := by intro h1 h2; nlinarith
      have : 2 ≤ z.re → 4 ≤ z.re ^ 2 := by intro h1; nlinarith
      have : z.re ≤ -2 → 4 ≤ z.re ^ 2 := by intro h1; nlinarith
      omega
    · rw [h] at hf
      have hre_cases : z.re = 0 ∨ z.re = -1 := by
        have : (2 * z.re + 1) ^ 2 = 1 := by linarith
        have : (2 * z.re + 2) * (2 * z.re) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> omega
      rcases hre_cases with hr | hr
      · left; ext <;> simp [h, hr]
      · right; right; right; ext <;> simp [h, hr]
  have hnorm2_of_dvd : ∀ p u : QuadraticAlgebra ℤ (-2) 1,
      Prime p → QuadraticAlgebra.norm u = 2 → u ∣ p → QuadraticAlgebra.norm p = 2 := by
    intro p u hp hu2 ⟨c, hc⟩
    have hpdvd : p ∣ u * c := ⟨1, by rw [mul_one, hc]⟩
    rcases hp.dvd_or_dvd hpdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hmul : QuadraticAlgebra.norm u = QuadraticAlgebra.norm p * QuadraticAlgebra.norm d := by
        rw [hd, map_mul QuadraticAlgebra.norm]
      rw [hu2] at hmul
      have hnp := hnn p
      have hnd := hnn d
      have hnp2 : 2 ≤ QuadraticAlgebra.norm p := by
        have hnp_ne0 : QuadraticAlgebra.norm p ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; omega
        have hnp_ne1 : QuadraticAlgebra.norm p ≠ 1 := by
          intro h1
          apply hp.not_isUnit
          refine isUnit_iff_exists_inv.mpr ⟨⟨p.re + p.im, -p.im⟩, ?_⟩
          ext <;> simp [QuadraticAlgebra.norm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h1 ⊢
          · linarith
          · ring
        omega
      have hnd1 : 1 ≤ QuadraticAlgebra.norm d := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm d = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      nlinarith
    · exfalso
      have hmp : QuadraticAlgebra.norm p = 2 * QuadraticAlgebra.norm c := by
        have h := congrArg QuadraticAlgebra.norm hc
        rw [map_mul QuadraticAlgebra.norm, hu2] at h
        exact h
      have hmc : QuadraticAlgebra.norm c = QuadraticAlgebra.norm p * QuadraticAlgebra.norm d := by
        rw [hd, map_mul QuadraticAlgebra.norm]
      rw [hmc] at hmp
      have hnp_pos : 1 ≤ QuadraticAlgebra.norm p := by
        have hnp := hnn p
        by_contra hlt
        have hz : QuadraticAlgebra.norm p = 0 := by omega
        have hf := hformula p; rw [hz] at hf
        have him0 : p.im = 0 := by nlinarith
        have hre0 : p.re = 0 := by nlinarith
        exact hp.ne_zero (by ext <;> simp [hre0, him0])
      have hnd := hnn d
      have hnd1 : 1 ≤ QuadraticAlgebra.norm d := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm d = 0 := by omega
        rw [hz, mul_zero, mul_zero] at hmp; omega
      nlinarith
  have hodd_im_prime : ∀ p : QuadraticAlgebra ℤ (-2) 1, Prime p → ¬ (2 ∣ p.im) →
      p = ⟨0, 1⟩ ∨ p = ⟨0, -1⟩ ∨ p = ⟨1, -1⟩ ∨ p = ⟨-1, 1⟩ := by
    intro p hp him_odd
    by_cases hre2 : 2 ∣ p.re
    · exact hnorm2_list p (hnorm2_of_dvd p ⟨0, 1⟩ hp (by simp [QuadraticAlgebra.norm]) (hdvd_w p hre2))
    · have hsum2 : 2 ∣ (p.re + p.im) := by
        have hr1 : p.re - 2 * (p.re / 2) = 1 := by
          have : p.re - 2 * (p.re / 2) = 0 ∨ p.re - 2 * (p.re / 2) = 1 := by omega
          rcases this with h0 | h1
          · exact (hre2 ⟨p.re / 2, by omega⟩).elim
          · exact h1
        have hi1 : p.im - 2 * (p.im / 2) = 1 := by
          have : p.im - 2 * (p.im / 2) = 0 ∨ p.im - 2 * (p.im / 2) = 1 := by omega
          rcases this with h0 | h1
          · exact (him_odd ⟨p.im / 2, by omega⟩).elim
          · exact h1
        exact ⟨p.re / 2 + p.im / 2 + 1, by omega⟩
      exact hnorm2_list p (hnorm2_of_dvd p ⟨1, -1⟩ hp (by simp [QuadraticAlgebra.norm]) (hdvd_1mw p hsum2))
  intro t ht
  refine ⟨?_, ?_⟩
  · have hnorm2 : QuadraticAlgebra.norm (⟨66 * t + 2, 1⟩ : QuadraticAlgebra ℤ (-2) 1) =
        2 * (2178 * t ^ 2 + 165 * t + 4) := by
      simp [QuadraticAlgebra.norm]; ring
    rw [hnorm2]; omega
  · have hmul_def : ∀ x y : QuadraticAlgebra ℤ (-2) 1,
        (x * y).re = x.re * y.re - 2 * x.im * y.im ∧
        (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := by
      intro x y
      exact ⟨by simp; try ring, by simp; try ring⟩
    have hnp1 : ¬ Prime (⟨66 * t + 2, 0⟩ : QuadraticAlgebra ℤ (-2) 1) := by
      have heq : (⟨66 * t + 2, 0⟩ : QuadraticAlgebra ℤ (-2) 1) = ⟨2, 0⟩ * ⟨33 * t + 1, 0⟩ := by
        ext
        · rw [(hmul_def _ _).1]; ring
        · rw [(hmul_def _ _).2]; ring
      rw [heq]
      apply hnot_prime_of_mul
      · have h4 := hformula ⟨2, 0⟩; dsimp only at h4; omega
      · have h4 := hformula ⟨33 * t + 1, 0⟩; dsimp only at h4; nlinarith
    have hnp2 : ¬ Prime (⟨66 * t + 2, 2⟩ : QuadraticAlgebra ℤ (-2) 1) := by
      have heq : (⟨66 * t + 2, 2⟩ : QuadraticAlgebra ℤ (-2) 1) = ⟨2, 0⟩ * ⟨33 * t + 1, 1⟩ := by
        ext
        · rw [(hmul_def _ _).1]; ring
        · rw [(hmul_def _ _).2]; ring
      rw [heq]
      apply hnot_prime_of_mul
      · have h4 := hformula ⟨2, 0⟩; dsimp only at h4; omega
      · have h4 := hformula ⟨33 * t + 1, 1⟩; dsimp only at h4; nlinarith
    have hnp3 : ¬ Prime (⟨66 * t + 1, 2⟩ : QuadraticAlgebra ℤ (-2) 1) := by
      have heq : (⟨66 * t + 1, 2⟩ : QuadraticAlgebra ℤ (-2) 1) = ⟨1, 2⟩ * ⟨18 * t + 1, -12 * t⟩ := by
        ext
        · rw [(hmul_def _ _).1]; ring
        · rw [(hmul_def _ _).2]; ring
      rw [heq]
      apply hnot_prime_of_mul
      · have h4 := hformula ⟨1, 2⟩; dsimp only at h4; omega
      · have h4 := hformula ⟨18 * t + 1, -12 * t⟩; dsimp only at h4; nlinarith
    have hnp4 : ¬ Prime (⟨66 * t + 3, 0⟩ : QuadraticAlgebra ℤ (-2) 1) := by
      have heq : (⟨66 * t + 3, 0⟩ : QuadraticAlgebra ℤ (-2) 1) = ⟨3, 0⟩ * ⟨22 * t + 1, 0⟩ := by
        ext
        · rw [(hmul_def _ _).1]; ring
        · rw [(hmul_def _ _).2]; ring
      rw [heq]
      apply hnot_prime_of_mul
      · have h4 := hformula ⟨3, 0⟩; dsimp only at h4; omega
      · have h4 := hformula ⟨22 * t + 1, 0⟩; dsimp only at h4; nlinarith
    rintro ⟨p, q, hp, hq, hpq⟩
    have hre_s : p.re + q.re = 66 * t + 2 := by
      have := congrArg QuadraticAlgebra.re hpq; simpa using this
    have him_s : p.im + q.im = 1 := by
      have := congrArg QuadraticAlgebra.im hpq; simpa using this
    have hnot_both_even : ¬ (2 ∣ p.im) ∨ ¬ (2 ∣ q.im) := by
      by_cases hp2 : 2 ∣ p.im
      · right
        rcases hp2 with ⟨a, ha⟩
        rintro ⟨b, hb⟩
        omega
      · exact Or.inl hp2
    rcases hnot_both_even with hpodd | hqodd
    · rcases hodd_im_prime p hp hpodd with rfl | rfl | rfl | rfl
      · exact hnp1 (by convert hq using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp2 (by convert hq using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp3 (by convert hq using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp4 (by convert hq using 1; ext <;> (simp at hre_s him_s ⊢; omega))
    · rcases hodd_im_prime q hq hqodd with rfl | rfl | rfl | rfl
      · exact hnp1 (by convert hp using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp2 (by convert hp using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp3 (by convert hp using 1; ext <;> (simp at hre_s him_s ⊢; omega))
      · exact hnp4 (by convert hp using 1; ext <;> (simp at hre_s him_s ⊢; omega))
