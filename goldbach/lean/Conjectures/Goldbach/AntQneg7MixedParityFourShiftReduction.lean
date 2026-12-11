import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntQneg7MixedParityFourShiftReduction : (by
  classical
  exact ∀ k m : ℤ,
    QuadraticAlgebra.norm (⟨2 * k, 2 * m + 1⟩ : QuadraticAlgebra ℤ (-2) 1) % 2 = 0 ∧
    ((∃ p q : QuadraticAlgebra ℤ (-2) 1,
        Prime p ∧ Prime q ∧ p + q = ⟨2 * k, 2 * m + 1⟩) ↔
      (Prime (⟨2 * k, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k - 1, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k + 1, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1)))) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-2) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-2) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hunit_iff : ∀ z : QuadraticAlgebra ℤ (-2) 1, IsUnit z ↔ QuadraticAlgebra.norm z = 1 := by
    intro z
    constructor
    · intro hu
      obtain ⟨u, rfl⟩ := hu
      have hmul : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-2) 1) *
          QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 1 := by
        rw [← map_mul QuadraticAlgebra.norm]; simp
      have h1 := hnn (u : QuadraticAlgebra ℤ (-2) 1)
      have h2 := hnn ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1)
      have hp2 : 1 ≤ QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) := by
        by_contra hlt
        have hz : QuadraticAlgebra.norm ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      nlinarith
    · intro hn1
      refine isUnit_iff_exists_inv.mpr ⟨⟨z.re + z.im, -z.im⟩, ?_⟩
      ext <;> simp [QuadraticAlgebra.norm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hn1 ⊢
      · linarith
      · ring
  have hdvd_two_mul : ∀ x y : ℤ, 2 ∣ x * y → 2 ∣ x ∨ 2 ∣ y := by
    intro x y ⟨t, ht⟩
    by_cases hx : 2 ∣ x
    · exact Or.inl hx
    · right
      have hx_odd : x = 2 * (x / 2) + 1 := by
        have : x - 2 * (x / 2) = 0 ∨ x - 2 * (x / 2) = 1 := by omega
        rcases this with h0 | h1
        · exact (hx ⟨x / 2, by omega⟩).elim
        · omega
      refine ⟨t - (x / 2) * y, ?_⟩
      rw [hx_odd] at ht
      linarith
  have hdvd_w : ∀ z : QuadraticAlgebra ℤ (-2) 1, (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ 2 ∣ z.re := by
    intro z
    constructor
    · rintro ⟨c, hc⟩
      have hre := congrArg QuadraticAlgebra.re hc
      simp at hre
      exact ⟨-c.im, by linarith⟩
    · rintro ⟨t, ht⟩
      refine ⟨⟨z.im + t, -t⟩, ?_⟩
      ext <;> simp <;> linarith
  have hdvd_1mw : ∀ z : QuadraticAlgebra ℤ (-2) 1,
      (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ 2 ∣ (z.re + z.im) := by
    intro z
    constructor
    · rintro ⟨c, hc⟩
      have hre := congrArg QuadraticAlgebra.re hc
      have him := congrArg QuadraticAlgebra.im hc
      simp at hre him
      exact ⟨c.im, by linarith⟩
    · rintro ⟨t, ht⟩
      refine ⟨⟨-z.im, t⟩, ?_⟩
      ext <;> simp <;> linarith
  have hprime_w : Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    refine ⟨(by intro h; cases h), ?_, ?_⟩
    · rw [hunit_iff]; simp [QuadraticAlgebra.norm]
    · intro a b hab
      rw [hdvd_w] at hab
      rw [hdvd_w, hdvd_w]
      rcases hab with ⟨t, ht⟩
      have hre : (a * b).re = a.re * b.re - 2 * (a.im * b.im) := by simp; ring
      exact hdvd_two_mul a.re b.re ⟨t + a.im * b.im, by linarith⟩
  have hprime_negw : Prime (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    have hassoc : Associated (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) :=
      ⟨-1, by ext <;> decide⟩
    exact hassoc.prime hprime_w
  have hprime_1mw : Prime (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    refine ⟨(by intro h; cases h), ?_, ?_⟩
    · rw [hunit_iff]; simp [QuadraticAlgebra.norm]
    · intro a b hab
      rw [hdvd_1mw] at hab
      rw [hdvd_1mw, hdvd_1mw]
      rcases hab with ⟨t, ht⟩
      have hsum : (a * b).re + (a * b).im = (a.re + a.im) * (b.re + b.im) - 2 * (a.im * b.im) := by
        simp; ring
      exact hdvd_two_mul (a.re + a.im) (b.re + b.im) ⟨t + a.im * b.im, by linarith⟩
  have hprime_wm1 : Prime (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    have hassoc : Associated (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) :=
      ⟨-1, by ext <;> decide⟩
    exact hassoc.prime hprime_1mw
  have hnorm2_list : ∀ p : QuadraticAlgebra ℤ (-2) 1, QuadraticAlgebra.norm p = 2 →
      p = ⟨0, 1⟩ ∨ p = ⟨0, -1⟩ ∨ p = ⟨1, -1⟩ ∨ p = ⟨-1, 1⟩ := by
    intro p hp2
    have hf := hformula p
    have him : p.im = 1 ∨ p.im = -1 := by
      have : p.im ≤ -2 ∨ p.im = -1 ∨ p.im = 0 ∨ p.im = 1 ∨ 2 ≤ p.im := by omega
      rcases this with h | h | h | h | h
      · nlinarith
      · exact Or.inr h
      · have hre_c : p.re ≤ -2 ∨ p.re = -1 ∨ p.re = 0 ∨ p.re = 1 ∨ 2 ≤ p.re := by omega
        rcases hre_c with hr | hr | hr | hr | hr <;> nlinarith
      · exact Or.inl h
      · nlinarith
    rcases him with him1 | himm1
    · have hre : p.re = 0 ∨ p.re = -1 := by
        have : p.re ≤ -2 ∨ p.re = -1 ∨ p.re = 0 ∨ 1 ≤ p.re := by omega
        rcases this with h | h | h | h
        · nlinarith
        · exact Or.inr h
        · exact Or.inl h
        · nlinarith
      rcases hre with hre0 | hrem1
      · left; ext <;> simp [hre0, him1]
      · right; right; right; ext <;> simp [hrem1, him1]
    · have hre : p.re = 0 ∨ p.re = 1 := by
        have : p.re ≤ -1 ∨ p.re = 0 ∨ p.re = 1 ∨ 2 ≤ p.re := by omega
        rcases this with h | h | h | h
        · nlinarith
        · exact Or.inl h
        · exact Or.inr h
        · nlinarith
      rcases hre with hre0 | hre1
      · right; left; ext <;> simp [hre0, himm1]
      · right; right; left; ext <;> simp [hre1, himm1]
  have hnorm2_of_dvd : ∀ (p u : QuadraticAlgebra ℤ (-2) 1),
      Prime p → QuadraticAlgebra.norm u = 2 → u ∣ p → QuadraticAlgebra.norm p = 2 := by
    intro p u hp hu2 ⟨c, hc⟩
    have hdvd : p ∣ u * c := ⟨1, by rw [mul_one, hc]⟩
    have hppos : 1 ≤ QuadraticAlgebra.norm p := by
      have h1 := hnn p
      have hne0 : QuadraticAlgebra.norm p ≠ 0 := by
        intro h0
        have hf := hformula p
        have him0 : p.im = 0 := by nlinarith
        have hre0 : p.re = 0 := by nlinarith
        apply hp.ne_zero
        ext <;> simp [hre0, him0]
      omega
    have hpge2 : 2 ≤ QuadraticAlgebra.norm p := by
      have hne1 : QuadraticAlgebra.norm p ≠ 1 := fun h1 => hp.not_isUnit ((hunit_iff p).mpr h1)
      omega
    rcases hp.dvd_or_dvd hdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hmul : 2 = QuadraticAlgebra.norm p * QuadraticAlgebra.norm d := by
        have h := congrArg QuadraticAlgebra.norm hd
        rw [map_mul QuadraticAlgebra.norm, hu2] at h
        exact h
      have hnd := hnn d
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
      have hnd := hnn d
      have : QuadraticAlgebra.norm d = 0 ∨ 1 ≤ QuadraticAlgebra.norm d := by omega
      rcases this with hd0 | hd1
      · rw [hd0, mul_zero, mul_zero] at hmp; omega
      · nlinarith
  have hodd_im_prime : ∀ p : QuadraticAlgebra ℤ (-2) 1, Prime p → ¬ (2 ∣ p.im) →
      p = ⟨0, 1⟩ ∨ p = ⟨0, -1⟩ ∨ p = ⟨1, -1⟩ ∨ p = ⟨-1, 1⟩ := by
    intro p hp him_odd
    by_cases hre2 : 2 ∣ p.re
    · apply hnorm2_list p
      exact hnorm2_of_dvd p ⟨0, 1⟩ hp (by simp [QuadraticAlgebra.norm]) ((hdvd_w p).mpr hre2)
    · apply hnorm2_list p
      have hsum2 : 2 ∣ (p.re + p.im) := by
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
      exact hnorm2_of_dvd p ⟨1, -1⟩ hp (by simp [QuadraticAlgebra.norm]) ((hdvd_1mw p).mpr hsum2)
  intro k m
  refine ⟨?_, ?_⟩
  · have hnorm2 : QuadraticAlgebra.norm (⟨2 * k, 2 * m + 1⟩ : QuadraticAlgebra ℤ (-2) 1) =
        2 * (2 * k ^ 2 + 2 * k * m + k + 4 * m ^ 2 + 4 * m + 1) := by
      simp [QuadraticAlgebra.norm]
      ring
    rw [hnorm2]
    omega
  · constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hre_s : p.re + q.re = 2 * k := by
        have := congrArg QuadraticAlgebra.re hpq; simpa using this
      have him_s : p.im + q.im = 2 * m + 1 := by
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
        · left
          have hqeq : q = ⟨2 * k, 2 * m⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hqeq]
        · right; left
          have hqeq : q = ⟨2 * k, 2 * m + 2⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hqeq]
        · right; right; left
          have hqeq : q = ⟨2 * k - 1, 2 * m + 2⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hqeq]
        · right; right; right
          have hqeq : q = ⟨2 * k + 1, 2 * m⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hqeq]
      · rcases hodd_im_prime q hq hqodd with rfl | rfl | rfl | rfl
        · left
          have hpeq : p = ⟨2 * k, 2 * m⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hpeq]
        · right; left
          have hpeq : p = ⟨2 * k, 2 * m + 2⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hpeq]
        · right; right; left
          have hpeq : p = ⟨2 * k - 1, 2 * m + 2⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hpeq]
        · right; right; right
          have hpeq : p = ⟨2 * k + 1, 2 * m⟩ := by ext <;> (simp at hre_s him_s ⊢; omega)
          rwa [← hpeq]
    · rintro (h | h | h | h)
      · exact ⟨⟨0, 1⟩, ⟨2 * k, 2 * m⟩, hprime_w, h, by ext <;> (simp; try omega)⟩
      · exact ⟨⟨0, -1⟩, ⟨2 * k, 2 * m + 2⟩, hprime_negw, h, by ext <;> (simp; try omega)⟩
      · exact ⟨⟨1, -1⟩, ⟨2 * k - 1, 2 * m + 2⟩, hprime_1mw, h, by ext <;> (simp; try omega)⟩
      · exact ⟨⟨-1, 1⟩, ⟨2 * k + 1, 2 * m⟩, hprime_wm1, h, by ext <;> (simp; try omega)⟩
