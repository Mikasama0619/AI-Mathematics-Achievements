import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntZneg2OddReBinaryReduction : (by
  classical
  exact ∀ z : Zsqrtd (-2),
    z.re % 2 ≠ 0 →
    ((∃ p q : Zsqrtd (-2), Prime p ∧ Prime q ∧ p + q = z) ↔
      (Prime (z - ⟨0, 1⟩) ∨ Prime (z + ⟨0, 1⟩)))) := by
  have hnorm : ∀ w : Zsqrtd (-2), w.norm = w.re * w.re + 2 * (w.im * w.im) := by
    intro w; simp [Zsqrtd.norm_def]; ring
  have hnn : ∀ w : Zsqrtd (-2), 0 ≤ w.norm := fun w => by have := hnorm w; nlinarith
  have hunit_iff : ∀ w : Zsqrtd (-2), IsUnit w ↔ w.norm = 1 := by
    intro w
    constructor
    · intro hu
      obtain ⟨u, rfl⟩ := hu
      have hmul : (u : Zsqrtd (-2)).norm * ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm = 1 := by
        rw [← Zsqrtd.norm_mul]; simp
      have h1 := hnn (u : Zsqrtd (-2))
      have h2 := hnn ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2))
      have hp2 : 1 ≤ ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm := by
        by_contra hlt
        have hz : ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      nlinarith
    · intro hn1
      refine isUnit_iff_exists_inv.mpr ⟨⟨w.re, -w.im⟩, ?_⟩
      have hn := hnorm w
      ext <;> simp <;> linarith
  have hdvd_i : ∀ w : Zsqrtd (-2), (⟨0, 1⟩ : Zsqrtd (-2)) ∣ w ↔ 2 ∣ w.re := by
    intro w
    constructor
    · rintro ⟨c, hc⟩
      have hre := congrArg Zsqrtd.re hc
      simp at hre
      exact ⟨-c.im, by linarith⟩
    · rintro ⟨m, hm⟩
      refine ⟨⟨w.im, -m⟩, ?_⟩
      ext <;> simp <;> linarith
  have hprime_i : Prime (⟨0, 1⟩ : Zsqrtd (-2)) := by
    refine ⟨(by intro h; cases h), ?_, ?_⟩
    · rw [hunit_iff]; simp [Zsqrtd.norm_def]
    · intro a b hab
      rw [hdvd_i] at hab
      rw [hdvd_i, hdvd_i]
      rcases hab with ⟨m, hm⟩
      have hre : (a * b).re = a.re * b.re - 2 * (a.im * b.im) := by simp; ring
      have hmul2 : 2 ∣ a.re * b.re := ⟨m + a.im * b.im, by linarith⟩
      rcases hmul2 with ⟨k, hk⟩
      by_cases ha : 2 ∣ a.re
      · exact Or.inl ha
      · right
        have ha_odd : a.re = 2 * (a.re / 2) + 1 := by
          have : a.re - 2 * (a.re / 2) = 0 ∨ a.re - 2 * (a.re / 2) = 1 := by omega
          rcases this with h0 | h1
          · exact (ha ⟨a.re / 2, by omega⟩).elim
          · omega
        refine ⟨k - (a.re / 2) * b.re, ?_⟩
        rw [ha_odd] at hk
        linarith
  have hprime_negi : Prime (⟨0, -1⟩ : Zsqrtd (-2)) := by
    have hassoc : Associated (⟨0, 1⟩ : Zsqrtd (-2)) (⟨0, -1⟩ : Zsqrtd (-2)) := by
      refine ⟨-1, ?_⟩
      ext <;> decide
    exact hassoc.prime hprime_i
  have heven_prime : ∀ p : Zsqrtd (-2), Prime p → 2 ∣ p.re →
      p = ⟨0, 1⟩ ∨ p = ⟨0, -1⟩ := by
    intro p hp h2
    obtain ⟨c, hc⟩ := (hdvd_i p).mpr h2
    have hdvd : p ∣ (⟨0, 1⟩ : Zsqrtd (-2)) * c := ⟨1, by rw [mul_one, hc]⟩
    rcases hp.dvd_or_dvd hdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hmul : 2 = p.norm * d.norm := by
        have h := congrArg Zsqrtd.norm hd
        rw [Zsqrtd.norm_mul] at h
        simpa [Zsqrtd.norm_def] using h
      have hnp : 2 ≤ p.norm := by
        have h1 := hnn p
        have hpne0 : p.norm ≠ 0 := by
          intro h0
          have hn := hnorm p
          have : p.re = 0 ∧ p.im = 0 := ⟨by nlinarith, by nlinarith⟩
          apply hp.ne_zero
          ext <;> simp [this.1, this.2]
        have hpne1 : p.norm ≠ 1 := fun h1 => hp.not_isUnit ((hunit_iff p).mpr h1)
        omega
      have hnd := hnn d
      have hnd1 : 1 ≤ d.norm := by
        by_contra hlt
        have hz : d.norm = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      have hnp2 : p.norm = 2 := by nlinarith
      have hn := hnorm p
      have him_cases : p.im ≤ -2 ∨ p.im = -1 ∨ p.im = 0 ∨ p.im = 1 ∨ 2 ≤ p.im := by omega
      rcases him_cases with h | h | h | h | h
      · nlinarith
      · right
        have hre0 : p.re = 0 := by nlinarith
        ext <;> simp [hre0, h]
      · have hre_cases : p.re ≤ -2 ∨ p.re = -1 ∨ p.re = 0 ∨ p.re = 1 ∨ 2 ≤ p.re := by omega
        rcases hre_cases with hr | hr | hr | hr | hr <;> nlinarith
      · left
        have hre0 : p.re = 0 := by nlinarith
        ext <;> simp [hre0, h]
      · nlinarith
    · exfalso
      have hmp : p.norm = 2 * c.norm := by
        have h := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul] at h
        simpa [Zsqrtd.norm_def] using h
      have hmc : c.norm = p.norm * d.norm := by
        rw [hd, Zsqrtd.norm_mul]
      have hppos : 1 ≤ p.norm := by
        have h1 := hnn p
        have hpne0 : p.norm ≠ 0 := by
          intro h0
          have hn := hnorm p
          have : p.re = 0 ∧ p.im = 0 := ⟨by nlinarith, by nlinarith⟩
          apply hp.ne_zero
          ext <;> simp [this.1, this.2]
        omega
      have hnd := hnn d
      rw [hmc] at hmp
      have : d.norm = 0 ∨ 1 ≤ d.norm := by omega
      rcases this with hd0 | hd1
      · rw [hd0, mul_zero, mul_zero] at hmp; omega
      · nlinarith
  intro z hzodd
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hre_sum : p.re + q.re = z.re := by
      have := congrArg Zsqrtd.re hpq; simpa using this
    have hpar : 2 ∣ p.re ∨ 2 ∣ q.re := by
      by_cases hp2 : p.re - 2 * (p.re / 2) = 0
      · left; exact ⟨p.re / 2, by omega⟩
      · right; exact ⟨q.re / 2, by omega⟩
    rcases hpar with hp2 | hq2
    · rcases heven_prime p hp hp2 with rfl | rfl
      · left
        have hqeq : z - ⟨0, 1⟩ = q := by rw [← hpq]; ring
        rwa [hqeq]
      · right
        have hqeq : z + ⟨0, 1⟩ = q := by
          rw [← hpq]; ext <;> simp <;> ring
        rwa [hqeq]
    · rcases heven_prime q hq hq2 with rfl | rfl
      · left
        have hpeq : z - ⟨0, 1⟩ = p := by rw [← hpq]; ring
        rwa [hpeq]
      · right
        have hpeq : z + ⟨0, 1⟩ = p := by
          rw [← hpq]; ext <;> simp <;> ring
        rwa [hpeq]
  · rintro (h | h)
    · exact ⟨⟨0, 1⟩, z - ⟨0, 1⟩, hprime_i, h, by ring⟩
    · exact ⟨⟨0, -1⟩, z + ⟨0, 1⟩, hprime_negi, h, by ext <;> simp <;> ring⟩
