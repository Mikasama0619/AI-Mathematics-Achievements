import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntZneg5OddClassInfiniteIrreducibleSums : (by
  classical
  exact ∀ N : ℕ, ∃ z : Zsqrtd (-5),
    N ≤ z.norm.natAbs ∧ (z.re + z.im) % 2 ≠ 0 ∧
    (¬ ∃ p q : Zsqrtd (-5), Prime p ∧ Prime q ∧ p + q = z) ∧
    (∃ u v : Zsqrtd (-5), Irreducible u ∧ Irreducible v ∧ u + v = z)) := by
  have hnorm_eq : ∀ z : Zsqrtd (-5), z.norm = z.re ^ 2 + 5 * z.im ^ 2 := by
    intro z
    rw [Zsqrtd.norm_def]
    ring
  have hnn : ∀ z : Zsqrtd (-5), 0 ≤ z.norm := by
    intro z
    rw [hnorm_eq]
    nlinarith
  have hzero_of_norm : ∀ z : Zsqrtd (-5), z.norm = 0 → z = 0 := by
    intro z hz
    rw [hnorm_eq] at hz
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    ext
    · simpa using hre
    · simpa using him
  have hsq_ge1 : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := by
    intro x hx
    have h : 1 ≤ x ∨ x ≤ -1 := by omega
    rcases h with h | h <;> nlinarith
  have hunit_iff : ∀ z : Zsqrtd (-5), IsUnit z ↔ z.norm = 1 := by
    intro z
    constructor
    · rintro ⟨u, rfl⟩
      have hmul : ((u : Zsqrtd (-5))).norm * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 1 := by
        rw [← Zsqrtd.norm_mul]
        simp
      have h1 := hnn (u : Zsqrtd (-5))
      have h2 := hnn ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5))
      have hp2 : 1 ≤ ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm := by
        by_contra hlt
        have hz : ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      nlinarith
    · intro hn1
      rw [hnorm_eq] at hn1
      have him0 : z.im = 0 := by
        by_contra hne
        have := hsq_ge1 z.im hne
        nlinarith
      rw [him0] at hn1
      have hre1 : z.re = 1 ∨ z.re = -1 := by
        have hsq : z.re ^ 2 = 1 := by linarith
        have : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      rcases hre1 with hre | hre
      · have hz : z = 1 := by ext <;> simp [hre, him0]
        rw [hz]; exact isUnit_one
      · have hz : z = -1 := by ext <;> simp [hre, him0]
        rw [hz]; exact isUnit_one.neg
  have hno_norm2 : ∀ z : Zsqrtd (-5), z.norm ≠ 2 := by
    intro z hz
    rw [hnorm_eq] at hz
    have him0 : z.im = 0 := by
      by_contra hne
      have := hsq_ge1 z.im hne
      nlinarith
    rw [him0] at hz
    have hsq : z.re ^ 2 = 2 := by linarith
    have : z.re ≤ 1 → z.re ≥ -1 → z.re ^ 2 ≤ 1 := by intro h1 h2; nlinarith
    have : z.re ≥ 2 → z.re ^ 2 ≥ 4 := by intro h; nlinarith
    have : z.re ≤ -2 → z.re ^ 2 ≥ 4 := by intro h; nlinarith
    omega
  have hirr_two : Irreducible (⟨2, 0⟩ : Zsqrtd (-5)) := by
    refine ⟨?_, ?_⟩
    · rw [hunit_iff, hnorm_eq]; norm_num
    · intro a b hab
      have hm : (⟨2, 0⟩ : Zsqrtd (-5)).norm = a.norm * b.norm := by
        rw [hab, Zsqrtd.norm_mul]
      have h2n : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by rw [hnorm_eq]; norm_num
      rw [h2n] at hm
      have ha := hnn a
      have hb := hnn b
      by_cases ha1 : a.norm = 1
      · exact Or.inl ((hunit_iff a).mpr ha1)
      · by_cases hb1 : b.norm = 1
        · exact Or.inr ((hunit_iff b).mpr hb1)
        · exfalso
          have ha2 : 2 ≤ a.norm := by
            by_contra hlt
            have ha0 : a.norm = 0 := by omega
            rw [ha0, zero_mul] at hm; omega
          have hb2 : 2 ≤ b.norm := by
            by_contra hlt
            have hb0 : b.norm = 0 := by omega
            rw [hb0, mul_zero] at hm; omega
          have ha_eq2 : a.norm = 2 := by nlinarith
          exact hno_norm2 a ha_eq2
  have hno_even_prime : ∀ q : Zsqrtd (-5), Prime q → ¬ (2 ∣ (q.re + q.im)) := by
    intro q hq ⟨s, hs⟩
    let t : Zsqrtd (-5) := ⟨(q.re - 5 * q.im) / 2, s⟩
    have hqt : (⟨2, 0⟩ : Zsqrtd (-5)) * t = q * ⟨1, 1⟩ := by
      ext
      · simp [t]
        omega
      · simp [t]
        omega
    have hdvd_prod : q ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * t := ⟨⟨1, 1⟩, hqt⟩
    rcases hq.dvd_or_dvd hdvd_prod with hq2 | hqt_dvd
    · rcases hq2 with ⟨c, hc⟩
      have hm : (⟨2, 0⟩ : Zsqrtd (-5)).norm = q.norm * c.norm := by
        rw [hc, Zsqrtd.norm_mul]
      have h2n : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by rw [hnorm_eq]; norm_num
      rw [h2n] at hm
      have hqn := hnn q
      have hcn := hnn c
      have hq_ne1 : q.norm ≠ 1 := fun h => hq.not_isUnit ((hunit_iff q).mpr h)
      have hq_ne0 : q.norm ≠ 0 := fun h => hq.ne_zero (hzero_of_norm q h)
      have hq_ne2 : q.norm ≠ 2 := hno_norm2 q
      have hq_ge3 : 3 ≤ q.norm := by omega
      have hc1 : c.norm = 1 := by
        have hc_ne0 : c.norm ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hm; omega
        nlinarith
      have huc : IsUnit c := (hunit_iff c).mpr hc1
      rcases huc with ⟨u, rfl⟩
      have h2dvdq : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ q := by
        refine ⟨((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)), ?_⟩
        calc q = q * ((u : Zsqrtd (-5)) * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5))) := by simp
          _ = (q * (u : Zsqrtd (-5))) * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)) := by ring
          _ = ⟨2, 0⟩ * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)) := by rw [← hc]
      have h6 : (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨3, 0⟩ := by
        ext <;> simp
      have hqdvd6 : q ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ := by
        rw [h6]
        exact dvd_trans ⟨(u : Zsqrtd (-5)), hc⟩ (dvd_mul_right _ _)
      rcases hq.dvd_or_dvd hqdvd6 with h1 | h2
      · rcases dvd_trans h2dvdq h1 with ⟨w, hw⟩
        have hre := congrArg Zsqrtd.re hw
        simp at hre
        omega
      · rcases dvd_trans h2dvdq h2 with ⟨w, hw⟩
        have hre := congrArg Zsqrtd.re hw
        simp at hre
        omega
    · rcases hqt_dvd with ⟨c, hc⟩
      have hnorm_qt : (⟨2, 0⟩ : Zsqrtd (-5)).norm * t.norm = q.norm * (⟨1, 1⟩ : Zsqrtd (-5)).norm := by
        rw [← Zsqrtd.norm_mul, ← Zsqrtd.norm_mul, hqt]
      have h2n : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by rw [hnorm_eq]; norm_num
      have h11n : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by rw [hnorm_eq]; norm_num
      rw [h2n, h11n, hc, Zsqrtd.norm_mul] at hnorm_qt
      have hq_pos : 1 ≤ q.norm := by
        have hqn := hnn q
        have hq_ne0 : q.norm ≠ 0 := fun h => hq.ne_zero (hzero_of_norm q h)
        omega
      have : q.norm * (4 * c.norm - 6) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h46
      · omega
      · omega
  have hexists_prime_mod4_3 : ∀ n : ℕ, (∃ q : ℕ, n = 4 * q + 3) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (∃ r : ℕ, p = 4 * r + 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨qn, hqn⟩
      have hne1 : n ≠ 1 := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : ¬ (2 ∣ p) := by
        intro hp2
        rcases dvd_trans hp2 hpdvd with ⟨k, hk⟩
        omega
      have hp_cases : (∃ r : ℕ, p = 4 * r + 1) ∨ (∃ r : ℕ, p = 4 * r + 3) := by
        have h4 : p - 4 * (p / 4) = 0 ∨ p - 4 * (p / 4) = 1 ∨ p - 4 * (p / 4) = 2 ∨ p - 4 * (p / 4) = 3 := by omega
        rcases h4 with h0 | h1 | h2 | h3
        · exact (hp_odd ⟨2 * (p / 4), by omega⟩).elim
        · exact Or.inl ⟨p / 4, by omega⟩
        · exact (hp_odd ⟨2 * (p / 4) + 1, by omega⟩).elim
        · exact Or.inr ⟨p / 4, by omega⟩
      rcases hp_cases with ⟨rp, hrp⟩ | hp3
      · rcases hpdvd with ⟨m, hm⟩
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p := hp.two_le
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            rw [this, mul_zero] at hm; omega
          nlinarith
        have hm_mod4 : ∃ rm : ℕ, m = 4 * rm + 3 := by
          let qm := m / 4
          let rm := m - 4 * qm
          have hrm : rm = 0 ∨ rm = 1 ∨ rm = 2 ∨ rm = 3 := by omega
          have hm_eq : m = 4 * qm + rm := by omega
          have hcalc : n = 4 * (4 * rp * qm + rp * rm + qm) + rm := by
            calc n = p * m := hm
              _ = (4 * rp + 1) * (4 * qm + rm) := by rw [hrp, hm_eq]
              _ = 4 * (4 * rp * qm + rp * rm + qm) + rm := by ring
          have hrm3 : rm = 3 := by omega
          exact ⟨qm, by omega⟩
        rcases ih m hm_lt hm_mod4 with ⟨q, hqp, hqdvd, hq3⟩
        exact ⟨q, hqp, dvd_trans hqdvd ⟨p, by rw [hm, mul_comm]⟩, hq3⟩
      · exact ⟨p, hp, hpdvd, hp3⟩
  have hirr_p3 : ∀ p : ℕ, p.Prime → (∃ r : ℕ, p = 4 * r + 3) → Irreducible (⟨(p : ℤ), 0⟩ : Zsqrtd (-5)) := by
    intro p hp ⟨rp, hrp⟩
    refine ⟨?_, ?_⟩
    · rw [hunit_iff, hnorm_eq]
      have hp_ge3 : 3 ≤ p := by omega
      have : (p : ℤ) ^ 2 ≥ 9 := by nlinarith
      linarith
    · intro a b hab
      have hm : (⟨(p : ℤ), 0⟩ : Zsqrtd (-5)).norm = a.norm * b.norm := by
        rw [hab, Zsqrtd.norm_mul]
      have hpn : (⟨(p : ℤ), 0⟩ : Zsqrtd (-5)).norm = (p : ℤ) ^ 2 := by
        rw [hnorm_eq]; ring
      rw [hpn] at hm
      have ha_nn := hnn a
      have hb_nn := hnn b
      have hnat : a.norm.natAbs * b.norm.natAbs = p * p := by
        zify
        rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
        linarith
      by_cases ha1 : a.norm.natAbs = 1
      · left
        rw [hunit_iff]
        omega
      · by_cases hb1 : b.norm.natAbs = 1
        · right
          rw [hunit_iff]
          omega
        · exfalso
          have hpa_or_b : p ∣ a.norm.natAbs ∨ p ∣ b.norm.natAbs := by
            apply hp.dvd_mul.mp
            exact ⟨p, hnat⟩
          have hpa : p ∣ a.norm.natAbs := by
            rcases hpa_or_b with h | ⟨k, hk⟩
            · exact h
            · rw [hk] at hnat
              have hk_eq : a.norm.natAbs * k = p := by
                have hp_pos : 0 < p := hp.pos
                nlinarith
              have hdiv : a.norm.natAbs ∣ p := ⟨k, hk_eq.symm⟩
              rcases (Nat.dvd_prime hp).mp hdiv with h1 | h2
              · exact (ha1 h1).elim
              · rw [h2]
          rcases hpa with ⟨k, hk⟩
          have hk_mul : k * b.norm.natAbs = p := by
            rw [hk] at hnat
            have hp_pos : 0 < p := hp.pos
            nlinarith
          have hk_dvd : k ∣ p := ⟨b.norm.natAbs, hk_mul.symm⟩
          have hk1 : k = 1 := by
            rcases (Nat.dvd_prime hp).mp hk_dvd with h1 | h2
            · exact h1
            · rw [h2] at hk_mul
              have hp_pos : 0 < p := hp.pos
              have : b.norm.natAbs = 1 := by nlinarith
              exact (hb1 this).elim
          have ha_eq_p : a.norm = (p : ℤ) := by
            have : a.norm.natAbs = p := by rw [hk, hk1, mul_one]
            omega
          rw [hnorm_eq] at ha_eq_p
          let q1 : ℤ := a.re / 2
          let q2 : ℤ := a.im / 2
          let r1 : ℤ := a.re - 2 * q1
          let r2 : ℤ := a.im - 2 * q2
          have hr1 : r1 = 0 ∨ r1 = 1 := by omega
          have hr2 : r2 = 0 ∨ r2 = 1 := by omega
          have h1 : a.re = 2 * q1 + r1 := by omega
          have h2 : a.im = 2 * q2 + r2 := by omega
          have hdecomp : (p : ℤ) = 4 * (q1 ^ 2 + q1 * r1 + 5 * q2 ^ 2 + 5 * q2 * r2) + r1 ^ 2 + 5 * r2 ^ 2 := by
            calc (p : ℤ) = a.re ^ 2 + 5 * a.im ^ 2 := ha_eq_p.symm
              _ = (2 * q1 + r1) ^ 2 + 5 * (2 * q2 + r2) ^ 2 := by rw [h1, h2]
              _ = 4 * (q1 ^ 2 + q1 * r1 + 5 * q2 ^ 2 + 5 * q2 * r2) + r1 ^ 2 + 5 * r2 ^ 2 := by ring
          have hp_int : (p : ℤ) = 4 * (rp : ℤ) + 3 := by omega
          rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;> (rw [h1', h2'] at hdecomp; omega)
  intro N
  let K : ℕ := max N 3
  have hK_ge3 : 3 ≤ K := le_max_right N 3
  have hK_geN : N ≤ K := le_max_left N 3
  have hfact_pos : 1 ≤ K.factorial := Nat.factorial_pos K
  let M : ℕ := 4 * K.factorial - 1
  have hM_mod4 : ∃ q : ℕ, M = 4 * q + 3 := ⟨K.factorial - 1, by omega⟩
  rcases hexists_prime_mod4_3 M hM_mod4 with ⟨p, hp, hpdvdM, ⟨rp, hrp⟩⟩
  have hp_geN : N ≤ p := by
    by_contra hlt
    have hp_leK : p ≤ K := by omega
    have hp_dvd_fact : p ∣ K.factorial := Nat.dvd_factorial hp.pos hp_leK
    have hp_dvd_4fact : p ∣ 4 * K.factorial := dvd_mul_of_dvd_right hp_dvd_fact 4
    have hsub : 4 * K.factorial - M = 1 := by omega
    have hp_dvd_1 : p ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd_4fact hpdvdM
    exact hp.not_dvd_one hp_dvd_1
  refine ⟨⟨(p : ℤ) + 2, 0⟩, ?_, ?_, ?_, ?_⟩
  · have hzn : (⟨(p : ℤ) + 2, 0⟩ : Zsqrtd (-5)).norm = ((p : ℤ) + 2) ^ 2 := by
      rw [hnorm_eq]; ring
    rw [hzn]
    have hsq : (N : ℤ) ≤ ((p : ℤ) + 2) ^ 2 := by nlinarith
    have hnn_sq : 0 ≤ ((p : ℤ) + 2) ^ 2 := by nlinarith
    omega
  · simp
    omega
  · rintro ⟨q1, q2, hq1, hq2, hsum⟩
    have hre : q1.re + q2.re = (p : ℤ) + 2 := by
      have := congrArg Zsqrtd.re hsum; simpa using this
    have him : q1.im + q2.im = 0 := by
      have := congrArg Zsqrtd.im hsum; simpa using this
    by_cases h1 : 2 ∣ (q1.re + q1.im)
    · exact hno_even_prime q1 hq1 h1
    · have h2 : 2 ∣ (q2.re + q2.im) := by
        have h1_odd : (q1.re + q1.im) - 2 * ((q1.re + q1.im) / 2) = 1 := by
          have : (q1.re + q1.im) - 2 * ((q1.re + q1.im) / 2) = 0 ∨ (q1.re + q1.im) - 2 * ((q1.re + q1.im) / 2) = 1 := by omega
          rcases this with h0 | h1'
          · exact (h1 ⟨(q1.re + q1.im) / 2, by omega⟩).elim
          · exact h1'
        exact ⟨(q2.re + q2.im) / 2, by omega⟩
      exact hno_even_prime q2 hq2 h2
  · refine ⟨⟨2, 0⟩, ⟨(p : ℤ), 0⟩, hirr_two, hirr_p3 p hp ⟨rp, hrp⟩, ?_⟩
    ext <;> simp
    ring
