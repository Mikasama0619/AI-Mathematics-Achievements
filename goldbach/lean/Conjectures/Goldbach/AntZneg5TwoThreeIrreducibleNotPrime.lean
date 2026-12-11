import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntZneg5TwoThreeIrreducibleNotPrime : (by
  classical
  exact Irreducible (⟨2, 0⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨2, 0⟩ : Zsqrtd (-5)) ∧
    Irreducible (⟨3, 0⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨3, 0⟩ : Zsqrtd (-5))) := by
  have hnorm : ∀ z : Zsqrtd (-5), z.norm = z.re * z.re + 5 * (z.im * z.im) := by
    intro z; simp [Zsqrtd.norm_def]; ring
  have hnn : ∀ z : Zsqrtd (-5), 0 ≤ z.norm := fun z => by have := hnorm z; nlinarith
  have hno23 : ∀ z : Zsqrtd (-5), z.norm ≠ 2 ∧ z.norm ≠ 3 := by
    intro z
    have hn := hnorm z
    by_cases hy : z.im = 0
    · have hcase : z.re ≤ -2 ∨ z.re = -1 ∨ z.re = 0 ∨ z.re = 1 ∨ 2 ≤ z.re := by omega
      rcases hcase with h | h | h | h | h <;> constructor <;> nlinarith
    · have : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
      rcases this with h | h <;> constructor <;> nlinarith
  have hunit : ∀ z : Zsqrtd (-5), IsUnit z ↔ z.norm = 1 := by
    intro z
    constructor
    · intro hu
      obtain ⟨u, rfl⟩ := hu
      have hmul : (u : Zsqrtd (-5)).norm * ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 1 := by
        rw [← Zsqrtd.norm_mul]; simp
      have h1 := hnn (u : Zsqrtd (-5))
      have h2 := hnn ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5))
      have hp2 : 1 ≤ ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm := by
        by_contra hlt
        have hz : ((u⁻¹ : (Zsqrtd (-5))ˣ) : Zsqrtd (-5)).norm = 0 := by omega
        rw [hz, mul_zero] at hmul; omega
      nlinarith
    · intro hn1
      refine isUnit_iff_exists_inv.mpr ⟨⟨z.re, -z.im⟩, ?_⟩
      have hn := hnorm z
      ext <;> simp <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hunit]; simp [Zsqrtd.norm_def]
    · intro a b hab
      have hmul : a.norm * b.norm = 4 := by
        have h := congrArg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul] at h
        simpa [Zsqrtd.norm_def] using h.symm
      have ha := hnn a
      have hb := hnn b
      have ha23 := hno23 a
      have hb23 := hno23 b
      have hcase : a.norm = 0 ∨ a.norm = 1 ∨ a.norm = 2 ∨ a.norm = 3 ∨ a.norm = 4 ∨ 5 ≤ a.norm := by omega
      rcases hcase with h | h | h | h | h | h
      · rw [h, zero_mul] at hmul; omega
      · left; exact (hunit a).mpr h
      · exact (ha23.1 h).elim
      · exact (ha23.2 h).elim
      · right; apply (hunit b).mpr; nlinarith
      · have : b.norm = 0 ∨ 1 ≤ b.norm := by omega
        rcases this with hb0 | hb1
        · rw [hb0, mul_zero] at hmul; omega
        · nlinarith
  · intro hp
    have hdvd : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * (⟨1, -1⟩ : Zsqrtd (-5)) :=
      ⟨⟨3, 0⟩, by ext <;> decide⟩
    rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have him := congrArg Zsqrtd.im hc
      simp at him
      omega
    · have him := congrArg Zsqrtd.im hc
      simp at him
      omega
  · refine ⟨?_, ?_⟩
    · rw [hunit]; simp [Zsqrtd.norm_def]
    · intro a b hab
      have hmul : a.norm * b.norm = 9 := by
        have h := congrArg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul] at h
        simpa [Zsqrtd.norm_def] using h.symm
      have ha := hnn a
      have hb := hnn b
      have ha23 := hno23 a
      have hb23 := hno23 b
      have hcase : a.norm = 0 ∨ a.norm = 1 ∨ a.norm = 2 ∨ a.norm = 3 ∨
          (4 ≤ a.norm ∧ a.norm ≤ 8) ∨ a.norm = 9 ∨ 10 ≤ a.norm := by omega
      rcases hcase with h | h | h | h | ⟨h4, h8⟩ | h | h
      · rw [h, zero_mul] at hmul; omega
      · left; exact (hunit a).mpr h
      · exact (ha23.1 h).elim
      · exact (ha23.2 h).elim
      · have : b.norm = 0 ∨ b.norm = 1 ∨ b.norm = 2 ∨ 3 ≤ b.norm := by omega
        rcases this with hb0 | hb1 | hb2 | hb3
        · rw [hb0, mul_zero] at hmul; omega
        · nlinarith
        · exact (hb23.1 hb2).elim
        · nlinarith
      · right; apply (hunit b).mpr; nlinarith
      · have : b.norm = 0 ∨ 1 ≤ b.norm := by omega
        rcases this with hb0 | hb1
        · rw [hb0, mul_zero] at hmul; omega
        · nlinarith
  · intro hp
    have hdvd : (⟨3, 0⟩ : Zsqrtd (-5)) ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * (⟨1, -1⟩ : Zsqrtd (-5)) :=
      ⟨⟨2, 0⟩, by ext <;> decide⟩
    rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have him := congrArg Zsqrtd.im hc
      simp at him
      omega
    · have him := congrArg Zsqrtd.im hc
      simp at him
      omega
