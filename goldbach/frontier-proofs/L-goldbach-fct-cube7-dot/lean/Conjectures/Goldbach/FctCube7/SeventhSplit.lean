import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A two-curve refinement of the diagonal septic covers of the first three
twists in Poonen, Schaefer and Stoll, Section 10.1. The argument here
uses the extra factor 1728 imposed by the primitive j condition.
-/
namespace FctCubeSeven

def SepticSolutions : Prop :=
  ∃ r s t : ℤ, r*s*t ≠ 0 ∧ IsCoprime r s ∧ IsCoprime r t ∧ IsCoprime s t ∧
    (r^7 + s^7 + 162*t^7 = 0 ∨ r^7 + 2*s^7 + 81*t^7 = 0)

private theorem split81 {a b c w : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (ha : 3 ∣ a) (h : a*b*c = 81*w^7) :
    ∃ r s t : ℤ, a = 81*r^7 ∧ b = s^7 ∧ c = t^7 := by
  have h3 : IsCoprime (3 : ℤ) (b*c) :=
    (hab.mul_right hac).of_isCoprime_of_dvd_left ha
  have h81 : IsCoprime (81 : ℤ) (b*c) := by
    rw [show (81 : ℤ) = 3^4 by norm_num]
    exact h3.pow_left
  obtain ⟨u, hu⟩ := h81.dvd_of_dvd_mul_right (y := a)
    (show (81 : ℤ) ∣ a*(b*c) by rw [← mul_assoc, h]; exact dvd_mul_right _ _)
  have hw : u*(b*c) = w^7 := by
    rw [hu] at h
    apply mul_left_cancel₀ (show (81 : ℤ) ≠ 0 by norm_num)
    linear_combination h
  have hu' : IsCoprime u (b*c) := (hab.mul_right hac).of_isCoprime_of_dvd_left
    (by rw [hu]; exact dvd_mul_left _ _)
  obtain ⟨⟨r, hr⟩, ⟨v, hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hu' ⟨3, rfl⟩ hw
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hbc ⟨3, rfl⟩ hv
  exact ⟨r,s,t,by rw [hu, hr]; rfl,hs,ht⟩

private theorem septic_result {a b c r s t k l : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hs : a+b+c = 0) (hn : a*b*c ≠ 0)
    (ha : a = r^7) (hb : b = k*s^7) (hc : c = l*t^7)
    (hkl : (k = 1 ∧ l = 162) ∨ (k = 2 ∧ l = 81)) : SepticSolutions := by
  have hd : r ∣ a := by rw [ha]; exact dvd_pow_self _ (by decide)
  have he : s ∣ b := by rw [hb]; exact (dvd_pow_self _ (by decide : 7 ≠ 0)).mul_left _
  have hf : t ∣ c := by rw [hc]; exact (dvd_pow_self _ (by decide : 7 ≠ 0)).mul_left _
  refine ⟨r, s, t, ?_, IsCoprime.mono hd he hab, IsCoprime.mono hd hf hac,
    IsCoprime.mono he hf hbc, ?_⟩
  · intro h
    apply hn
    rw [ha, hb, hc, show r^7*(k*s^7)*(l*t^7) = k*l*(r*s*t)^7 by ring, h]
    norm_num
  · rw [ha, hb, hc] at hs
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa only [one_mul] using hs)
    · exact Or.inr hs

private theorem split_even {a b c w : ℤ} (hab : IsCoprime a b)
    (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hs : a+b+c = 0) (hn : a*b*c ≠ 0)
    (ha : 2 ∣ a) (h : a*b*c = 162*w^7) : SepticSolutions := by
  obtain ⟨u,hu⟩ := ha
  have hw : u*b*c = 81*w^7 := by
    rw [hu] at h
    linarith only [h]
  have hu' : u ∣ a := by rw [hu]; exact dvd_mul_left _ _
  have hub := hab.of_isCoprime_of_dvd_left hu'
  have huc := hac.of_isCoprime_of_dvd_left hu'
  have h3 : Prime (3 : ℤ) := by norm_num; decide
  have h3' : (3 : ℤ) ∣ u*b*c := by rw [hw]; exact (by decide : (3 : ℤ) ∣ 81).mul_right _
  rcases h3.dvd_or_dvd h3' with h3ub | h3c
  · rcases h3.dvd_or_dvd h3ub with h3u | h3b
    · obtain ⟨t, r, s, ht, hr, hss⟩ := split81 hub huc hbc h3u hw
      exact septic_result (k := 1) (l := 162) (r := r) (s := s) (t := t)
        hbc hab.symm hac.symm (by linear_combination hs)
        (by rw [mul_comm (b*c) a, ← mul_assoc]; exact hn)
        hr (by rw [hss, one_mul]) (by rw [hu, ht]; ring) (Or.inl ⟨rfl,rfl⟩)
    · obtain ⟨t, s, r, ht, hss, hr⟩ := split81 (w := w) hub.symm hbc huc h3b
        (by rw [mul_comm b u, hw])
      exact septic_result (k := 2) (l := 81) (r := r) (s := s) (t := t)
        hac.symm hbc.symm hab (by linear_combination hs)
        (by rw [mul_assoc, mul_comm c (a*b)]; exact hn)
        hr (by rw [hu, hss]) ht (Or.inr ⟨rfl,rfl⟩)
  · obtain ⟨t, s, r, ht, hss, hr⟩ := split81 (w := w) huc.symm hbc.symm hub h3c
      (by rw [mul_assoc, mul_comm c (u*b), hw])
    exact septic_result (k := 2) (l := 81) (r := r) (s := s) (t := t)
      hab.symm hbc hac (by linear_combination hs)
      (by rw [mul_comm b a]; exact hn) hr (by rw [hu, hss]) ht (Or.inr ⟨rfl,rfl⟩)

theorem diagonal_septics {u v w : ℤ} (huv : IsCoprime u v)
    (hn : u*v*(u-v) ≠ 0) (h : u*v*(u-v) = 162*w^7) : SepticSolutions := by
  have hu : IsCoprime u (v-u) := by
    rw [show v-u = v+u*(-1) by ring]
    exact IsCoprime.add_mul_left_right_iff.mpr huv
  have hv : IsCoprime (-v) (v-u) := by
    rw [show v-u = v*1-u by ring]
    exact (IsCoprime.mul_sub_left_right_iff.mpr huv.symm).neg_left
  have e : u*(-v)*(v-u) = u*v*(u-v) := by ring
  have h2 : Prime (2 : ℤ) := by norm_num; decide
  have hd : (2 : ℤ) ∣ u*(-v)*(v-u) := by
    rw [e,h]
    exact (by decide : (2 : ℤ) ∣ 162).mul_right _
  rcases h2.dvd_or_dvd hd with huv' | hd'
  · rcases h2.dvd_or_dvd huv' with hu' | hv'
    · exact split_even huv.neg_right hu hv (by ring) (by rw [e]; exact hn) hu' (e.trans h)
    · exact split_even (w := w) huv.neg_right.symm hv hu (by ring)
        (by rw [mul_comm (-v) u,e]; exact hn) hv' (by rw [mul_comm (-v) u,e,h])
  · exact split_even (w := w) hu.symm hv.symm huv.neg_right (by ring)
      (by rw [mul_assoc, mul_comm (v-u), e]; exact hn) hd'
      (by rw [mul_assoc, mul_comm (v-u), e,h])

theorem diagonal_septics_scaled {u v w : ℤ} (huv : IsCoprime u v)
    (hn : u*v*(u-v) ≠ 0) (h : 1728*(u*v*(u-v)) = w^7) : SepticSolutions := by
  have h2 : Prime (2 : ℤ) := by norm_num; decide
  have h3 : Prime (3 : ℤ) := by norm_num; decide
  have ha : 2 ∣ w := h2.dvd_of_dvd_pow (n := 7)
    (by rw [← h]; exact (by decide : (2 : ℤ) ∣ 1728).mul_right _)
  have hb : 3 ∣ w := h3.dvd_of_dvd_pow (n := 7)
    (by rw [← h]; exact (by decide : (3 : ℤ) ∣ 1728).mul_right _)
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨m, hm⟩ := h23.mul_dvd ha hb
  rw [hm] at h
  apply diagonal_septics (w := m) huv hn
  linarith only [h]

end FctCubeSeven
