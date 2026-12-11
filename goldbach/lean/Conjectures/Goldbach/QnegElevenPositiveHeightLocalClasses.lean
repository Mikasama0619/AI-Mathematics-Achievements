import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

private lemma qneg11_base :
    ∀ r ∈ Finset.range 6, ∀ b ∈ Finset.Icc 2 10,
      (∃ j ∈ Finset.Ico 1 b, ∃ x ∈ Finset.range 6, ∃ z ∈ Finset.range 6,
        (x + z) % 6 = r ∧
        Nat.Coprime (x ^ 2 + x * j + 3 * j ^ 2) 6 ∧
        Nat.Coprime (z ^ 2 + z * (b - j) + 3 * (b - j) ^ 2) 6) ↔
      ((b = 2 ∧ r % 3 = 2) ∨ (b = 3 ∧ r % 3 = 0) ∨ (b = 4 ∧ r ≠ 1) ∨ 5 ≤ b) := by
  decide

private lemma qneg11_coprime_add6 (z t : ℕ) :
    Nat.Coprime (z ^ 2 + z * (t + 6) + 3 * (t + 6) ^ 2) 6 ↔
    Nat.Coprime (z ^ 2 + z * t + 3 * t ^ 2) 6 := by
  have hmod : (z ^ 2 + z * (t + 6) + 3 * (t + 6) ^ 2) % 6 = (z ^ 2 + z * t + 3 * t ^ 2) % 6 := by
    have h1 : z ^ 2 + z * (t + 6) + 3 * (t + 6) ^ 2 =
        (z ^ 2 + z * t + 3 * t ^ 2) + 6 * (z + 6 * t + 18) := by
      ring
    omega
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm _ 6, Nat.gcd_rec 6 _, hmod, ← Nat.gcd_rec 6 _, Nat.gcd_comm]

theorem Conjectures.Goldbach.QnegElevenPositiveHeightLocalClasses : (by
  classical
  exact
    let norm := fun x y : ℕ => x^2+x*y+3*y^2
    let ok := fun (a b : ℕ) => ∃ j ∈ Finset.Ico 1 b, ∃ x ∈ Finset.range 6,
      ∃ z ∈ Finset.range 6, (x+z) % 6 = a % 6 ∧
        (norm x j).Coprime 6 ∧ (norm z (b-j)).Coprime 6
    ∀ a b : ℕ, 2 ≤ b →
      (ok a b ↔ ((b=2 ∧ a % 3=2) ∨ (b=3 ∧ a % 3=0) ∨
        (b=4 ∧ a % 6 ≠ 1) ∨ 5 ≤ b))) := by
  intro norm ok a b hb
  have hstep : ∀ n : ℕ, 5 ≤ n → ok a n → ok a (n + 6) := by
    rintro n _ ⟨j, hj, x, hx, z, hz, hxz, hnx, hnz⟩
    rw [Finset.mem_Ico] at hj
    refine ⟨j, Finset.mem_Ico.mpr ⟨hj.1, by omega⟩, x, hx, z, hz, hxz, hnx, ?_⟩
    have hsub : n + 6 - j = (n - j) + 6 := by omega
    dsimp only [norm] at hnz ⊢
    rw [hsub]
    exact (qneg11_coprime_add6 z (n - j)).mpr hnz
  have hge5 : ∀ n : ℕ, 5 ≤ n → ok a n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm10 : m ≤ 10
      · have hbase := qneg11_base (a % 6) (Finset.mem_range.mpr (Nat.mod_lt a (by norm_num)))
          m (Finset.mem_Icc.mpr ⟨by omega, hm10⟩)
        exact hbase.mpr (Or.inr (Or.inr (Or.inr hn)))
      · have hm11 : 11 ≤ m := by omega
        have hm6 : 5 ≤ m - 6 := by omega
        have hprev := ih (m - 6) (by omega) hm6
        have heq : (m - 6) + 6 = m := by omega
        rw [← heq]
        exact hstep (m - 6) hm6 hprev
  by_cases hb5 : 5 ≤ b
  · constructor
    · intro _
      exact Or.inr (Or.inr (Or.inr hb5))
    · intro _
      exact hge5 b hb5
  · have hb4 : b ≤ 4 := by omega
    have hbase := qneg11_base (a % 6) (Finset.mem_range.mpr (Nat.mod_lt a (by norm_num)))
      b (Finset.mem_Icc.mpr ⟨hb, by omega⟩)
    have hmod3 : (a % 6) % 3 = a % 3 := by omega
    rw [hmod3] at hbase
    exact hbase
