import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47SquarefreeErdosKacIntersectionFloor : (letI := Classical.propDecidable;
∀ (N : ℕ) (L C_TK lam eps : ℝ),
  1 ≤ N → 0 < L → 0 < C_TK → 0 < lam → 0 ≤ eps →
  let sqf : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n);
  let tail : Finset ℕ := (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|);
  let good : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L);
  ((6 / Real.pi ^ 2 - eps) * (N : ℝ) ≤ (sqf.card : ℝ)) →
  ((tail.card : ℝ) ≤ (C_TK / lam ^ 2) * (N : ℝ)) →
  ((6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) ≤ (good.card : ℝ)) ∧
  ((eps < (1 : ℝ) / 10 ∧ 2 * C_TK < lam ^ 2) → 0 < (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ∧ (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) < (good.card : ℝ))) := by
  classical
  intro N L C_TK lam eps hN hL hCTK hlam heps sqf tail good hsqf htail
  have hsub : sqf ⊆ good ∪ tail := by
    intro n hn
    simp only [sqf, Finset.mem_filter] at hn
    simp only [Finset.mem_union, good, tail, Finset.mem_filter]
    by_cases hlt : |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L
    · exact Or.inl ⟨hn.1, hn.2, hlt⟩
    · exact Or.inr ⟨hn.1, not_lt.mp hlt⟩
  have hcard : sqf.card ≤ good.card + tail.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le good tail)
  have hcardR : (sqf.card : ℝ) ≤ (good.card : ℝ) + (tail.card : ℝ) := by exact_mod_cast hcard
  have hfloor : (6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) ≤ (good.card : ℝ) := by
    linarith
  refine ⟨hfloor, ?_⟩
  rintro ⟨heps_lt, hlam_gt⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlam2_pos : 0 < lam ^ 2 := by positivity
  have hratio : C_TK / lam ^ 2 < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hlam2_pos]
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith
  have h6pi : (3 : ℝ) / 5 < 6 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hpos : 0 < (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) := by nlinarith
  have hstrict : (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) <
      (6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) := by nlinarith
  exact ⟨hpos, lt_of_lt_of_le hstrict hfloor⟩
