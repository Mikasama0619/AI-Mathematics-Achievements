import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

-- The largest summand is bounded by the sum; taking the positive root preserves order.

theorem Conjectures.TriangleLogSaving.Y061 : (∀ (X : ℕ) (hX : 2 ≤ X),
  let k : ℕ := ⌈Real.log (X : ℝ)⌉₊
  let norm2k : (Fin X → ℝ) → ℝ := fun f =>
    Real.rpow ((1 / (X : ℝ)) * ∑ i : Fin X, |f i| ^ (2 * k)) (1 / (2 * (k : ℝ)))
  (∀ (f : Fin X → ℝ) (i : Fin X),
    |f i| ≤ Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) * norm2k f) ∧
  Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) ≤ Real.sqrt (Real.exp 1) ∧
  (let δ0 : Fin X → ℝ := fun i => if i.1 = 0 then 1 else 0;
    |δ0 ⟨0, by omega⟩| = Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) * norm2k δ0)) := by
  intro X hX k norm2k
  let a : ℝ := 1 / (2 * (k : ℝ))
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hXr
  have hklog : Real.log (X : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hkpos : (0 : ℝ) < k := hlog.trans_le hklog
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (2 * k)) ^ a = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have h : ((2 * k : ℕ) : ℝ) * a = 1 := by
      push_cast
      dsimp only [a]
      field_simp
    rw [h, Real.rpow_one]
  have hnorm (f : Fin X → ℝ) :
      (X : ℝ) ^ a * norm2k f = (∑ i : Fin X, |f i| ^ (2 * k)) ^ a := by
    change (X : ℝ) ^ a * ((1 / (X : ℝ)) * ∑ i : Fin X, |f i| ^ (2 * k)) ^ a = _
    rw [← Real.mul_rpow hXpos.le (by positivity)]
    congr 1
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro f i
    change |f i| ≤ (X : ℝ) ^ a * norm2k f
    rw [hnorm f, ← hpow (|f i|) (abs_nonneg (f i))]
    exact Real.rpow_le_rpow (by positivity)
      (Finset.single_le_sum (fun j _ => pow_nonneg (abs_nonneg (f j)) _) (Finset.mem_univ i)) ha.le
  · change (X : ℝ) ^ a ≤ Real.sqrt (Real.exp 1)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    apply Real.exp_le_exp.mpr
    dsimp only [a]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  · intro δ0
    let i0 : Fin X := ⟨0, by omega⟩
    have hk : (2 * k : ℕ) ≠ 0 := by
      have hn : 0 < k := by exact_mod_cast hkpos
      omega
    have hδ : (∑ i : Fin X, |δ0 i| ^ (2 * k)) = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [δ0, i0]
      · intro i _ hi
        have hval : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [δ0, hval, zero_pow hk]
      · simp
    change |δ0 i0| = (X : ℝ) ^ a * norm2k δ0
    rw [hnorm δ0, hδ, Real.one_rpow]
    simp [δ0, i0]

