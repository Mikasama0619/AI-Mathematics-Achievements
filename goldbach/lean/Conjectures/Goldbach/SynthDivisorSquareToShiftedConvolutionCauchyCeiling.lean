import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthDivisorSquareToShiftedConvolutionCauchyCeiling : (letI := Classical.propDecidable;
∀ (X h : ℕ) (C_W : ℝ), 3 ≤ X → 1 ≤ h → h ≤ X → 0 < C_W → Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) ^ 2) ≤ C_W * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 → Finset.sum (Finset.Icc 1 (X + h)) (fun m => ((Nat.divisors m).card : ℝ) ^ 2) ≤ C_W * ((X + h : ℕ) : ℝ) * (Real.log ((X + h : ℕ) : ℝ)) ^ 3 → Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + h)).card : ℝ)) ≤ 2 * C_W * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 3) := by
  intro X h C_W hX hh1 hhX hCW hbound1 hbound2
  let a : ℕ → ℝ := fun n => ((Nat.divisors n).card : ℝ)
  let b : ℕ → ℝ := fun n => ((Nat.divisors (n + h)).card : ℝ)
  let S := Finset.Icc 1 X
  have hcs : (Finset.sum S (fun n => a n * b n)) ^ 2 ≤
      (Finset.sum S (fun n => a n ^ 2)) * (Finset.sum S (fun n => b n ^ 2)) := by
    have hnn : 0 ≤ Finset.sum S (fun i => Finset.sum S (fun j => (a i * b j - a j * b i) ^ 2)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : Finset.sum S (fun i => Finset.sum S (fun j => (a i * b j - a j * b i) ^ 2)) =
        2 * (Finset.sum S (fun i => a i ^ 2)) * (Finset.sum S (fun j => b j ^ 2)) -
        2 * (Finset.sum S (fun i => a i * b i)) ^ 2 := by
      have h1 : ∀ i : ℕ, Finset.sum S (fun j => (a i * b j - a j * b i) ^ 2) =
          a i ^ 2 * Finset.sum S (fun j => b j ^ 2) -
          (2 * a i * b i) * Finset.sum S (fun j => a j * b j) +
          b i ^ 2 * Finset.sum S (fun j => a j ^ 2) := by
        intro i
        have hsq : ∀ j : ℕ, (a i * b j - a j * b i) ^ 2 =
            a i ^ 2 * b j ^ 2 - (2 * a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 := fun j => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : Finset.sum S (fun i => 2 * a i * b i) = 2 * Finset.sum S (fun i => a i * b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      ring
    linarith
  have hshift : Finset.sum S (fun n => b n ^ 2) ≤
      Finset.sum (Finset.Icc 1 (X + h)) (fun m => ((Nat.divisors m).card : ℝ) ^ 2) := by
    have himg : Finset.sum S (fun n => b n ^ 2) =
        Finset.sum (S.image (· + h)) (fun m => ((Nat.divisors m).card : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => sq_nonneg _)
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    simp only [S, Finset.mem_Icc] at hn ⊢
    omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXh_le : ((X + h : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    push_cast
    have : (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhX
    linarith
  have hX_le_2X : (X : ℝ) ≤ 2 * (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hlogXh_nn : 0 ≤ Real.log ((X + h : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((X + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X + h)
    exact this
  have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log hX_pos hX_le_2X
  have hlog2 : Real.log ((X + h : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log
    · exact_mod_cast (by omega : 0 < X + h)
    · exact hXh_le
  have hpow1 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (2 * (X : ℝ))) ^ 3 :=
    pow_le_pow_left₀ hlogX_nn hlog1 3
  have hpow2 : (Real.log ((X + h : ℕ) : ℝ)) ^ 3 ≤ (Real.log (2 * (X : ℝ))) ^ 3 :=
    pow_le_pow_left₀ hlogXh_nn hlog2 3
  let M : ℝ := C_W * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 3
  have hM_nn : 0 ≤ M := by positivity
  have hA_le : Finset.sum S (fun n => a n ^ 2) ≤ M := by
    calc Finset.sum S (fun n => a n ^ 2)
        ≤ C_W * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := hbound1
      _ ≤ C_W * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 3 := by
          exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have hB_le : Finset.sum S (fun n => b n ^ 2) ≤ 2 * M := by
    calc Finset.sum S (fun n => b n ^ 2)
        ≤ C_W * ((X + h : ℕ) : ℝ) * (Real.log ((X + h : ℕ) : ℝ)) ^ 3 := le_trans hshift hbound2
      _ ≤ C_W * (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 3 := by
          have h1 : C_W * ((X + h : ℕ) : ℝ) ≤ C_W * (2 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hXh_le (le_of_lt hCW)
          exact mul_le_mul h1 hpow2 (by positivity) (by positivity)
      _ = 2 * M := by dsimp only [M]; ring
  have hA_nn : 0 ≤ Finset.sum S (fun n => a n ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ Finset.sum S (fun n => b n ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (Finset.sum S (fun n => a n * b n)) ^ 2 ≤ (2 * M) ^ 2 := by
    have hprod : (Finset.sum S (fun n => a n ^ 2)) * (Finset.sum S (fun n => b n ^ 2)) ≤ M * (2 * M) :=
      mul_le_mul hA_le hB_le hB_nn hM_nn
    nlinarith
  have hsum_nn : 0 ≤ Finset.sum S (fun n => a n * b n) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfinal : Finset.sum S (fun n => a n * b n) ≤ 2 * M := by nlinarith
  simpa only [M, mul_assoc] using hfinal
