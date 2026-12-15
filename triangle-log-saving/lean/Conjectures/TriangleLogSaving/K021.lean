import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Expand the complex variance using the centered membership indicators. -/
theorem Conjectures.TriangleLogSaving.K021 : (∀ (m : ℕ) (p : Finset (Fin m) → ℝ) (K : Fin m → Fin m → ℂ) (ρ : Fin m → ℝ),
  (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin m), p S) = 1 →
  (∀ i, K i i = ((ρ i : ℝ) : ℂ)) →
  (∀ i j, K i j = starRingEnd ℂ (K j i)) →
  (∀ i, (∑ S : Finset (Fin m), if i ∈ S then p S else 0) = ρ i) →
  (∀ i j, i ≠ j →
    (∑ S : Finset (Fin m), if i ∈ S ∧ j ∈ S then p S else 0) = ρ i * ρ j - ‖K i j‖ ^ 2) →
  (∀ f : Fin m → ℂ,
    ((∑ S : Finset (Fin m),
        p S * ‖∑ i : Fin m, f i * (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ i : Fin m, ((‖f i‖ ^ 2 * ρ i : ℝ) : ℂ)) -
        (∑ i : Fin m, ∑ j : Fin m, f i * starRingEnd ℂ (f j) * ((‖K i j‖ ^ 2 : ℝ) : ℂ))) ∧
  ((∑ S : Finset (Fin m), p S * ((S.card : ℝ) - ∑ i : Fin m, ρ i) ^ 2)
    = (∑ i : Fin m, ρ i) - (∑ i : Fin m, ∑ j : Fin m, ‖K i j‖ ^ 2))) := by
  classical
  intro m p K ρ _ hp hd _ hm hpair
  let I : Finset (Fin m) → Fin m → ℝ := fun S i => if i ∈ S then 1 else 0
  let X : Finset (Fin m) → Fin m → ℝ := fun S i => I S i - ρ i
  let T : (Fin m → ℂ) → Finset (Fin m) → ℂ :=
    fun f S => ∑ i, f i * (X S i : ℂ)
  let w : (Fin m → ℂ) → Fin m → Fin m → ℂ :=
    fun f i j => f i * starRingEnd ℂ (f j)
  have hmean (i : Fin m) : (∑ S : Finset (Fin m), p S * I S i) = ρ i := by
    simpa only [I, mul_ite, mul_one, mul_zero] using hm i
  have hraw (i j : Fin m) :
      (∑ S : Finset (Fin m), p S * (I S i * I S j)) =
        if i = j then ρ i else ρ i * ρ j - ‖K i j‖ ^ 2 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ← hm i]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      by_cases hi : i ∈ S <;> simp [I, hi]
    · rw [ite_eq_right hij, ← hpair i j hij]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [I, hi, hj]
  have hcov (i j : Fin m) :
      (∑ S : Finset (Fin m), p S * (X S i * X S j)) =
        (if i = j then ρ i else 0) - ‖K i j‖ ^ 2 := by
    calc
      (∑ S : Finset (Fin m), p S * (X S i * X S j)) =
          ∑ S : Finset (Fin m), (p S * (I S i * I S j) -
            (p S * I S i) * ρ j - (p S * I S j) * ρ i + p S * (ρ i * ρ j)) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        dsimp [X]
        ring
      _ = (∑ S : Finset (Fin m), p S * (I S i * I S j)) -
          ρ i * ρ j - ρ j * ρ i + ρ i * ρ j := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hp, one_mul]
      _ = (if i = j then ρ i else 0) - ‖K i j‖ ^ 2 := by
        rw [hraw]
        by_cases hij : i = j
        · subst j
          have hdi : ‖K i i‖ ^ 2 = ρ i ^ 2 := by
            rw [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [hdi]
          simp only [ite_true]
          ring
        · simp only [ite_eq_right hij]
          ring
  have hcovC (i j : Fin m) :
      ((∑ S : Finset (Fin m), p S * (X S i * X S j) : ℝ) : ℂ) =
        (if i = j then (ρ i : ℂ) else 0) - ((‖K i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hcov]
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, Complex.ofReal_sub, Complex.ofReal_zero]
  have hnorm (f : Fin m → ℂ) (S : Finset (Fin m)) :
      ((‖T f S‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m, w f i j * ((X S i * X S j : ℝ) : ℂ) := by
    dsimp only [T]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [w, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hexpand (f : Fin m → ℂ) :
      ((∑ S : Finset (Fin m), p S * ‖T f S‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m, w f i j * ((∑ S : Finset (Fin m), p S * (X S i * X S j) : ℝ) : ℂ) := by
    calc
      ((∑ S : Finset (Fin m), p S * ‖T f S‖ ^ 2 : ℝ) : ℂ) =
          ∑ S : Finset (Fin m), (p S : ℂ) * ((‖T f S‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      _ = ∑ S : Finset (Fin m), ∑ i : Fin m, ∑ j : Fin m,
          w f i j * ((p S * (X S i * X S j) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        simp only [hnorm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [Complex.ofReal_mul]
        ring
      _ = ∑ i : Fin m, ∑ S : Finset (Fin m), ∑ j : Fin m,
          w f i j * ((p S * (X S i * X S j) : ℝ) : ℂ) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ S : Finset (Fin m),
          w f i j * ((p S * (X S i * X S j) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := by simp only [Complex.ofReal_sum, Finset.mul_sum]
  have hvar (f : Fin m → ℂ) :
      ((∑ S : Finset (Fin m), p S * ‖T f S‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Fin m, ((‖f i‖ ^ 2 * ρ i : ℝ) : ℂ)) -
          ∑ i : Fin m, ∑ j : Fin m, w f i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hexpand]
    simp_rw [hcovC, mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hdelta (j : Fin m) :
        w f i j * (if i = j then (ρ i : ℂ) else 0) =
          if j = i then w f i i * (ρ i : ℂ) else 0 := by
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj, Ne.symm hj]
    calc
      (∑ j : Fin m, w f i j * (if i = j then (ρ i : ℂ) else 0)) =
          w f i i * (ρ i : ℂ) := by simp [hdelta]
      _ = _ := by
        dsimp only [w]
        rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  refine ⟨hvar, ?_⟩
  have hcard (S : Finset (Fin m)) : (∑ i : Fin m, I S i) = (S.card : ℝ) := by
    have hfilter : (Finset.univ.filter (fun i : Fin m => i ∈ S)) = S := by
      ext i
      simp
    simp only [I, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcount (S : Finset (Fin m)) :
      T (fun _ => 1) S = (((S.card : ℝ) - ∑ i : Fin m, ρ i : ℝ) : ℂ) := by
    simp only [T, one_mul, ← Complex.ofReal_sum, X, Finset.sum_sub_distrib, hcard]
  have hc := hvar (fun _ => 1)
  simp only [hcount, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_one, one_pow, one_mul,
    w, map_one] at hc
  exact_mod_cast hc
