import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

theorem Conjectures.TriangleLogSaving.M05a1 : (∀ (K : ℕ) (F : (Fin K → ℝ) → ℝ),
  6 ≤ K →
  ContDiff ℝ 1 F →
  let L : (Fin K → ℝ) → (Fin K → ℝ) := fun ψ n =>
    ∑ p : Fin K, (((n.1 + 1).factorization (p.1 + 1) : ℕ) : ℝ) * ψ p
  (∀ (ψ : Fin K → ℝ) (p : Fin K),
    Nat.Prime (p.1 + 1) →
    deriv (fun t : ℝ => F (L (Function.update ψ p (ψ p + t)))) 0 =
      ∑ n : Fin K, (((n.1 + 1).factorization (p.1 + 1) : ℕ) : ℝ) *
        deriv (fun t : ℝ => F (Function.update (L ψ) n (L ψ n + t))) 0) ∧
  (∃ k : Fin K → ℤ, (∃ n : Fin K, k n ≠ 0) ∧
    ∀ ψ : Fin K → ℝ, (∑ n : Fin K, (k n : ℝ) * L ψ n) = 0)) := by
  classical
  intro K F hK hF L
  let d : Fin K → Fin K → ℝ := fun n p => ((n.1 + 1).factorization (p.1 + 1) : ℕ)
  let e : Fin K → (Fin K → ℝ) := fun p => Pi.single p 1
  let A : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi
    (fun n => ∑ p : Fin K, d n p • (ContinuousLinearMap.proj p : (Fin K → ℝ) →L[ℝ] ℝ))
  have happ (ψ : (Fin K → ℝ)) : A ψ = L ψ := by
    ext n
    simp [A, L, d, ContinuousLinearMap.pi_apply, sum_apply]
  have eup (ψ : (Fin K → ℝ)) (p : Fin K) (t : ℝ) :
      Function.update ψ p (ψ p + t) = ψ + t • e p := by
    ext j
    by_cases h : j = p
    · subst j
      simp [e]
    · simp [e, Function.update_of_ne h, Pi.single_eq_of_ne h]
  have hAe (p : Fin K) : A (e p) = ∑ n : Fin K, d n p • e n := by
    ext j
    rw [happ]
    simp [L, e, d, Pi.single_apply, Finset.sum_apply]
  have hFdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have directional (x v : (Fin K → ℝ)) :
      deriv (fun t : ℝ => F (x + t • v)) 0 = fderiv ℝ F x v := by
    have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    exact ((hFdiff x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv
  refine ⟨?_, ?_⟩
  · intro ψ p _
    have hup : (fun t : ℝ => L (Function.update ψ p (ψ p + t))) =
        (fun t : ℝ => L ψ + t • A (e p)) := by
      funext t
      rw [eup, ← happ, map_add, map_smul, happ]
    have left : deriv (fun t : ℝ => F (L (Function.update ψ p (ψ p + t)))) 0 =
        fderiv ℝ F (L ψ) (A (e p)) := by
      simpa only [Function.comp_def] using congrArg (fun f : ℝ → (Fin K → ℝ) => deriv (F ∘ f) 0) hup
        |>.trans (directional (L ψ) (A (e p)))
    rw [left, hAe, map_sum]
    simp only [eup, directional, map_smul, smul_eq_mul, d]
  · let i2 : Fin K := ⟨1, by omega⟩
    let i3 : Fin K := ⟨2, by omega⟩
    let i6 : Fin K := ⟨5, by omega⟩
    let k : Fin K → ℤ := Pi.single i2 1 + Pi.single i3 1 - Pi.single i6 1
    have h23 : i2 ≠ i3 := by intro he; have hh := congrArg Fin.val he; simp [i2, i3] at hh
    have h26 : i2 ≠ i6 := by intro he; have hh := congrArg Fin.val he; simp [i2, i6] at hh
    have h36 : i3 ≠ i6 := by intro he; have hh := congrArg Fin.val he; simp [i3, i6] at hh
    refine ⟨k, ⟨i2, ?_⟩, ?_⟩
    · simp [k, Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h26]
    · intro ψ
      simp [k, Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have hfact :
          (6 : ℕ).factorization = (2 : ℕ).factorization + (3 : ℕ).factorization :=
        Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)
      dsimp [L, i2, i3, i6]
      rw [hfact]
      simp [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

