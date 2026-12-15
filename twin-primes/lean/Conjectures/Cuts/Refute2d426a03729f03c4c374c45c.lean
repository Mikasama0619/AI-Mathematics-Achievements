import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem Conjectures.Cuts.Refute2d426a03729f03c4c374c45c : ¬ ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  (∀ (n r d : ℕ) (D π A : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) →
    let N : ℕ := n + r - 1;
    let mD : ℕ := (n - 3 * d - 2 * r + 2) / 3;
    let isV : Polynomial K → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial K → Prop :=
      fun U => isV (U - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + r)));
    let A₀ : Polynomial K := Polynomial.X ^ n + (A - Polynomial.X ^ n) % D;
    (A₀.Monic ∧ A₀.natDegree = n ∧ D ∣ (A₀ - A)) ∧
    (∀ G : Polynomial K, (G = 0 ∨ G.natDegree < n - d) →
      (Polynomial.derivative (π * D * G) = 0 ↔
        ∃ x : Fin mD → K, G = π ^ 2 * D ^ 2 * poly mD x ^ 3)) ∧
    (∀ U : Polynomial K, isA U →
      ∃ g : Fin (n - d) → K, Polynomial.derivative (π * (A₀ + D * poly (n - d) g)) = U) ∧
    (∀ x : Fin mD → K,
      D ^ 2 ∣ (π ^ 2 * D ^ 3 * poly mD x ^ 3) ∧
      Polynomial.derivative (π * (π ^ 2 * D ^ 3 * poly mD x ^ 3)) = 0)) ∧
  (let D : Polynomial K := Polynomial.X;
   let π : Polynomial K := Polynomial.X;
   let G : Polynomial K := Polynomial.X;
   Polynomial.derivative (π * D * G) = 0 ∧ (G = 0 ∨ G.natDegree < 3) ∧
   ¬(∃ x : Polynomial K, G = π ^ 2 * D ^ 2 * x ^ 3)) ∧
  (∀ (n r d cTop : ℕ) (D π Qstar τ : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) → Qstar ≠ 0 →
    let u : ℕ := n - 3 * d;
    let mD : ℕ := (u - 2 * r + 2) / 3;
    ∀ (ξ : Polynomial K →ₗ[K] K),
      let ξD : Polynomial K →ₗ[K] K := ξ.comp (LinearMap.mulLeft K (D ^ 3));
      (∀ Z : Polynomial K, ξ (Polynomial.derivative (π * (D ^ 3 * Z))) = ξD (Polynomial.derivative (π * Z))) ∧
      ((∀ x : Fin mD → K,
          ξ (Polynomial.derivative (π * D * (τ ^ 2 * D ^ 2 * poly mD x ^ 3))) = 0) ↔
        (∀ x : Fin mD → K,
          ξD (Polynomial.derivative (π * (τ ^ 2 * poly mD x ^ 3))) = 0)) ∧
      ((∀ W : Polynomial K,
          (W = 0 ∨ W.natDegree < u + r - 1) →
          (∀ i : ℕ, i % 3 = 2 → W.coeff i = 0) →
          Qstar ∣ W →
          (W = 0 ∨ W.natDegree + cTop ≤ u + r - 1) →
          ξD W = 0) →
        ∀ (k₁ k₂ : ℕ) (X : Fin k₁ → K) (Y : Fin k₂ → K),
          let U : Polynomial K := (D * Qstar) ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
          (U = 0 ∨ U.natDegree + cTop ≤ n + r - 1) → ξ U = 0)) ∧
  (∃ (c_ax : ℝ) (n₀ : ℕ), 0 < c_ax ∧
    ∀ (n r : ℕ) (D : Polynomial K), n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) →
      D.Monic → Squarefree D → D.natDegree ≤ n →
      (((@Finset.filter (Fin r → K)
          (fun πc => Squarefree (monicPoly r πc) ∧ IsCoprime (monicPoly r πc) D)
          (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ r))
        ≥ c_ax / (1 + Real.log (n : ℝ)))
)) := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  -- The premise permits only the zero polynomial at this choice of parameters.
  have hpull := (h (ZMod 3)).2.2.1 1 0 0 0 1 1 1 0
    (by simp) (by simp) squarefree_one (by simp) (by simp) squarefree_one
    isCoprime_one_left (by decide) (by decide) one_ne_zero
    (Polynomial.lcoeff (ZMod 3) 0)
  have hout := hpull.2.2 (fun W hW _ _ _ => by
    have hz : W = 0 := hW.resolve_right (Nat.not_lt_zero _)
    rw [hz]
    exact map_zero _) 1 0 (fun _ => 1) (fun _ => 0)
  -- The conclusion includes the constant polynomial 1 at the degree boundary.
  have hc := hout (Or.inr (by simp))
  simp [Polynomial.lcoeff_apply] at hc
