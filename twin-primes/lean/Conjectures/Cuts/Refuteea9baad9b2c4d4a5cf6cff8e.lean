import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.NormNum

-- For the linear prime X, the degree-zero truncation omits its Euler factor.

theorem Conjectures.Cuts.Refuteea9baad9b2c4d4a5cf6cff8e : ¬ ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
    (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
      (Classical.decPred _) Finset.univ).image (monicPoly d);
  let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
    Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
      @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d));
  let L_Q : Polynomial K → ℝ := fun Q =>
    ∏ p ∈ primesDiv Q, (1 - (q : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹;
  let G_Q : Polynomial K → ℕ → ℝ := fun Q w =>
    ∑ d ∈ Finset.range (w + 1),
      ∑ c : Fin d → K,
        @ite ℝ (Squarefree (monicPoly d c) ∧ IsCoprime (monicPoly d c) Q) (Classical.propDecidable _)
          (L_Q (monicPoly d c) / (q : ℝ) ^ d) 0;
  let H_poly : Polynomial K → ℕ → Polynomial ℝ := fun Q w =>
    ∏ d ∈ Finset.range (w + 1),
      ∏ p ∈ irrOfDeg d,
        @ite (Polynomial ℝ) (p ∣ Q) (Classical.propDecidable _)
          (Polynomial.C ((1 - (q : ℝ) ^ (-(d : ℤ)))⁻¹) *
            (1 - Polynomial.C ((q : ℝ) ^ (-(d : ℤ))) * Polynomial.X ^ d))
          (1 + Polynomial.C (((q : ℝ) ^ (-(d : ℤ))) ^ 2 / (1 - (q : ℝ) ^ (-(d : ℤ)))) *
            (Polynomial.X ^ d - Polynomial.X ^ (2 * d)));
  let h_Q : Polynomial K → ℕ → ℝ := fun Q j => (H_poly Q j).coeff j;
  (∀ (Q : Polynomial K), Q ≠ 0 →
    Summable (fun j : ℕ => |h_Q Q j|) ∧
    Summable (fun j : ℕ => (j : ℝ) * |h_Q Q j|) ∧
    (∑' j : ℕ, h_Q Q j = 1) ∧
    (∀ w : ℕ, L_Q Q * G_Q Q w = ∑ j ∈ Finset.range (w + 1), ((w - j + 1 : ℕ) : ℝ) * h_Q Q j) ∧
    (∀ w : ℕ, |L_Q Q * G_Q Q w - ((w + 1 : ℕ) : ℝ)| ≤ ∑' j : ℕ, (j : ℝ) * |h_Q Q j|) ∧
    (∀ C : ℕ, (∀ p ∈ primesDiv Q, p.natDegree ≤ C) →
      ∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ 100 * ((C : ℝ) + 1) ^ 2 * ((C : ℝ) + 3))) ∧
  (∃ (Ceu : ℝ), 0 < Ceu ∧
    ∀ (n C : ℕ) (D : Polynomial K), 2 ≤ n → D.Monic → D.natDegree ≤ n →
      (q : ℝ) ^ C ≤ (n : ℝ) + 1 →
      let Q : Polynomial K := D * QstarOf C;
      (∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ Ceu * (1 + Real.log (n : ℝ)) ^ 3) ∧
      (∑ p ∈ primesDiv Q, (p.natDegree : ℝ) * (q : ℝ) ^ (-(p.natDegree : ℤ)) ≤
        Ceu * (1 + Real.log (n : ℝ)))) ∧
  (∀ (x₀ y₀ : Polynomial K),
    let g : Polynomial K := EuclideanDomain.gcd x₀ y₀;
    let V : Polynomial K := x₀ ^ 3 - Polynomial.X * y₀ ^ 3;
    V ≠ 0 → g ^ 3 ∣ V ∧ Squarefree (V / g ^ 3) ∧
      ∀ qp : Polynomial K, Irreducible qp → qp ^ 2 ∣ V →
        emultiplicity qp V ≤ 4 * emultiplicity qp g) ∧
  (∀ (M t : ℕ), 1 ≤ M → ¬(3 ∣ M) →
    let N : ℕ := M - 1;
    let sLen : ℕ := (M + 2) / 3;
    let isV : Polynomial K → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial K → Prop :=
      fun V => isV (V - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ M));
    let Axy : Finset ((Fin sLen → K) × (Fin sLen → K)) :=
      @Finset.filter ((Fin sLen → K) × (Fin sLen → K))
        (fun p => isA (poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3))
        (Classical.decPred _) Finset.univ;
    (∀ V : Polynomial K, isA V →
      ∃ p ∈ Axy, V = poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3) ∧
    (Axy.card = q ^ (M - sLen)) ∧
    (((@Finset.filter ((Fin sLen → K) × (Fin sLen → K))
        (fun p => t ≤ (EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree)
        (Classical.decPred _) Axy).card : ℝ)
      ≤ (3 / 2 : ℝ) * (Axy.card : ℝ) * (q : ℝ) ^ (-(t : ℤ))) ∧
    ((∑ p ∈ Axy, ((EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree : ℝ))
      ≤ (3 / 4 : ℝ) * (Axy.card : ℝ))) ∧
  (∀ (qp γ X Y : Polynomial K),
    qp.Monic → Irreducible qp → qp ∣ (γ ^ 3 - Polynomial.X) →
    emultiplicity qp (X ^ 3 - (Polynomial.X : Polynomial K) * Y ^ 3) =
      min (3 * emultiplicity qp (X - γ * Y)) (1 + 3 * emultiplicity qp Y)) ∧
  (∀ (k₁ k₂ : ℕ) (S U₀ B : Polynomial K),
    B.Monic → B ≠ 0 → IsCoprime B S →
    (∀ qp : Polynomial K, qp.Monic → Irreducible qp → qp ∣ B → qp ^ 2 ∣ B) →
    let primes : Finset (Polynomial K) := primesDiv B;
    let expOf : Polynomial K → ℕ := fun qp => (UniqueFactorizationMonoid.normalizedFactors B).count qp;
    let J_B : Polynomial K := ∏ qp ∈ primes, qp ^ ((expOf qp + 2) / 3);
    J_B.natDegree ≤ min k₁ k₂ →
    2 * J_B.natDegree ≤ B.natDegree ∧
    (∀ (X X' : Fin k₁ → K) (Y Y' : Fin k₂ → K),
      J_B ∣ (poly k₁ X' - poly k₁ X) → J_B ∣ (poly k₂ Y' - poly k₂ Y) →
      (B ∣ (U₀ + S ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)) ↔
       B ∣ (U₀ + S ^ 3 * (poly k₁ X' ^ 3 - Polynomial.X * poly k₂ Y' ^ 3)))) ∧
    ((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
        (fun xy => B ∣ (U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)))
        (Classical.decPred _) Finset.univ).card : ℝ) / (q : ℝ) ^ (k₁ + k₂)
      ≤ (∏ qp ∈ primes, (q : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ))) ∧
    (∏ qp ∈ primes, (q : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ)))
      ≤ (q : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ))) ∧
  (∃ (Ctail Cmom : ℝ), 0 < Ctail ∧ 0 < Cmom ∧
    ∀ (K_gap : ℕ), ∃ (n₀ : ℕ), ∀ (C n r k₁ k₂ : ℕ) (S V₀ : Polynomial K),
      1 ≤ C → n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
      S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
      (2 * (n + r)) / 3 ≤ k₁ + k₂ + K_gap →
      k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
      V₀ ≠ 0 → n - n / 1000 ≤ V₀.natDegree → V₀.natDegree ≤ n + n / 1000 →
      3 * S.natDegree + 3 * max k₁ k₂ ≤ V₀.natDegree →
      let H : ℕ := n / 10 ^ 42;
      let g₀ : Polynomial K := EuclideanDomain.gcd V₀ (S ^ 3);
      let powerfulDeg : Polynomial K → ℕ := fun V =>
        ∑ qp ∈ primesDiv V,
          @ite ℕ (qp ^ 2 ∣ V) (Classical.propDecidable _)
            ((UniqueFactorizationMonoid.normalizedFactors V).count qp * qp.natDegree) 0;
      (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
          (fun xy =>
            let V := V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
            H < powerfulDeg V)
          (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ (k₁ + k₂))
        ≤ Ctail * (q : ℝ) ^ (-((H : ℝ) / 8))) ∧
      ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
          let Vtilde := (V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)) / g₀;
          ∑ qp ∈ primesDiv Vtilde,
            ((((UniqueFactorizationMonoid.normalizedFactors Vtilde).count qp - 1 : ℕ) : ℝ) * (qp.natDegree : ℝ))) / ((q : ℝ) ^ (k₁ + k₂))
        ≤ Cmom)) ∧
  (∀ s : ℕ, 2 ≤ s →
    let S : Polynomial K := Polynomial.X + 1;
    let V₀ : Polynomial K := Polynomial.X ^ (3 * s);
    (@Finset.filter ((Fin (s - 1) → K) × (Fin (s - 1) → K))
      (fun xy => V₀ ∣ (V₀ + S ^ 3 * (poly (s - 1) xy.1 ^ 3 - Polynomial.X * poly (s - 1) xy.2 ^ 3)))
      (Classical.decPred _) Finset.univ).card = 1 ∧
    (q : ℝ) ^ (-(2 * (s - 1) : ℤ)) > (q : ℝ) ^ (-(2 * s : ℤ)))
)) := by
  classical
  intro hf
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := ZMod 3
  let q : ℕ := Fintype.card K
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c
  let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
    (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
      (Classical.decPred _) Finset.univ).image (monicPoly d)
  let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
    Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
      @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d))
  let L_Q : Polynomial K → ℝ := fun Q =>
    ∏ p ∈ primesDiv Q, (1 - (q : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹
  let G_Q : Polynomial K → ℕ → ℝ := fun Q w =>
    ∑ d ∈ Finset.range (w + 1),
      ∑ c : Fin d → K,
        @ite ℝ (Squarefree (monicPoly d c) ∧ IsCoprime (monicPoly d c) Q) (Classical.propDecidable _)
          (L_Q (monicPoly d c) / (q : ℝ) ^ d) 0
  let H_poly : Polynomial K → ℕ → Polynomial ℝ := fun Q w =>
    ∏ d ∈ Finset.range (w + 1),
      ∏ p ∈ irrOfDeg d,
        @ite (Polynomial ℝ) (p ∣ Q) (Classical.propDecidable _)
          (Polynomial.C ((1 - (q : ℝ) ^ (-(d : ℤ)))⁻¹) *
            (1 - Polynomial.C ((q : ℝ) ^ (-(d : ℤ))) * Polynomial.X ^ d))
          (1 + Polynomial.C (((q : ℝ) ^ (-(d : ℤ))) ^ 2 / (1 - (q : ℝ) ^ (-(d : ℤ)))) *
            (Polynomial.X ^ d - Polynomial.X ^ (2 * d)))
  let h_Q : Polynomial K → ℕ → ℝ := fun Q j => (H_poly Q j).coeff j
  let x : Polynomial K := Polynomial.X
  have hexpr : L_Q x * G_Q x 0 =
      ∑ j ∈ Finset.range (0 + 1), ((0 - j + 1 : ℕ) : ℝ) * h_Q x j :=
    ((hf K).1 x Polynomial.X_ne_zero).2.2.2.1 0
  have hm0 (c : Fin 0 → K) : monicPoly 0 c = 1 := by
    simp [monicPoly, poly]
  have hm1 (c : Fin 1 → K) : monicPoly 1 c = Polynomial.X + Polynomial.C (c 0) := by
    simp [monicPoly, poly]
  have hmemp {d : ℕ} {p : Polynomial K} :
      p ∈ irrOfDeg d ↔ ∃ c : Fin d → K, Irreducible (monicPoly d c) ∧ monicPoly d c = p := by
    simp only [irrOfDeg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi0 : irrOfDeg 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨c, hc, _⟩ := hmemp.mp hp
    rw [hm0] at hc
    exact hc.not_isUnit isUnit_one
  have hXmem : x ∈ irrOfDeg 1 := by
    apply hmemp.mpr
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simpa [hm1] using (Polynomial.irreducible_X : Irreducible x)
    · simp [hm1, x]
  have hdiv1 : primesDiv 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨d, hd, h'p⟩ := Finset.mem_biUnion.mp hp
    simp only [Polynomial.natDegree_one, zero_add, Finset.mem_range] at hd
    obtain rfl : d = 0 := by omega
    simp [hi0] at h'p
  have hdivX : primesDiv x = {x} := by
    ext p
    constructor
    · intro hp
      obtain ⟨d, hd, h'p⟩ := Finset.mem_biUnion.mp hp
      have hd' : d < 2 := by simpa [x] using hd
      obtain ⟨hirr, hdvd⟩ := Finset.mem_filter.mp h'p
      obtain ⟨c, hci, rfl⟩ := hmemp.mp hirr
      have hd1 : d = 1 := by
        by_contra hbad
        obtain rfl : d = 0 := by omega
        exact hci.not_isUnit ((hm0 c).symm ▸ isUnit_one)
      subst d
      apply Finset.mem_singleton.mpr
      exact Polynomial.eq_of_monic_of_associated (hm1 c ▸ Polynomial.monic_X_add_C (c 0))
        Polynomial.monic_X (hci.associated_of_dvd Polynomial.irreducible_X hdvd)
    · intro hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_biUnion.mpr
        ⟨1, by simp [x], Finset.mem_filter.mpr ⟨hXmem, dvd_rfl⟩⟩
  have hL1 : L_Q 1 = 1 := by simp [L_Q, hdiv1]
  have hLx : L_Q x = 3 / 2 := by
    norm_num [L_Q, hdivX, q, K, x, ZMod.card]
  have hG0 : G_Q x 0 = 1 := by
    simp [G_Q, hm0, hL1, isCoprime_one_left]
  have hh0 : h_Q x 0 = 1 := by
    simp [h_Q, H_poly, hi0]
  norm_num [hLx, hG0, hh0] at hexpr

