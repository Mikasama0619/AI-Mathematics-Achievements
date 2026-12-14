import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveTruncation

/- Adapted from SieveAsymptotic by Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, Apache-2.0.
The four branches with zero to three prime factors are recombined
using the signed Buchstab identity. Inputs are the unconditional rough
and smooth column estimates from this project. -/

namespace MaynardReduction.Sieve
open Finset Filter TripleBoxes TripleDispersion TypePrep RoughWindows
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 1800000 in
private lemma buchstab_sum_Icc_eq {z₀ z₁ y : ℝ} (hz : z₀ ≤ z₁) (hy : 1 ≤ y) {L U : ℕ} (hL : 1 ≤ L) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w m) =
    (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
      if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha z₀ z₁ d : ℂ) * w (d * ℓ) else 0) -
    (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ)),
      ∑ n ∈ Finset.Icc 1 U,
        if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
        then (buchstabAlpha z₀ z₁ d : ℂ) * w (d * p * n) else 0) := by
  have hDom : (Finset.Icc 1 U).filter (fun m => 1 * m ∈ Finset.Icc L U) = Finset.Icc L U := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, one_mul]; omega
  have hPt : ∀ m ∈ Finset.Icc L U,
      (if IsRoughGt z₁ m then (1 : ℂ) else 0) * w m =
      (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w m -
      (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w m := fun m hm => by
    have hm1 : 1 ≤ m := hL.trans (Finset.mem_Icc.mp hm).1
    have hReal := buchstab_truncation hz hy hm1
    have hC : (if IsRoughGt z₁ m then (1 : ℂ) else 0) =
        (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) -
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) := by
      have hCast := congrArg (fun r : ℝ => (r : ℂ)) hReal
      push_cast at hCast
      simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at hCast
      exact hCast
    rw [hC, sub_mul]
  calc (∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w m)
        = ∑ m ∈ Finset.Icc L U, (if IsRoughGt z₁ m then (1 : ℂ) else 0) * w m := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    _ = (∑ m ∈ (Finset.Icc 1 U).filter (fun m => 1 * m ∈ Finset.Icc L U),
          (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w (1 * m)) -
        (∑ m ∈ (Finset.Icc 1 U).filter (fun m => 1 * m ∈ Finset.Icc L U),
          (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
            ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
              (buchstabAlpha z₀ z₁ d : ℂ) * (if RoughWindows.IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w (1 * m)) := by
          rw [hDom, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m hm => by simpa only [one_mul] using hPt m hm
    _ = _ := by
          rw [buchstab_tterm_sum_eq hy (u := 1) le_rfl w, buchstab_vterm_sum_eq hz hy (u := 1) le_rfl w]
          simp only [one_mul]

private def liftConstraintLast {r : ℕ} (c : MonomialConstraint r) : MonomialConstraint (r + 1) where
  exp := Fin.snoc c.exp 0
  bound := c.bound
  isStrict := c.isStrict
  pivot := c.pivot.castSucc
  pivot_ne := by simpa [Fin.snoc_castSucc] using c.pivot_ne

private lemma liftConstraintLast_sepWidth {r : ℕ} (c : MonomialConstraint r) :
    (liftConstraintLast c).sepWidth = c.sepWidth := by
  dsimp [MonomialConstraint.sepWidth, liftConstraintLast]
  congr 3
  · rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private lemma liftConstraintLast_holds {r : ℕ} (c : MonomialConstraint r) (n : Fin (r + 1) → ℕ) :
    (liftConstraintLast c).holds n ↔ c.holds (fun i : Fin r => n i.castSucc) := by
  dsimp [MonomialConstraint.holds, liftConstraintLast]
  have hProd : (∏ i : Fin (r + 1), ((n i : ℝ)) ^ ((Fin.snoc c.exp 0 : Fin (r + 1) → ℝ) i)) =
      ∏ i : Fin r, ((n i.castSucc : ℝ)) ^ (c.exp i) := by
    rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [hProd]

private lemma norm_apWeightC_le_two (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ‖apWeightC a q n‖ ≤ 2 := by
  have h1 := norm_apWeightC_le a q n
  have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi (by positivity)
  have h3 : (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith only [h1, h2, h3]

set_option maxHeartbeats 1800000 in
private lemma sieveAsymptotic_primes_small_x_le
    {a : ℤ} {r L_tgt U_tgt : ℕ} {A X₀ x Q₁ Q₂ z : ℝ} {P : Fin r → ℝ} {constraints : List (MonomialConstraint r)}
    (hA : 0 < A) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : ∀ i : Fin r, 1 ≤ P i) (hPprodLe : (∏ i : Fin r, P i) ≤ x) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m),
            apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
      (32 * (2 : ℝ) ^ r * X₀ ^ 3 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hX0pos : 0 < X₀ := hxPos.trans hxLt
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hCardQ1 : (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) ≤ 2 * Q₁ := by
    have h1 : ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card ≤ ⌊2 * Q₁⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [dyadicIoc])
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hQ1]))
  have hCardQ2 : (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) ≤ 2 * Q₂ := by
    have h1 : ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card ≤ ⌊2 * Q₂⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [dyadicIoc])
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hQ2]))
  have hCardP : (((dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)).card : ℝ) ≤
      (2 : ℝ) ^ r * x := by
    have h1 : ((dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)).card ≤
        ∏ i : Fin r, ⌊2 * P i⌋₊ := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [dyadicBox, Fintype.card_piFinset]
      exact Finset.prod_le_prod fun i _ => by simp [dyadicIoc]
    calc (((dyadicBox P).filter _).card : ℝ) ≤ ∏ i : Fin r, (⌊2 * P i⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ ∏ i : Fin r, (2 * P i) :=
          h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (by linarith only [hP1 i]))
      _ = (2 : ℝ) ^ r * ∏ i : Fin r, P i := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ (2 : ℝ) ^ r * x := mul_le_mul_of_nonneg_left hPprodLe (by positivity)
  have hCardM : ∀ p : Fin r → ℕ,
      (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m)).card : ℝ) ≤ 2 * x := fun p => by
    have h1 : ((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m)).card ≤ ⌊2 * x⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hxPos]))
  have hInner : ∀ q : ℕ, 1 ≤ q →
      ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
        ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m),
          apWeightC a q ((∏ i : Fin r, p i) * m)‖ ≤ 4 * (2 : ℝ) ^ r * x ^ 2 := fun q hq => by
    calc _ ≤ ∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ _m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m),
                (2 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_apWeightC_le_two a hq _))
      _ ≤ ∑ _p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p), (4 * x) :=
            Finset.sum_le_sum fun p _ => by
              simp only [Finset.sum_const, nsmul_eq_mul]; linarith only [hCardM p]
      _ = (((dyadicBox P).filter _).card : ℝ) * (4 * x) := by simp
      _ ≤ ((2 : ℝ) ^ r * x) * (4 * x) := mul_le_mul_of_nonneg_right hCardP (by linarith only [hxPos])
      _ = 4 * (2 : ℝ) ^ r * x ^ 2 := by ring
  have hQ :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt z m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) ≤ 16 * (2 : ℝ) ^ r * x ^ 3 := by
    calc _ ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (4 * (2 : ℝ) ^ r * x ^ 2) :=
            Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ =>
              hInner (q₁ * q₂) (Nat.mul_pos (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega)
                (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega))
      _ = (((dyadicIoc Q₁).filter _).card : ℝ) * (((dyadicIoc Q₂).filter _).card : ℝ) * (4 * (2 : ℝ) ^ r * x ^ 2) := by simp [mul_assoc]
      _ ≤ (2 * Q₁) * (2 * Q₂) * (4 * (2 : ℝ) ^ r * x ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCardQ1 hCardQ2 (Nat.cast_nonneg _) (by linarith only [hQ1])) (by positivity)
      _ = 16 * (2 : ℝ) ^ r * (Q₁ * Q₂) * x ^ 2 := by ring
      _ ≤ 16 * (2 : ℝ) ^ r * x * x ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQleX (by positivity)) (sq_nonneg x)
      _ = 16 * (2 : ℝ) ^ r * x ^ 3 := by ring
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc _ ≤ (16 * (2 : ℝ) ^ r * x ^ 3) * (Real.log x) ^ A := mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hlogPos.le A)
    _ ≤ (32 * (2 : ℝ) ^ r * X₀ ^ 3 * x) * (Real.log X₀) ^ A :=
        mul_le_mul (by
          have h1 : x ^ 2 ≤ X₀ ^ 2 := pow_le_pow_left₀ hxPos.le hxLt.le 2
          have h2 : x ^ 3 ≤ X₀ ^ 3 := pow_le_pow_left₀ hxPos.le hxLt.le 3
          have h3 : (1 : ℝ) ≤ x := by linarith only [hx16]
          have h4 : x ^ 3 ≤ X₀ ^ 3 * x := by nlinarith only [h2, h3, pow_nonneg hX0pos.le 3]
          nlinarith only [h4, show (0 : ℝ) < (2 : ℝ) ^ r by positivity, pow_pos hxPos 3])
          hlogLe (Real.rpow_nonneg hlogPos.le A) (by positivity)
    _ = (32 * (2 : ℝ) ^ r * X₀ ^ 3 * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sieveAsymptotic_one_of_engines
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊2 * x⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) m‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_t, hCtPos, x_t, hxt_16, hT⟩ := h5SieveAsymptotic_sieveAsymptotic_tterm_r0_le (a := a) hε hA
  obtain ⟨C_v, hCvPos, x_v, hxv_16, hV⟩ := h5SieveAsymptotic_sieveAsymptotic_vterm_r0_le ha hε hA
  obtain ⟨x_z, hxz⟩ := eventually_atTop.mp z0Param_eventually_le_rpow_17
  let X₀ : ℝ := max (max x_t x_v) (max 16 x_z)
  have hX0_16 : 16 ≤ X₀ := (le_max_left 16 x_z).trans (le_max_right _ _)
  let C_big : ℝ := C_t + C_v
  let C_small : ℝ := 16 * X₀ ^ 2 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L U hx16 hReg hQlo hLlo hUhi
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  by_cases hxBig : X₀ ≤ x
  · have hxt : x_t ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hxv : x_v ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxBig)
    have hxz0 : z0Param x ≤ z1Param x ε :=
      (hxz x ((le_max_right 16 x_z).trans ((le_max_right _ _).trans hxBig))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
    obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
    have hY1ge1 : 1 ≤ y1Param x ε Q₁ Q₂ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
    have hTri : ∀ q₁ q₂ : ℕ,
        ‖∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) m‖ ≤
        ‖∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
          if d * ℓ ∈ Finset.Icc L U then (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * ℓ) else 0‖ +
        ‖∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ RoughWindows.IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
              then (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ := fun q₁ q₂ => by
      rw [buchstab_sum_Icc_eq hxz0 hY1ge1 hL1 (apWeightC a (q₁ * q₂))]
      exact norm_sub_le _ _
    have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri q₁ q₂
    simp only [Finset.sum_add_distrib] at hSum
    have hBt := hT x Q₁ Q₂ L U hxt hReg hQlo hLlo hUhi
    have hBv := hV x Q₁ Q₂ L U hxv hReg hQlo hLlo hUhi
    calc _ ≤ C_big * x / (Real.log x) ^ A := by
          linarith only [hSum, hBt, hBv, show C_t * x / (Real.log x) ^ A + C_v * x / (Real.log x) ^ A = C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  · have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQ1 := hReg.1; have hQ2 := hReg.2.1
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hCardQ1 : (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) ≤ 2 * Q₁ := by
      have h1 : ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card ≤ ⌊2 * Q₁⌋₊ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [dyadicIoc])
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hQ1]))
    have hCardQ2 : (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) ≤ 2 * Q₂ := by
      have h1 : ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card ≤ ⌊2 * Q₂⌋₊ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [dyadicIoc])
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hQ2]))
    have hCardM : (((Finset.Icc L U).filter (IsRoughGt (z1Param x ε))).card : ℝ) ≤ 2 * x := by
      have h1 : ((Finset.Icc L U).filter (IsRoughGt (z1Param x ε))).card ≤ U :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp; omega)
      exact (Nat.cast_le.mpr (h1.trans hUhi)).trans (Nat.floor_le (by linarith only [hxPos]))
    have hSum :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) m‖) ≤ 16 * x ^ 2 := by
      calc _ ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (4 * x) :=
              Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => by
                have hqPos : 1 ≤ q₁ * q₂ := Nat.mul_pos (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega)
                  (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega)
                calc _ ≤ ∑ _m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), (2 : ℝ) :=
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_apWeightC_le_two a hqPos m)
                  _ = (((Finset.Icc L U).filter _).card : ℝ) * 2 := by simp
                  _ ≤ (2 * x) * 2 := mul_le_mul_of_nonneg_right hCardM (by norm_num)
                  _ = 4 * x := by ring
        _ = (((dyadicIoc Q₁).filter _).card : ℝ) * (((dyadicIoc Q₂).filter _).card : ℝ) * (4 * x) := by simp [mul_assoc]
        _ ≤ (2 * Q₁) * (2 * Q₂) * (4 * x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hCardQ1 hCardQ2 (Nat.cast_nonneg _) (by linarith only [hQ1])) (by linarith only [hxPos])
        _ = 16 * (Q₁ * Q₂) * x := by ring
        _ ≤ 16 * x * x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQleX (by norm_num)) hxPos.le
        _ = 16 * x ^ 2 := by ring
    have hlogLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    calc _ ≤ (16 * x ^ 2) * (Real.log x) ^ A := mul_le_mul_of_nonneg_right hSum (Real.rpow_nonneg hlogPos.le A)
      _ ≤ (16 * X₀ ^ 2 * x) * (Real.log X₀) ^ A :=
          mul_le_mul (by
            have h1 : x ≤ X₀ ^ 2 := by nlinarith only [hxLt, hX0_16]
            nlinarith only [h1, hxPos]) hlogLe (Real.rpow_nonneg hlogPos.le A) (by positivity)
      _ ≤ max C_big C_small * x := by
          have hCsm : 16 * X₀ ^ 2 * (Real.log X₀) ^ A ≤ max C_big C_small :=
            (show 16 * X₀ ^ 2 * (Real.log X₀) ^ A ≤ C_small by dsimp [C_small]; linarith).trans (le_max_right _ _)
          nlinarith only [hCsm, hxPos]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_separate_primes_m_le
    (r W_max : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (a : ℤ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * (r + 1)) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ C_box : ℝ) (L_tgt U_tgt : ℕ) (P : Fin r → ℝ) (constraints : List (MonomialConstraint r)),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        ⌊x / 2⌋₊ ≤ L_tgt → U_tgt ≤ ⌊2 * x⌋₊ →
        (∀ i : Fin r, z1Param x ε ≤ P i) →
        (∏ i : Fin r, P i) ≤ x ^ ((19 : ℝ) / 28 + 5 * internalEps ε) →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        0 ≤ C_box →
        (∀ (M_in : ℝ) (lo hi : Fin r → ℕ) (L U : ℕ),
          1 ≤ M_in → x / (2 : ℝ) ^ (r + 2) ≤ (∏ i : Fin r, P i) * M_in → (∏ i : Fin r, P i) * M_in ≤ x →
          (∀ i : Fin r, ⌊P i⌋₊ < lo i ∧ hi i ≤ ⌊2 * P i⌋₊) →
          ⌊M_in⌋₊ < L → U ≤ ⌊2 * M_in⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ p ∈ Fintype.piFinset (fun i : Fin r => Finset.Icc (lo i) (hi i)),
                (if ∀ i : Fin r, (p i).Prime then (1 : ℂ) else 0) *
                  ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)),
                    apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (((r + 1) * C_K : ℕ) : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
          ((r + 3 : ℕ) : ℝ) * (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := r + 1) 0 (W_max + 32 * (r + 1)) a A 1 hA one_pos
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) ∧ (32 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
      simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
        abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (32 : ℝ)
    filter_upwards [h1, h2] with x a1 a2; exact ⟨a1, a2⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x_sep x_ev, hxSep16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ C_box L_tgt U_tgt P constraints hx0 hReg hLtgt hUtgt hPz hPprodHi hWsum hCboxNn hSubBox
  have hxSep : x_sep ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := hxSep16.trans hxSep
  obtain ⟨hLogCK, h32_5⟩ := hxEv x ((le_max_right _ _).trans hx0)
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hLtgtGt : x / 4 < (L_tgt : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L_tgt : ℝ) := Nat.cast_le.mpr hLtgt
    linarith only [h1, h2, hx16]
  have hLtgtPos : (0 : ℝ) < (L_tgt : ℝ) := by linarith only [hLtgtGt, hxPos]
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hP17 : ∀ i : Fin r, x ^ ((1 : ℝ) / 7) ≤ P i := fun i =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans (hPz i)
  have hP1 : ∀ i : Fin r, 1 ≤ P i := fun i => (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans (hP17 i)
  have hPprod1 : 1 ≤ ∏ i : Fin r, P i := by
    calc (1 : ℝ) = ∏ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin r, P i := h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn (fun _ _ => zero_le_one) (fun i _ => hP1 i)
  have h2r2Pos : (0 : ℝ) < (2 : ℝ) ^ (r + 2) := by positivity
  have h2r2Le32 : (2 : ℝ) ^ (r + 2) ≤ 32 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ 5 by omega)).trans_eq (by norm_num)
  let M_base : ℝ := x / ((2 : ℝ) ^ (r + 2) * ∏ i : Fin r, P i)
  have hMbase10 : x ^ ((1 : ℝ) / 10) ≤ M_base := by
    dsimp [M_base]; rw [le_div_iff₀ (mul_pos h2r2Pos (by linarith only [hPprod1]))]
    calc x ^ ((1 : ℝ) / 10) * ((2 : ℝ) ^ (r + 2) * ∏ i : Fin r, P i)
          ≤ x ^ ((1 : ℝ) / 10) * (x ^ ((1 : ℝ) / 5) * x ^ ((19 : ℝ) / 28 + 5 * ε₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (h2r2Le32.trans h32_5) hPprodHi (by linarith only [hPprod1]) (by positivity)) (by positivity)
      _ = x ^ ((1 : ℝ) / 10 + 1 / 5 + (19 / 28 + 5 * ε₁)) := by rw [← mul_assoc, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hMbase1 : 1 ≤ M_base := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hMbase10
  have hMrange : ∀ p ∈ dyadicBox P, ∀ m ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt → m ∈ Finset.Ioc ⌊M_base⌋₊ ⌊(2 : ℝ) ^ (r + 3) * M_base⌋₊ := fun p hp m _ hpm => by
    have hpGt : ∀ i : Fin r, P i < (p i : ℝ) := fun i => by
      have : (⌊P i⌋₊ : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hp i)).1
      linarith [Nat.lt_floor_add_one (P i)]
    have hpLe : ∀ i : Fin r, (p i : ℝ) ≤ 2 * P i := fun i =>
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hp i)).2).trans (Nat.floor_le (by linarith only [hP1 i]))
    have hProdGt : (∏ i : Fin r, P i) ≤ ∏ i : Fin r, (p i : ℝ) :=
      h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn (fun i _ => by linarith only [hP1 i]) (fun i _ => (hpGt i).le)
    have hProdLe : (∏ i : Fin r, (p i : ℝ)) ≤ (2 : ℝ) ^ r * ∏ i : Fin r, P i := by
      calc (∏ i : Fin r, (p i : ℝ)) ≤ ∏ i : Fin r, (2 * P i) :=
            h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn (fun _ _ => Nat.cast_nonneg _) (fun i _ => hpLe i)
        _ = (2 : ℝ) ^ r * ∏ i : Fin r, P i := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hpmGt : x / 4 < ((∏ i : Fin r, p i : ℕ) : ℝ) * (m : ℝ) := by
      have h1 : (L_tgt : ℝ) ≤ (((∏ i : Fin r, p i) * m : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hpm).1
      rw [Nat.cast_mul] at h1; linarith only [hLtgtGt, h1]
    have hpmLe : ((∏ i : Fin r, p i : ℕ) : ℝ) * (m : ℝ) ≤ 2 * x := by
      have h1 : (((∏ i : Fin r, p i) * m : ℕ) : ℝ) ≤ 2 * x :=
        (Nat.cast_le.mpr ((Finset.mem_Icc.mp hpm).2.trans hUtgt)).trans (Nat.floor_le (by linarith only [hxPos]))
      simpa only [Nat.cast_mul] using h1
    rw [Nat.cast_prod] at hpmGt hpmLe
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · have hMlt : M_base < (m : ℝ) := by
        dsimp [M_base]; rw [div_lt_iff₀ (mul_pos h2r2Pos (by linarith only [hPprod1]))]
        have h1 := mul_le_mul_of_nonneg_right hProdLe (Nat.cast_nonneg m)
        have h2pow : (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by rw [pow_add]; ring
        linarith only [hpmGt, h1, show (m : ℝ) * ((2 : ℝ) ^ (r + 2) * ∏ i : Fin r, P i) = 4 * (((2 : ℝ) ^ r * ∏ i : Fin r, P i) * (m : ℝ)) by rw [h2pow]; ring]
      exact_mod_cast (Nat.floor_le (by linarith only [hMbase1])).trans_lt hMlt
    · have hEq : (2 : ℝ) ^ (r + 3) * M_base = 2 * x / ∏ i : Fin r, P i := by
        dsimp [M_base]; rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
        field_simp [h2r2Pos.ne', (show (0 : ℝ) < ∏ i : Fin r, P i by linarith only [hPprod1]).ne']
      rw [hEq, le_div_iff₀ (by linarith only [hPprod1])]
      have h1 := mul_le_mul_of_nonneg_right hProdGt (Nat.cast_nonneg m)
      linarith only [hpmLe, h1]

  have hSplitM : ∀ q : ℕ,
      (∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
        ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
          apWeightC a q ((∏ i : Fin r, p i) * m)) =
      ∑ j ∈ Finset.range (r + 3),
        ∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a q ((∏ i : Fin r, p i) * m) := fun q => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpBox : p ∈ dyadicBox P := (Finset.mem_filter.mp hp).1
    have hIocBi : Finset.Ioc ⌊M_base⌋₊ ⌊(2 : ℝ) ^ (r + 3) * M_base⌋₊ =
        (Finset.range (r + 3)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * M_base)) :=
      Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [hMbase1]) (r + 3)
    have hFiltEq :
        (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m) =
        ((Finset.range (r + 3)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * M_base))).filter
          (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m) := by
      rw [← hIocBi]; ext m; simp only [Finset.mem_filter]
      constructor
      · intro ⟨hmI, hpm, hrg⟩; exact ⟨hMrange p hpBox m hmI hpm, hpm, hrg⟩
      · intro ⟨hmO, hpm, hrg⟩
        have hm1 : 1 ≤ m := by have : 1 ≤ ⌊M_base⌋₊ := Nat.le_floor hMbase1; have := (Finset.mem_Ioc.mp hmO).1; omega
        have hp1 : 1 ≤ ∏ i : Fin r, p i :=
          Finset.one_le_prod fun i _ => by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hpBox i)).1; omega
        have hmLe : m ≤ ⌊2 * x⌋₊ := (Nat.le_mul_of_pos_left m hp1).trans ((Finset.mem_Icc.mp hpm).2.trans hUtgt)
        exact ⟨Finset.mem_Icc.mpr ⟨hm1, hmLe⟩, hpm, hrg⟩
    rw [hFiltEq, Finset.filter_biUnion]
    refine Finset.sum_biUnion ?_
    intro j₁ hj₁ j₂ hj₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_dyadicIoc_pow2 (by linarith only [hMbase1]) (r + 3) hj₁ hj₂ hne)

  have hEachJ : ∀ j ∈ Finset.range (r + 3),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) ≤
      (C_err + C_box) * x / (Real.log x) ^ A := by
    intro j hj
    have hjLe : j ≤ r + 2 := by have := Finset.mem_range.mp hj; omega
    let M_in : ℝ := (2 : ℝ) ^ j * M_base
    have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2jLe : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (r + 2) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjLe
    have hMin10 : x ^ ((1 : ℝ) / 10) ≤ M_in := hMbase10.trans (le_mul_of_one_le_left (by linarith only [hMbase1]) h2jGe1)
    have hMin1 : 1 ≤ M_in := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hMin10
    have hPMprod : (∏ i : Fin r, P i) * M_in = (2 : ℝ) ^ j / (2 : ℝ) ^ (r + 2) * x := by
      dsimp [M_in, M_base]
      field_simp [h2r2Pos.ne', (show (0 : ℝ) < ∏ i : Fin r, P i by linarith only [hPprod1]).ne']
    have hPMlo : x / (2 : ℝ) ^ (r + 2) ≤ (∏ i : Fin r, P i) * M_in := by
      rw [hPMprod]
      calc x / (2 : ℝ) ^ (r + 2) = (1 / (2 : ℝ) ^ (r + 2)) * x := by ring
        _ ≤ ((2 : ℝ) ^ j / (2 : ℝ) ^ (r + 2)) * x := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2jGe1 h2r2Pos.le) hxPos.le
    have hPMhi : (∏ i : Fin r, P i) * M_in ≤ x := by
      rw [hPMprod]
      have h1 : (2 : ℝ) ^ j / (2 : ℝ) ^ (r + 2) ≤ 1 := (div_le_one h2r2Pos).mpr h2jLe
      linarith only [mul_le_mul_of_nonneg_right h1 hxPos.le]
    let N : Fin (r + 1) → ℝ := Fin.snoc P M_in
    let cUp : MonomialConstraint (r + 1) := ⟨fun _ => 1, (U_tgt : ℝ), false, Fin.last r, by norm_num⟩
    let cLo : MonomialConstraint (r + 1) := ⟨fun _ => -1, ((L_tgt : ℝ))⁻¹, false, Fin.last r, by norm_num⟩
    let constraints' : List (MonomialConstraint (r + 1)) := cUp :: cLo :: constraints.map liftConstraintLast
    let α : (Fin (r + 1) → ℕ) → ℂ := fun n =>
      if (∀ i : Fin r, (n i.castSucc).Prime) ∧ IsRoughGt (z1Param x ε) (n (Fin.last r)) then (1 : ℂ) else 0
    have hN1 : ∀ i : Fin (r + 1), 1 ≤ N i := fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa [N] using hMin1
      · simpa [N] using hP1 k
    have hN10 : ∀ i : Fin (r + 1), x ^ ((1 : ℝ) / 10) ≤ N i := fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa [N] using hMin10
      · simpa [N] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num : (1 : ℝ) / 10 ≤ 1 / 7)).trans (hP17 k)
    have hNprod : (∏ i : Fin (r + 1), N i) ≤ 1 * x := by
      rw [Fin.prod_univ_castSucc, one_mul]; simpa [N] using hPMhi
    have hWsum' : (constraints'.map MonomialConstraint.sepWidth).sum ≤ W_max + 32 * (r + 1) := by
      have hWup : cUp.sepWidth ≤ 16 * (r + 1) := by
        dsimp [MonomialConstraint.sepWidth, cUp]; simp only [abs_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_one]
        have h1 : ⌈(12 : ℝ) * ((r + 1 : ℕ) : ℝ)⌉₊ = 12 * (r + 1) := by exact_mod_cast Nat.ceil_natCast (12 * (r + 1))
        rw [h1]; omega
      have hWlo : cLo.sepWidth ≤ 16 * (r + 1) := by
        dsimp [MonomialConstraint.sepWidth, cLo]; simp only [abs_neg, abs_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_one]
        have h1 : ⌈(12 : ℝ) * ((r + 1 : ℕ) : ℝ)⌉₊ = 12 * (r + 1) := by exact_mod_cast Nat.ceil_natCast (12 * (r + 1))
        rw [h1]; omega
      have hMap : (constraints.map liftConstraintLast).map MonomialConstraint.sepWidth =
          constraints.map MonomialConstraint.sepWidth := by
        rw [List.map_map]; exact List.map_congr_left fun c _ => liftConstraintLast_sepWidth c
      dsimp [constraints']; rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hMap]; omega
    have hPivot : ∀ c ∈ constraints', (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := fun c _ =>
      (Nat.floor_le (by positivity)).trans (hLogCK.trans (hN10 c.pivot))
    have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin (r + 1), n i).divisors.card : ℝ) ^ (0 : ℕ) := fun _ _ => by
      dsimp [α]; rw [pow_zero]; split_ifs <;> simp
    have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints', c.holds n) ↔
        ((∏ i : Fin r, n i.castSucc) * n (Fin.last r) ∈ Finset.Icc L_tgt U_tgt ∧
          ∀ c ∈ constraints, c.holds (fun i : Fin r => n i.castSucc)) := fun n hn => by
      have hnPos : ∀ i : Fin (r + 1), (0 : ℝ) < (n i : ℝ) := fun i => by
        have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn i)).1; exact_mod_cast (show 0 < n i by omega)
      have hUp : cUp.holds n ↔ (∏ i : Fin r, n i.castSucc) * n (Fin.last r) ≤ U_tgt := by
        dsimp [MonomialConstraint.holds, cUp]
        simp only [Real.rpow_one, Fin.prod_univ_castSucc]
        exact_mod_cast Iff.rfl
      have hLo : cLo.holds n ↔ L_tgt ≤ (∏ i : Fin r, n i.castSucc) * n (Fin.last r) := by
        dsimp [MonomialConstraint.holds, cLo]
        simp only [Real.rpow_neg_one, Finset.prod_inv_distrib, Fin.prod_univ_castSucc]
        have hPpos : (0 : ℝ) < (∏ i : Fin r, (n i.castSucc : ℝ)) * (n (Fin.last r) : ℝ) :=
          mul_pos (Finset.prod_pos fun i _ => hnPos i.castSucc) (hnPos (Fin.last r))
        rw [inv_le_inv₀ hPpos hLtgtPos]
        exact_mod_cast Iff.rfl
      dsimp [constraints']
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, hUp, hLo, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, fun c hc => (liftConstraintLast_holds c n).mp (h3 _ ⟨c, hc, rfl⟩)⟩
      · rintro ⟨⟨h2, h1⟩, h3⟩
        refine ⟨h1, h2, ?_⟩
        rintro _ ⟨c, hc, rfl⟩; exact (liftConstraintLast_holds c n).mpr (h3 c hc)
    have hSumBox : ∀ q : ℕ,
        (∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (dyadicIoc M_in).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a q ((∏ i : Fin r, p i) * m)) =
        ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints', c.holds n),
          α n * apWeightC a q (∏ i : Fin (r + 1), n i) := fun q => by
      let e : (Fin r → ℕ) × ℕ ≃ (Fin (r + 1) → ℕ) :=
        { toFun := fun t => Fin.snoc t.1 t.2
          invFun := fun n => (fun i => n i.castSucc, n (Fin.last r))
          left_inv := fun ⟨p, m⟩ => Prod.ext (funext fun i => by simp) (by simp)
          right_inv := fun n => by ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp }
      have hLHS :
          (∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (dyadicIoc M_in).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a q ((∏ i : Fin r, p i) * m)) =
          ∑ t ∈ dyadicBox P ×ˢ dyadicIoc M_in,
            if ((∏ i : Fin r, t.1 i) * t.2 ∈ Finset.Icc L_tgt U_tgt ∧ ∀ c ∈ constraints, c.holds t.1)
            then (if (∀ i : Fin r, (t.1 i).Prime) ∧ IsRoughGt (z1Param x ε) t.2 then (1 : ℂ) else 0) *
              apWeightC a q ((∏ i : Fin r, t.1 i) * t.2) else 0 := by
        rw [Finset.sum_product, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with h1
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hpm : (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt
          · by_cases hrg : IsRoughGt (z1Param x ε) m
            · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hpm, hrg⟩), ite_eq_left_of_eq_true _ _ (eq_true ⟨hpm, h1.2⟩),
                ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1, hrg⟩), one_mul]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hrg h.2), ite_eq_left_of_eq_true _ _ (eq_true ⟨hpm, h1.2⟩),
                ite_eq_right_of_eq_false _ _ (eq_false fun h => hrg h.2), zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hpm h.1), ite_eq_right_of_eq_false _ _ (eq_false fun h => hpm h.1)]
        · symm
          refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs with hA hB
          · exact (h1 ⟨hB.1, hA.2⟩).elim
          · exact zero_mul _
          · rfl
      rw [hLHS, Finset.sum_filter]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨hp, hm⟩ := Finset.mem_product.mp ht
        refine Fintype.mem_piFinset.mpr fun i => Fin.lastCases ?_ (fun k => ?_) i
        · simpa [e, N] using hm
        · simpa [e, N] using Fintype.mem_piFinset.mp hp k
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩, e.apply_symm_apply n⟩
        · simpa [e, N] using Fintype.mem_piFinset.mp hn k.castSucc
        · simpa [e, N] using Fintype.mem_piFinset.mp hn (Fin.last r)
      · intro t ht
        have hmem : e.toFun t ∈ dyadicBox N := by
          obtain ⟨hp, hm⟩ := Finset.mem_product.mp ht
          refine Fintype.mem_piFinset.mpr fun i => Fin.lastCases ?_ (fun k => ?_) i
          · simpa [e, N] using hm
          · simpa [e, N] using Fintype.mem_piFinset.mp hp k
        have hiff := hHoldsIff (e.toFun t) hmem
        simp only [e, Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_castSucc, α] at hiff ⊢
        by_cases hc : ∀ c ∈ constraints', c.holds (Fin.snoc t.1 t.2)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (hiff.mpr h)), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    dsimp only [M_in] at hSumBox
    rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hSumBox (q₁ * q₂))]
    refine (hSep x Q₁ Q₂ N constraints' α hxSep hQ1 hQ2 hQ34 hN1 hNprod hWsum' hPivot hαBd).trans ?_
    let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
    have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]))
    have hEachBox : ∀ jb ∈ (Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
          (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n),
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K jb, α n * apWeightC a (q₁ * q₂) (∏ i : Fin (r + 1), n i)‖) ≤
        C_box * x / (Real.log x) ^ (A + (((r + 1) * C_K : ℕ) : ℝ)) := by
      intro jb hjb
      have hjbG := (Finset.mem_filter.mp hjb).1
      let loAll : Fin (r + 1) → ℕ := fun i => ⌊N i⌋₊ + jb i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
      let hiAll : Fin (r + 1) → ℕ := fun i => ⌊N i⌋₊ + (jb i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
      have hIocEq : ∀ i : Fin (r + 1), subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (jb i) = Finset.Icc (loAll i) (hiAll i) := fun i => by
        ext u; simp only [subIoc, loAll, hiAll, Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hHiLe : ∀ i : Fin (r + 1), hiAll i ≤ ⌊2 * N i⌋₊ := fun i => by
        have hji : jb i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjbG i)
        have h1 : (jb i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
          (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
        have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith only [hN1 i])
        dsimp [hiAll]; omega
      let lo : Fin r → ℕ := fun i => loAll i.castSucc
      let hi : Fin r → ℕ := fun i => hiAll i.castSucc
      let L : ℕ := loAll (Fin.last r)
      let U : ℕ := hiAll (Fin.last r)
      have hSubEq : ∀ q : ℕ,
          (∑ n ∈ subBox N K jb, α n * apWeightC a q (∏ i : Fin (r + 1), n i)) =
          ∑ p ∈ Fintype.piFinset (fun i : Fin r => Finset.Icc (lo i) (hi i)),
            (if ∀ i : Fin r, (p i).Prime then (1 : ℂ) else 0) *
              ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin r, p i) * m) := fun q => by
        let e : (Fin r → ℕ) × ℕ ≃ (Fin (r + 1) → ℕ) :=
          { toFun := fun t => Fin.snoc t.1 t.2
            invFun := fun n => (fun i => n i.castSucc, n (Fin.last r))
            left_inv := fun ⟨p, m⟩ => Prod.ext (funext fun i => by simp) (by simp)
            right_inv := fun n => by ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp }
        symm
        have hRHS :
            (∑ p ∈ Fintype.piFinset (fun i : Fin r => Finset.Icc (lo i) (hi i)),
              (if ∀ i : Fin r, (p i).Prime then (1 : ℂ) else 0) *
                ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin r, p i) * m)) =
            ∑ t ∈ (Fintype.piFinset (fun i : Fin r => Finset.Icc (lo i) (hi i))) ×ˢ Finset.Icc L U,
              (if (∀ i : Fin r, (t.1 i).Prime) ∧ IsRoughGt (z1Param x ε) t.2 then (1 : ℂ) else 0) *
                apWeightC a q ((∏ i : Fin r, t.1 i) * t.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h1 : ∀ i : Fin r, (p i).Prime <;> by_cases h2 : IsRoughGt (z1Param x ε) m <;> simp [h1, h2]
        rw [hRHS]
        refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
        · intro t ht
          obtain ⟨hp, hm⟩ := Finset.mem_product.mp ht
          refine Fintype.mem_piFinset.mpr fun i => Fin.lastCases ?_ (fun k => ?_) i
          · rw [hIocEq (Fin.last r)]; simpa [e, L, U] using hm
          · rw [hIocEq k.castSucc]; simpa [e, lo, hi] using Fintype.mem_piFinset.mp hp k
        · intro n hn
          refine ⟨e.symm n, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩, e.apply_symm_apply n⟩
          · have := Fintype.mem_piFinset.mp hn k.castSucc; rw [hIocEq k.castSucc] at this; exact this
          · have := Fintype.mem_piFinset.mp hn (Fin.last r); rw [hIocEq (Fin.last r)] at this; exact this
        · intro t _; simp [e, α, Fin.prod_univ_castSucc]
      simp_rw [hSubEq]
      exact hSubBox M_in lo hi L U hMin1 hPMlo hPMhi
        (fun i => ⟨by simp [lo, loAll, N],
          by simpa [hi, N] using hHiLe i.castSucc⟩)
        (by simp [L, loAll, N])
        (by simpa [U, N] using hHiLe (Fin.last r))
    have hCardG : (((Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
          (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n)).card : ℝ) ≤ (Real.log x) ^ ((r + 1) * C_K) := by
      have hc : ((Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
          (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n)).card ≤ K ^ (r + 1) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
      calc _ ≤ (K : ℝ) ^ (r + 1) := by exact_mod_cast hc
        _ ≤ ((Real.log x) ^ C_K) ^ (r + 1) := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) (r + 1)
        _ = (Real.log x) ^ ((r + 1) * C_K) := by rw [← pow_mul, mul_comm]
    have hSumGood :
        (∑ jb ∈ (Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
            (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n),
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox N K jb, α n * apWeightC a (q₁ * q₂) (∏ i : Fin (r + 1), n i)‖) ≤
        C_box * x / (Real.log x) ^ A := by
      calc _ ≤ ∑ _jb ∈ (Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
              (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n),
              (C_box * x / (Real.log x) ^ (A + (((r + 1) * C_K : ℕ) : ℝ))) := Finset.sum_le_sum hEachBox
        _ = (((Fintype.piFinset fun _ : Fin (r + 1) => Finset.range K).filter
              (fun jb => ∀ n ∈ subBox N K jb, ∀ c ∈ constraints', c.holds n)).card : ℝ) *
            (C_box * x / (Real.log x) ^ (A + (((r + 1) * C_K : ℕ) : ℝ))) := by simp
        _ ≤ (Real.log x) ^ ((r + 1) * C_K) * (C_box * x / (Real.log x) ^ (A + (((r + 1) * C_K : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hCardG (div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
        _ = C_box * x / (Real.log x) ^ A := by
            rw [Real.rpow_add hlogPos, Real.rpow_natCast]
            field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos ((r + 1) * C_K)).ne']
    calc
      _ ≤ C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A := add_le_add le_rfl hSumGood

      _ = (C_err + C_box) * x / (Real.log x) ^ A := by ring
  simp_rw [hSplitM]
  have hTriM : ∀ q₁ q₂ : ℕ,
      ‖∑ j ∈ Finset.range (r + 3),
        ∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
      ∑ j ∈ Finset.range (r + 3),
        ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ := fun _ _ => norm_sum_le _ _
  have hSwM :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j ∈ Finset.range (r + 3),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) =
      ∑ j ∈ Finset.range (r + 3),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ := by
    calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ Finset.range (r + 3), ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin r, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
                  ∑ m ∈ (dyadicIoc ((2 : ℝ) ^ j * M_base)).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                    apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ _j ∈ Finset.range (r + 3), ((C_err + C_box) * x / (Real.log x) ^ A) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriM q₁ q₂).trans_eq hSwM).trans
        (Finset.sum_le_sum fun j hj => hEachJ j hj)
    _ = ((r + 3 : ℕ) : ℝ) * (C_err + C_box) * x / (Real.log x) ^ A := by simp [mul_assoc, mul_div_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sieveAsymptotic_r1_of_engines
    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L_tgt U_tgt : ℕ) (P : Fin 1 → ℝ) (constraints : List (MonomialConstraint 1)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L_tgt → U_tgt ≤ ⌊2 * x⌋₊ →
        z1Param x ε ≤ P 0 → P 0 ≤ z2Param x ε →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin 1, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin 1, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin 1, p i) * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * (1 + 1)) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    sieveAsymptotic_separate_primes_m_le 1 W_max le_rfl (by omega) a hε hA
  let A_box : ℝ := A + (((1 + 1) * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_t, hCtPos, x_t, hxt_16, hT⟩ := h5SieveAsymptotic_sieveAsymptotic_tterm_r1_le (a := a) hε hAboxPos
  obtain ⟨C_v, hCvPos, x_v, hxv_16, hV⟩ := h5SieveAsymptotic_sieveAsymptotic_vterm_ge1_le ha hε hAboxPos
  obtain ⟨x_z, hxz⟩ := eventually_atTop.mp z0Param_eventually_le_rpow_17
  let X₀ : ℝ := max (max x_sep x_z) (max x_t x_v)
  let C_big : ℝ := ((1 + 3 : ℕ) : ℝ) * (C_err + (C_t + C_v))
  let C_small : ℝ := 32 * (2 : ℝ) ^ (1 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L_tgt U_tgt P constraints hx16 hReg hQlo hLtgt hUtgt hP0z1 hP0z2 hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hP0ge1 : 1 ≤ P 0 := (Real.one_le_rpow (by linarith only [hx16]) (by positivity)).trans hP0z1
  have hP0le19 : P 0 ≤ x ^ ((19 : ℝ) / 28 + 5 * ε₁) :=
    hP0z2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hxt : x_t ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
    have hxv : x_v ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxBig)
    have hxz0 : z0Param x ≤ z1Param x ε :=
      (hxz x ((le_max_right _ _).trans ((le_max_left _ _).trans hxBig))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
    obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
    have hY1ge1 : 1 ≤ y1Param x ε Q₁ Q₂ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
    have hRes := hSep x Q₁ Q₂ (C_t + C_v) L_tgt U_tgt P constraints hxSep hReg hLtgt hUtgt (fun i => by fin_cases i; exact hP0z1)
      (by simpa [Fin.prod_univ_one] using hP0le19) hWsum (by positivity)
      (fun M_in lo hi L U hMin1 hPMlo hPMhi hLoHi hLlt hUle => by
        have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
        let γ : ℕ → ℂ := fun p => if p.Prime then (1 : ℂ) else 0
        have hDivγ1 : DivisorBounded 1 γ := fun p hp => by
          have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
          dsimp [γ]; split_ifs <;> simp [hd1]
        have hDivγ2 : DivisorBounded 2 γ := fun p hp => by
          have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
          dsimp [γ]; split_ifs
          · rw [norm_one]; exact Real.one_le_rpow hd1 (by norm_num)
          · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hEqFin1 : ∀ q : ℕ,
            (∑ p ∈ Fintype.piFinset (fun i : Fin 1 => Finset.Icc (lo i) (hi i)),
              (if ∀ i : Fin 1, (p i).Prime then (1 : ℂ) else 0) *
                ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin 1, p i) * m)) =
            ∑ p ∈ Finset.Icc (lo 0) (hi 0),
              γ p * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q (p * m) := fun q => by
          let e : (Fin 1 → ℕ) ≃ ℕ :=
            { toFun := fun f => f 0, invFun := fun n _ => n,
              left_inv := fun f => by ext i; fin_cases i; rfl, right_inv := fun _ => rfl }
          refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
          · intro f hf; exact Fintype.mem_piFinset.mp hf 0
          · intro n hn; exact ⟨e.symm n, Fintype.mem_piFinset.mpr fun i => by fin_cases i; exact hn, rfl⟩
          · intro f _; simp [e, γ]
        have hTri : ∀ q : ℕ,
            ‖∑ p ∈ Fintype.piFinset (fun i : Fin 1 => Finset.Icc (lo i) (hi i)),
              (if ∀ i : Fin 1, (p i).Prime then (1 : ℂ) else 0) *
                ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin 1, p i) * m)‖ ≤
            ‖∑ p ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
              ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0‖ +
            ‖∑ p ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
              ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                  then γ p * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (p * (d * p' * n)) else 0‖ := fun q => by
          rw [hEqFin1 q]
          have hSub :
              (∑ p ∈ Finset.Icc (lo 0) (hi 0), γ p * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q (p * m)) =
              (∑ p ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                  if d * ℓ ∈ Finset.Icc L U then γ p * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (p * (d * ℓ)) else 0) -
              (∑ p ∈ Finset.Icc (lo 0) (hi 0), ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                  ∑ n ∈ Finset.Icc 1 U,
                    if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                    then γ p * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (p * (d * p' * n)) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [buchstab_sum_Icc_eq hxz0 hY1ge1 hL1 (fun m => apWeightC a q (p * m)), mul_sub]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring
          rw [hSub]; exact norm_sub_le _ _
        simp only [Fin.prod_univ_one] at hPMlo hPMhi
        have hPMlo64 : x / 64 ≤ P 0 * M_in := by linarith only [hPMlo, hxPos]
        have hPMhi4 : P 0 * M_in ≤ 4 * x := by linarith only [hPMhi, hxPos]
        have hBt := hT x Q₁ Q₂ (P 0) M_in (lo 0) (hi 0) L U γ hxt hReg hQlo hP0ge1 hP0z2 hMin1 hPMlo64 hPMhi4
          (hLoHi 0).1 (hLoHi 0).2 hLlt hUle hDivγ1
        have hBv := hV x Q₁ Q₂ (P 0) M_in (lo 0) (hi 0) L U γ hxv hReg hQlo hP0ge1
          (by linarith only [hP0le19, show (0 : ℝ) < x ^ ((19 : ℝ) / 28 + 5 * ε₁) by positivity])
          hMin1 hPMlo64 hPMhi4 (hLoHi 0).1 (hLoHi 0).2 hLlt hUle hDivγ2
        have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
          Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri (q₁ * q₂)
        simp only [Finset.sum_add_distrib] at hSum
        exact (hSum.trans (add_le_add hBt hBv)).trans_eq (by ring))
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hPprodLeX : (∏ i : Fin 1, P i) ≤ x := by
      rw [Fin.prod_univ_one]
      exact hP0le19.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
    have hSm := sieveAsymptotic_primes_small_x_le (a := a) (r := 1) (L_tgt := L_tgt) (U_tgt := U_tgt) (A := A) (X₀ := X₀) (z := z1Param x ε)
      (P := P) (constraints := constraints) hA hx16 hxLt hReg.1 hReg.2.1 hQleX (fun i => by fin_cases i; exact hP0ge1) hPprodLeX
    have hCsm : 32 * (2 : ℝ) ^ (1 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ max C_big C_small :=
      (show 32 * (2 : ℝ) ^ (1 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ C_small by dsimp [C_small]; linarith).trans (le_max_right _ _)
    exact hSm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsm hxPos.le) (Real.rpow_nonneg hlogPos.le A))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_r2_subbox_split
    {z₀ z₁ y : ℝ} (hz : z₀ ≤ z₁) (hy : 1 ≤ y) {P : Fin 2 → ℝ} {lo hi : Fin 2 → ℕ} {L U : ℕ}
    (hP1 : ∀ i : Fin 2, 1 ≤ P i) (hLoHi : ∀ i : Fin 2, ⌊P i⌋₊ < lo i ∧ hi i ≤ ⌊2 * P i⌋₊)
    (hL1 : 1 ≤ L) (w : ℕ → ℂ) :
    let γ : ℕ → ℂ := fun p => if p.Prime then (1 : ℂ) else 0
    let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) γ γ
    (∑ p ∈ Fintype.piFinset (fun i : Fin 2 => Finset.Icc (lo i) (hi i)),
      (if ∀ i : Fin 2, (p i).Prime then (1 : ℂ) else 0) *
        ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((∏ i : Fin 2, p i) * m)) =
    (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
        if d * ℓ ∈ Finset.Icc L U then γ p₀ * γ p₁ * (buchstabAlpha z₀ z₁ d : ℂ) * w (p₀ * p₁ * (d * ℓ)) else 0) -
    (∑ i ∈ Finset.range 2,
      ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
              then g01 u * (buchstabAlpha z₀ z₁ d : ℂ) * w (u * (d * p' * n)) else 0) := by
  intro γ g01
  have hFlat :
      (∑ p ∈ Fintype.piFinset (fun i : Fin 2 => Finset.Icc (lo i) (hi i)),
        (if ∀ i : Fin 2, (p i).Prime then (1 : ℂ) else 0) *
          ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((∏ i : Fin 2, p i) * m)) =
      ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        γ p₀ * γ p₁ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (p₀ * p₁ * m) := by
    let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
      { toFun := fun t => ![t.1, t.2], invFun := fun f => (f 0, f 1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun f => by ext i; fin_cases i <;> rfl }
    symm; rw [← Finset.sum_product']
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨h0, h1⟩ := Finset.mem_product.mp ht
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro f hf
      exact ⟨e.symm f, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hf 0, Fintype.mem_piFinset.mp hf 1⟩, e.apply_symm_apply f⟩
    · intro t _
      simp only [e, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, γ]
      by_cases hp0 : t.1.Prime <;> by_cases hp1 : t.2.Prime
      · have hall : ∀ i : Fin 2, (![t.1, t.2] i).Prime := fun i => by fin_cases i <;> assumption
        simp [hall, hp0, hp1]
      all_goals
        have hnot : ¬ ∀ i : Fin 2, (![t.1, t.2] i).Prime := fun h => by first | exact hp0 (h 0) | exact hp1 (h 1)
        simp [hnot, hp0, hp1]
  rw [hFlat]
  have hTV :
      (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        γ p₀ * γ p₁ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (p₀ * p₁ * m)) =
      (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if d * ℓ ∈ Finset.Icc L U then γ p₀ * γ p₁ * (buchstabAlpha z₀ z₁ d : ℂ) * w (p₀ * p₁ * (d * ℓ)) else 0) -
      (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
        γ p₀ * γ p₁ * (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
              then (buchstabAlpha z₀ z₁ d : ℂ) * w ((p₀ * p₁) * (d * p' * n)) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [buchstab_sum_Icc_eq hz hy hL1 (fun m => w (p₀ * p₁ * m)), mul_sub]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring
  rw [hTV]; congr 1
  have hMem01 : ∀ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∀ p₁ ∈ Finset.Icc (lo 1) (hi 1),
      p₀ * p₁ ∈ Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊ := fun p₀ hp₀ p₁ hp₁ => by
    have hp0Gt : P 0 < (p₀ : ℝ) := by
      have : (⌊P 0⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLoHi 0).1 (Finset.mem_Icc.mp hp₀).1)
      linarith [Nat.lt_floor_add_one (P 0)]
    have hp1Gt : P 1 < (p₁ : ℝ) := by
      have : (⌊P 1⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLoHi 1).1 (Finset.mem_Icc.mp hp₁).1)
      linarith [Nat.lt_floor_add_one (P 1)]
    have hp0Le : (p₀ : ℝ) ≤ 2 * P 0 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₀).2.trans (hLoHi 0).2)).trans (Nat.floor_le (by linarith only [hP1 0]))
    have hp1Le : (p₁ : ℝ) ≤ 2 * P 1 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans (hLoHi 1).2)).trans (Nat.floor_le (by linarith only [hP1 1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · exact_mod_cast (Nat.floor_le (by nlinarith only [hP1 0, hP1 1])).trans_lt
        (mul_lt_mul'' hp0Gt hp1Gt (by linarith only [hP1 0]) (by linarith only [hP1 1]))
    · push_cast; linarith only [mul_le_mul hp0Le hp1Le (Nat.cast_nonneg _) (by linarith only [hP1 0]),
        show (2 * P 0) * (2 * P 1) = (2 : ℝ) ^ 2 * (P 0 * P 1) by ring]
  have hC := sum_mul_eq_sum_restrictedConv (f₁ := γ) (f₂ := γ)
    (w := fun u => ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
      ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
          then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * (d * p' * n)) else 0) hMem01
  rw [hC, Ioc_pow2_eq_biUnion_dyadicIoc (by nlinarith only [hP1 0, hP1 1]) 2,
    Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by nlinarith only [hP1 0, hP1 1]) 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDom : dyadicIoc ((2 : ℝ) ^ i * (P 0 * P 1)) =
      Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊ := by
    ext u; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hDom]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sieveAsymptotic_r2_of_engines
    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L_tgt U_tgt : ℕ) (P : Fin 2 → ℝ) (constraints : List (MonomialConstraint 2)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L_tgt → U_tgt ≤ ⌊2 * x⌋₊ →
        z1Param x ε ≤ P 0 → P 0 ≤ z2Param x ε →
        z1Param x ε ≤ P 1 → P 1 ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin 2, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin 2, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin 2, p i) * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * (2 + 1)) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    sieveAsymptotic_separate_primes_m_le 2 W_max (by omega) (by omega) a hε hA
  let A_box : ℝ := A + (((2 + 1) * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_t, hCtPos, x_t, hxt_16, hT⟩ := sieveAsymptotic_tterm_ge2_le ha hε hAboxPos
  obtain ⟨C_v, hCvPos, x_v, hxv_16, hV⟩ := h5SieveAsymptotic_sieveAsymptotic_vterm_ge1_le ha hε hAboxPos
  obtain ⟨x_z, hxz⟩ := eventually_atTop.mp z0Param_eventually_le_rpow_17
  let X₀ : ℝ := max (max x_sep x_z) (max x_t x_v)
  let C_big : ℝ := ((2 + 3 : ℕ) : ℝ) * (C_err + (C_t + 2 * C_v))
  let C_small : ℝ := 32 * (2 : ℝ) ^ (2 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L_tgt U_tgt P constraints hx16 hReg hQlo hLtgt hUtgt hP0z1 hP0z2 hP1z1 hP1_14 hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hPz : ∀ i : Fin 2, z1Param x ε ≤ P i := fun i => by fin_cases i; exact hP0z1; exact hP1z1
  have hP17 : ∀ i : Fin 2, x ^ ((1 : ℝ) / 7) ≤ P i := fun i =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans (hPz i)
  have hP1 : ∀ i : Fin 2, 1 ≤ P i := fun i => (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans (hP17 i)
  have hP01le19 : P 0 * P 1 ≤ x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by
    calc P 0 * P 1 ≤ x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((1 : ℝ) / 4 + 2 * ε₁) :=
          mul_le_mul hP0z2 hP1_14 (by linarith only [hP1 1]) (by positivity)
      _ = x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hxt : x_t ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
    have hxv : x_v ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxBig)
    have hxz0 : z0Param x ≤ z1Param x ε :=
      (hxz x ((le_max_right _ _).trans ((le_max_left _ _).trans hxBig))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
    obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
    have hY1ge1 : 1 ≤ y1Param x ε Q₁ Q₂ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
    have hRes := hSep x Q₁ Q₂ (C_t + 2 * C_v) L_tgt U_tgt P constraints hxSep hReg hLtgt hUtgt hPz
      (by simpa [Fin.prod_univ_two] using hP01le19) hWsum (by positivity)
      (fun M_in lo hi L U hMin1 hPMlo hPMhi hLoHi hLlt hUle => by
        simp only [Fin.prod_univ_two] at hPMlo hPMhi
        have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
        let γ : ℕ → ℂ := fun p => if p.Prime then (1 : ℂ) else 0
        let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) γ γ
        have hDivγ0 : DivisorBounded 0 γ := fun _ _ => by dsimp [γ]; rw [Real.rpow_zero]; split_ifs <;> simp
        have hDivγ1 : DivisorBounded 1 γ := fun p hp => by
          have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
          dsimp [γ]; split_ifs <;> simp [hd1]
        have hDivG01 : DivisorBounded 2 g01 := fun u hu => by
          have h := divisorBounded_restrictedConv (I₁ := Finset.Icc (lo 0) (hi 0)) (I₂ := Finset.Icc (lo 1) (hi 1))
            le_rfl le_rfl (fun p hp => by have : 1 ≤ ⌊P 0⌋₊ := Nat.le_floor (hP1 0); have := (Finset.mem_Icc.mp hp).1; have := (hLoHi 0).1; omega)
            (fun p hp => by have : 1 ≤ ⌊P 1⌋₊ := Nat.le_floor (hP1 1); have := (Finset.mem_Icc.mp hp).1; have := (hLoHi 1).1; omega) hDivγ0 hDivγ0 u hu
          have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩
          exact h.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
        have hTri : ∀ q : ℕ,
            ‖∑ p ∈ Fintype.piFinset (fun i : Fin 2 => Finset.Icc (lo i) (hi i)),
              (if ∀ i : Fin 2, (p i).Prime then (1 : ℂ) else 0) *
                ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin 2, p i) * m)‖ ≤
            ‖∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
              ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                if d * ℓ ∈ Finset.Icc L U then γ p₀ * γ p₁ * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (p₀ * p₁ * (d * ℓ)) else 0‖ +
            ∑ i ∈ Finset.range 2,
              ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                  ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                    ∑ n ∈ Finset.Icc 1 U,
                      if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                      then g01 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (u * (d * p' * n)) else 0‖ := fun q => by
          rw [sieveAsymptotic_r2_subbox_split hxz0 hY1ge1 hP1 hLoHi hL1 (apWeightC a q)]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        have hBt := hT x Q₁ Q₂ (P 0) (P 1) M_in (lo 0) (hi 0) (lo 1) (hi 1) L U γ γ hxt hReg hQlo
          (hP1 0) (by linarith only [hP0z2, show (0 : ℝ) < z2Param x ε by dsimp [z2Param]; positivity])
          (hP17 1) hP1_14 hMin1 (by linarith only [hPMlo, hxPos]) (by linarith only [hPMhi, hxPos])
          (hLoHi 0).1 (hLoHi 0).2 (hLoHi 1).1 (hLoHi 1).2 hLlt hUle hDivγ1 hDivγ1
        have hBvI : ∀ i ∈ Finset.range 2,
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                  ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                    ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                      ∑ n ∈ Finset.Icc 1 U,
                        if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                        then g01 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖) ≤
            C_v * x / (Real.log x) ^ A_box := by
          intro i hiMem
          have hi2 : i < 2 := Finset.mem_range.mp hiMem
          let M_sc : ℝ := (2 : ℝ) ^ i * (P 0 * P 1)
          have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
          have h01ge1 : 1 ≤ P 0 * P 1 := one_le_mul_of_one_le_of_one_le (hP1 0) (hP1 1)
          have hMsc1 : 1 ≤ M_sc := one_le_mul_of_one_le_of_one_le h2iGe1 h01ge1
          have hMscHi : M_sc ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) :=
            (mul_le_mul h2iLe2 hP01le19 (by linarith only [h01ge1]) (by norm_num)).trans
              (by linarith only [show (0 : ℝ) < x ^ ((19 : ℝ) / 28 + 5 * ε₁) by positivity])
          have hMlo : x / 64 ≤ M_sc * M_in := by
            have h1 : P 0 * P 1 * M_in ≤ M_sc * M_in := by
              have h2 := mul_le_mul_of_nonneg_right h2iGe1 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * M_in) = M_sc * M_in by dsimp [M_sc]; ring]
            linarith only [hPMlo, h1, hxPos]
          have hMhi : M_sc * M_in ≤ 4 * x := by
            have h1 : M_sc * M_in ≤ 2 * (P 0 * P 1 * M_in) := by
              have h2 := mul_le_mul_of_nonneg_right h2iLe2 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * M_in) = M_sc * M_in by dsimp [M_sc]; ring]
            linarith only [hPMhi, h1, hxPos]
          exact hV x Q₁ Q₂ M_sc M_in (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L U g01 hxv hReg hQlo hMsc1 hMscHi hMin1 hMlo hMhi
            (Nat.lt_succ_self _) le_rfl hLlt hUle hDivG01
        have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
          Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri (q₁ * q₂)
        simp only [Finset.sum_add_distrib] at hSum
        have hSwV :
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range 2,
                  ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                    ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                      ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                        ∑ n ∈ Finset.Icc 1 U,
                          if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                          then g01 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖) =
            ∑ i ∈ Finset.range 2,
              ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                  ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                    ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                      ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                        ∑ n ∈ Finset.Icc 1 U,
                          if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                          then g01 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖ := by
          calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                    ∑ i ∈ Finset.range 2, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        have hBv :
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range 2,
                  ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                    ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                      ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                        ∑ n ∈ Finset.Icc 1 U,
                          if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                          then g01 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖) ≤
            (2 * C_v) * x / (Real.log x) ^ A_box := by
          rw [hSwV]; exact (Finset.sum_le_sum hBvI).trans_eq (by simp; ring)
        exact (hSum.trans (add_le_add hBt hBv)).trans_eq (by ring))
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hPprodLeX : (∏ i : Fin 2, P i) ≤ x := by
      rw [Fin.prod_univ_two]
      exact hP01le19.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
    have hSm := sieveAsymptotic_primes_small_x_le (a := a) (r := 2) (L_tgt := L_tgt) (U_tgt := U_tgt) (A := A) (X₀ := X₀) (z := z1Param x ε)
      (P := P) (constraints := constraints) hA hx16 hxLt hReg.1 hReg.2.1 hQleX hP1 hPprodLeX
    have hCsm : 32 * (2 : ℝ) ^ (2 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ max C_big C_small :=
      (show 32 * (2 : ℝ) ^ (2 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ C_small by dsimp [C_small]; linarith).trans (le_max_right _ _)
    exact hSm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsm hxPos.le) (Real.rpow_nonneg hlogPos.le A))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma sieveAsymptotic_r3_subbox_split
    {z₀ z₁ y : ℝ} (hz : z₀ ≤ z₁) (hy : 1 ≤ y) {P : Fin 3 → ℝ} {lo hi : Fin 3 → ℕ} {L U : ℕ}
    (hP1 : ∀ i : Fin 3, 1 ≤ P i) (hLoHi : ∀ i : Fin 3, ⌊P i⌋₊ < lo i ∧ hi i ≤ ⌊2 * P i⌋₊)
    (hL1 : 1 ≤ L) (w : ℕ → ℂ) :
    let γ : ℕ → ℂ := fun p => if p.Prime then (1 : ℂ) else 0
    let I01 := Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊
    let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) γ γ
    let g012 : ℕ → ℂ := restrictedConv I01 (Finset.Icc (lo 2) (hi 2)) g01 γ
    (∑ p ∈ Fintype.piFinset (fun i : Fin 3 => Finset.Icc (lo i) (hi i)),
      (if ∀ i : Fin 3, (p i).Prime then (1 : ℂ) else 0) *
        ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((∏ i : Fin 3, p i) * m)) =
    (∑ i ∈ Finset.range 2,
      ∑ v ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
        ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
          ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
            if d * ℓ ∈ Finset.Icc L U then g01 v * γ p₂ * (buchstabAlpha z₀ z₁ d : ℂ) * w (v * p₂ * (d * ℓ)) else 0) -
    (∑ i ∈ Finset.range 3,
      ∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1 * P 2)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1 * P 2))⌋₊,
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
              then g012 u * (buchstabAlpha z₀ z₁ d : ℂ) * w (u * (d * p' * n)) else 0) := by
  intro γ I01 g01 g012
  have h01ge1 : 1 ≤ P 0 * P 1 := one_le_mul_of_one_le_of_one_le (hP1 0) (hP1 1)
  have h012ge1 : 1 ≤ P 0 * P 1 * P 2 := one_le_mul_of_one_le_of_one_le h01ge1 (hP1 2)
  have hMem01 : ∀ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∀ p₁ ∈ Finset.Icc (lo 1) (hi 1), p₀ * p₁ ∈ I01 := fun p₀ hp₀ p₁ hp₁ => by
    have hp0Gt : P 0 < (p₀ : ℝ) := by
      have : (⌊P 0⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLoHi 0).1 (Finset.mem_Icc.mp hp₀).1)
      linarith [Nat.lt_floor_add_one (P 0)]
    have hp1Gt : P 1 < (p₁ : ℝ) := by
      have : (⌊P 1⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLoHi 1).1 (Finset.mem_Icc.mp hp₁).1)
      linarith [Nat.lt_floor_add_one (P 1)]
    have hp0Le : (p₀ : ℝ) ≤ 2 * P 0 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₀).2.trans (hLoHi 0).2)).trans (Nat.floor_le (by linarith only [hP1 0]))
    have hp1Le : (p₁ : ℝ) ≤ 2 * P 1 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans (hLoHi 1).2)).trans (Nat.floor_le (by linarith only [hP1 1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · exact_mod_cast (Nat.floor_le (by linarith only [h01ge1])).trans_lt
        (mul_lt_mul'' hp0Gt hp1Gt (by linarith only [hP1 0]) (by linarith only [hP1 1]))
    · push_cast; linarith only [mul_le_mul hp0Le hp1Le (Nat.cast_nonneg _) (by linarith only [hP1 0]),
        show (2 * P 0) * (2 * P 1) = (2 : ℝ) ^ 2 * (P 0 * P 1) by ring]
  have hMem012 : ∀ v ∈ I01, ∀ p₂ ∈ Finset.Icc (lo 2) (hi 2),
      v * p₂ ∈ Finset.Ioc ⌊P 0 * P 1 * P 2⌋₊ ⌊(2 : ℝ) ^ 3 * (P 0 * P 1 * P 2)⌋₊ := fun v hv p₂ hp₂ => by
    have hvGt : P 0 * P 1 < (v : ℝ) := by
      have : (⌊P 0 * P 1⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hv).1
      linarith [Nat.lt_floor_add_one (P 0 * P 1)]
    have hp2Gt : P 2 < (p₂ : ℝ) := by
      have : (⌊P 2⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (hLoHi 2).1 (Finset.mem_Icc.mp hp₂).1)
      linarith [Nat.lt_floor_add_one (P 2)]
    have hvLe : (v : ℝ) ≤ 4 * (P 0 * P 1) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hv).2).trans ((Nat.floor_le (by positivity)).trans_eq (by ring))
    have hp2Le : (p₂ : ℝ) ≤ 2 * P 2 := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans (hLoHi 2).2)).trans (Nat.floor_le (by linarith only [hP1 2]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · exact_mod_cast (Nat.floor_le (by linarith only [h012ge1])).trans_lt
        (mul_lt_mul'' hvGt hp2Gt (by linarith only [h01ge1]) (by linarith only [hP1 2]))
    · push_cast; linarith only [mul_le_mul hvLe hp2Le (Nat.cast_nonneg _) (by positivity),
        show (4 * (P 0 * P 1)) * (2 * P 2) = (2 : ℝ) ^ 3 * (P 0 * P 1 * P 2) by ring]
  have hFlat :
      (∑ p ∈ Fintype.piFinset (fun i : Fin 3 => Finset.Icc (lo i) (hi i)),
        (if ∀ i : Fin 3, (p i).Prime then (1 : ℂ) else 0) *
          ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((∏ i : Fin 3, p i) * m)) =
      ∑ v ∈ I01, ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
        g01 v * γ p₂ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (v * p₂ * m) := by
    have h1 :
        (∑ p ∈ Fintype.piFinset (fun i : Fin 3 => Finset.Icc (lo i) (hi i)),
          (if ∀ i : Fin 3, (p i).Prime then (1 : ℂ) else 0) *
            ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((∏ i : Fin 3, p i) * m)) =
        ∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
          γ p₀ * γ p₁ * ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
            γ p₂ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((p₀ * p₁) * p₂ * m) := by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun f => ((f 0, f 1), f 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun f => by ext i; fin_cases i <;> rfl }
      symm
      have hMul :
          (∑ p₀ ∈ Finset.Icc (lo 0) (hi 0), ∑ p₁ ∈ Finset.Icc (lo 1) (hi 1),
            γ p₀ * γ p₁ * ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
              γ p₂ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w ((p₀ * p₁) * p₂ * m)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            γ t.1.1 * γ t.1.2 * γ t.2 * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (t.1.1 * t.1.2 * t.2 * m) := by
        rw [Finset.sum_product, Finset.sum_product]
        refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hMul]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨h01, h2⟩ := Finset.mem_product.mp ht; obtain ⟨h0, h1⟩ := Finset.mem_product.mp h01
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      · intro f hf
        exact ⟨e.symm f, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hf 0, Fintype.mem_piFinset.mp hf 1⟩, Fintype.mem_piFinset.mp hf 2⟩, e.apply_symm_apply f⟩
      · intro t _
        simp only [e, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, γ]
        by_cases hAll : t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.Prime
        · obtain ⟨hp0, hp1, hp2⟩ := hAll
          have hall : ∀ i : Fin 3, (![t.1.1, t.1.2, t.2] i).Prime := fun i => by fin_cases i <;> assumption
          simp [hall, hp0, hp1, hp2]
        · have hnot : ¬ ∀ i : Fin 3, (![t.1.1, t.1.2, t.2] i).Prime := fun h => hAll ⟨h 0, h 1, h 2⟩
          simp only [hnot, ↓reduceIte, zero_mul]
          by_cases hp0 : t.1.1.Prime
          · by_cases hp1 : t.1.2.Prime
            · have hp2 : ¬ t.2.Prime := fun hp2 => hAll ⟨hp0, hp1, hp2⟩; simp [hp2]
            · simp [hp1]
          · simp [hp0]
    rw [h1]
    have hC := sum_mul_eq_sum_restrictedConv (f₁ := γ) (f₂ := γ)
      (w := fun v => ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2), γ p₂ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (v * p₂ * m)) hMem01
    rw [hC]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hFlat]
  have hTV :
      (∑ v ∈ I01, ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
        g01 v * γ p₂ * ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt z₁), w (v * p₂ * m)) =
      (∑ v ∈ I01, ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if d * ℓ ∈ Finset.Icc L U then g01 v * γ p₂ * (buchstabAlpha z₀ z₁ d : ℂ) * w (v * p₂ * (d * ℓ)) else 0) -
      (∑ v ∈ I01, ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
        g01 v * γ p₂ * (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
            ∑ n ∈ Finset.Icc 1 U,
              if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
              then (buchstabAlpha z₀ z₁ d : ℂ) * w ((v * p₂) * (d * p' * n)) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [buchstab_sum_Icc_eq hz hy hL1 (fun m => w (v * p₂ * m)), mul_sub]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring
  rw [hTV]; congr 1
  · dsimp only [I01]
    rw [Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [h01ge1]) 2,
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith only [h01ge1]) 2)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  · have hC := sum_mul_eq_sum_restrictedConv (f₁ := g01) (f₂ := γ)
      (w := fun u => ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ p' ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z₀ < (p' : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
            then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * (d * p' * n)) else 0) hMem012
    rw [hC, Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [h012ge1]) 3,
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith only [h012ge1]) 3)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hDom : dyadicIoc ((2 : ℝ) ^ i * (P 0 * P 1 * P 2)) =
        Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1 * P 2)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1 * P 2))⌋₊ := by
      ext u; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hDom]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sieveAsymptotic_r3_of_engines
    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L_tgt U_tgt : ℕ) (P : Fin 3 → ℝ) (constraints : List (MonomialConstraint 3)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L_tgt → U_tgt ≤ ⌊2 * x⌋₊ →
        (∀ i : Fin 3, z1Param x ε ≤ P i) →
        P 0 * P 1 ≤ z2Param x ε →
        P 2 ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i : Fin 3, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin 3, p i) * m ∈ Finset.Icc L_tgt U_tgt ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin 3, p i) * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * (3 + 1)) + 300⌉₊
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    sieveAsymptotic_separate_primes_m_le 3 W_max (by omega) le_rfl a hε hA
  let A_box : ℝ := A + (((3 + 1) * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_t, hCtPos, x_t, hxt_16, hT⟩ := sieveAsymptotic_tterm_ge2_le ha hε hAboxPos
  obtain ⟨C_v, hCvPos, x_v, hxv_16, hV⟩ := h5SieveAsymptotic_sieveAsymptotic_vterm_ge1_le ha hε hAboxPos
  obtain ⟨x_z, hxz⟩ := eventually_atTop.mp z0Param_eventually_le_rpow_17
  let X₀ : ℝ := max (max x_sep x_z) (max x_t x_v)
  let C_big : ℝ := ((3 + 3 : ℕ) : ℝ) * (C_err + (2 * C_t + 3 * C_v))
  let C_small : ℝ := 32 * (2 : ℝ) ^ (3 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L_tgt U_tgt P constraints hx16 hReg hQlo hLtgt hUtgt hPz hP01z2 hP2_14 hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hP17 : ∀ i : Fin 3, x ^ ((1 : ℝ) / 7) ≤ P i := fun i =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans (hPz i)
  have hP1 : ∀ i : Fin 3, 1 ≤ P i := fun i => (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans (hP17 i)
  have h01ge1 : 1 ≤ P 0 * P 1 := one_le_mul_of_one_le_of_one_le (hP1 0) (hP1 1)
  have h012ge1 : 1 ≤ P 0 * P 1 * P 2 := one_le_mul_of_one_le_of_one_le h01ge1 (hP1 2)
  have hP012le19 : P 0 * P 1 * P 2 ≤ x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by
    calc P 0 * P 1 * P 2 ≤ x ^ ((3 : ℝ) / 7 + 3 * ε₁) * x ^ ((1 : ℝ) / 4 + 2 * ε₁) :=
          mul_le_mul hP01z2 hP2_14 (by linarith only [hP1 2]) (by positivity)
      _ = x ^ ((19 : ℝ) / 28 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hxt : x_t ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
    have hxv : x_v ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxBig)
    have hxz0 : z0Param x ≤ z1Param x ε :=
      (hxz x ((le_max_right _ _).trans ((le_max_left _ _).trans hxBig))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
    obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
    have hY1ge1 : 1 ≤ y1Param x ε Q₁ Q₂ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
    have hRes := hSep x Q₁ Q₂ (2 * C_t + 3 * C_v) L_tgt U_tgt P constraints hxSep hReg hLtgt hUtgt hPz
      (by simpa [Fin.prod_univ_three] using hP012le19) hWsum (by positivity)
      (fun M_in lo hi L U hMin1 hPMlo hPMhi hLoHi hLlt hUle => by
        simp only [Fin.prod_univ_three] at hPMlo hPMhi
        have hL1 : 1 ≤ L := by have : 1 ≤ ⌊M_in⌋₊ := Nat.le_floor hMin1; omega
        let γ : ℕ → ℂ := fun p => if p.Prime then (1 : ℂ) else 0
        let I01 := Finset.Ioc ⌊P 0 * P 1⌋₊ ⌊(2 : ℝ) ^ 2 * (P 0 * P 1)⌋₊
        let g01 : ℕ → ℂ := restrictedConv (Finset.Icc (lo 0) (hi 0)) (Finset.Icc (lo 1) (hi 1)) γ γ
        let g012 : ℕ → ℂ := restrictedConv I01 (Finset.Icc (lo 2) (hi 2)) g01 γ
        have hDivγ0 : DivisorBounded 0 γ := fun _ _ => by dsimp [γ]; rw [Real.rpow_zero]; split_ifs <;> simp
        have hDivγ1 : DivisorBounded 1 γ := fun p hp => by
          have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
          dsimp [γ]; split_ifs <;> simp [hd1]
        have hDivG01 : DivisorBounded 1 g01 := by
          have h := divisorBounded_restrictedConv (I₁ := Finset.Icc (lo 0) (hi 0)) (I₂ := Finset.Icc (lo 1) (hi 1))
            le_rfl le_rfl (fun p hp => by have : 1 ≤ ⌊P 0⌋₊ := Nat.le_floor (hP1 0); have := (Finset.mem_Icc.mp hp).1; have := (hLoHi 0).1; omega)
            (fun p hp => by have : 1 ≤ ⌊P 1⌋₊ := Nat.le_floor (hP1 1); have := (Finset.mem_Icc.mp hp).1; have := (hLoHi 1).1; omega) hDivγ0 hDivγ0
          simpa only [zero_add] using h
        have hDivG012 : DivisorBounded 2 g012 := by
          have h := divisorBounded_restrictedConv (I₁ := I01) (I₂ := Finset.Icc (lo 2) (hi 2))
            (by norm_num : (0 : ℝ) ≤ 1) le_rfl
            (fun v hv => by have : 1 ≤ ⌊P 0 * P 1⌋₊ := Nat.le_floor h01ge1; have := (Finset.mem_Ioc.mp hv).1; omega)
            (fun p hp => by have : 1 ≤ ⌊P 2⌋₊ := Nat.le_floor (hP1 2); have := (Finset.mem_Icc.mp hp).1; have := (hLoHi 2).1; omega)
            hDivG01 hDivγ0
          simpa only [show (1 : ℝ) + 0 + 1 = 2 by norm_num] using h
        have hTri : ∀ q : ℕ,
            ‖∑ p ∈ Fintype.piFinset (fun i : Fin 3 => Finset.Icc (lo i) (hi i)),
              (if ∀ i : Fin 3, (p i).Prime then (1 : ℂ) else 0) *
                ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q ((∏ i : Fin 3, p i) * m)‖ ≤
            (∑ i ∈ Finset.range 2,
              ‖∑ v ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
                  ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                    if d * ℓ ∈ Finset.Icc L U then g01 v * γ p₂ * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (v * p₂ * (d * ℓ)) else 0‖) +
            (∑ i ∈ Finset.range 3,
              ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1 * P 2)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1 * P 2))⌋₊,
                ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                  ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                    ∑ n ∈ Finset.Icc 1 U,
                      if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                      then g012 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a q (u * (d * p' * n)) else 0‖) := fun q => by
          rw [sieveAsymptotic_r3_subbox_split hxz0 hY1ge1 hP1 hLoHi hL1 (apWeightC a q)]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
        have hBtI : ∀ i ∈ Finset.range 2,
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ v ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                  ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
                    ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                      if d * ℓ ∈ Finset.Icc L U then g01 v * γ p₂ * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (v * p₂ * (d * ℓ)) else 0‖) ≤
            C_t * x / (Real.log x) ^ A_box := by
          intro i hiMem
          have hi2 : i < 2 := Finset.mem_range.mp hiMem
          let V_sc : ℝ := (2 : ℝ) ^ i * (P 0 * P 1)
          have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
          have hVsc1 : 1 ≤ V_sc := one_le_mul_of_one_le_of_one_le h2iGe1 h01ge1
          have hVscHi : V_sc ≤ 2 * z2Param x ε := mul_le_mul h2iLe2 hP01z2 (by linarith only [h01ge1]) (by norm_num)
          have hVlo : x / 64 ≤ V_sc * P 2 * M_in := by
            have h1 : P 0 * P 1 * P 2 * M_in ≤ V_sc * P 2 * M_in := by
              have h2 := mul_le_mul_of_nonneg_right h2iGe1 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * P 2 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * P 2 * M_in) = V_sc * P 2 * M_in by dsimp [V_sc]; ring]
            linarith only [hPMlo, h1, hxPos]
          have hVhi : V_sc * P 2 * M_in ≤ 4 * x := by
            have h1 : V_sc * P 2 * M_in ≤ 2 * (P 0 * P 1 * P 2 * M_in) := by
              have h2 := mul_le_mul_of_nonneg_right h2iLe2 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * P 2 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * P 2 * M_in) = V_sc * P 2 * M_in by dsimp [V_sc]; ring]
            linarith only [hPMhi, h1, hxPos]
          exact hT x Q₁ Q₂ V_sc (P 2) M_in (⌊V_sc⌋₊ + 1) ⌊2 * V_sc⌋₊ (lo 2) (hi 2) L U g01 γ hxt hReg hQlo
            hVsc1 hVscHi (hP17 2) hP2_14 hMin1 hVlo hVhi (Nat.lt_succ_self _) le_rfl (hLoHi 2).1 (hLoHi 2).2 hLlt hUle hDivG01 hDivγ1
        have hBvI : ∀ i ∈ Finset.range 3,
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1 * P 2)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1 * P 2))⌋₊,
                  ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                    ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                      ∑ n ∈ Finset.Icc 1 U,
                        if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                        then g012 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖) ≤
            C_v * x / (Real.log x) ^ A_box := by
          intro i hiMem
          have hi3 : i < 3 := Finset.mem_range.mp hiMem
          let M_sc : ℝ := (2 : ℝ) ^ i * (P 0 * P 1 * P 2)
          have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          have h2iLe4 : (2 : ℝ) ^ i ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ 2 by omega)).trans_eq (by norm_num)
          have hMsc1 : 1 ≤ M_sc := one_le_mul_of_one_le_of_one_le h2iGe1 h012ge1
          have hMscHi : M_sc ≤ 4 * x ^ ((19 : ℝ) / 28 + 5 * ε₁) :=
            mul_le_mul h2iLe4 hP012le19 (by linarith only [h012ge1]) (by norm_num)
          have hMlo : x / 64 ≤ M_sc * M_in := by
            have h1 : P 0 * P 1 * P 2 * M_in ≤ M_sc * M_in := by
              have h2 := mul_le_mul_of_nonneg_right h2iGe1 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * P 2 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * P 2 * M_in) = M_sc * M_in by dsimp [M_sc]; ring]
            linarith only [hPMlo, h1, hxPos]
          have hMhi : M_sc * M_in ≤ 4 * x := by
            have h1 : M_sc * M_in ≤ 4 * (P 0 * P 1 * P 2 * M_in) := by
              have h2 := mul_le_mul_of_nonneg_right h2iLe4 (by linarith only [hPMlo, hxPos] : 0 ≤ P 0 * P 1 * P 2 * M_in)
              linarith only [h2, show (2 : ℝ) ^ i * (P 0 * P 1 * P 2 * M_in) = M_sc * M_in by dsimp [M_sc]; ring]
            linarith only [hPMhi, h1, hxPos]
          exact hV x Q₁ Q₂ M_sc M_in (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L U g012 hxv hReg hQlo hMsc1 hMscHi hMin1 hMlo hMhi
            (Nat.lt_succ_self _) le_rfl hLlt hUle hDivG012
        have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
          Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri (q₁ * q₂)
        simp only [Finset.sum_add_distrib] at hSum
        have hSwap1 : ∀ {m : ℕ} (F : ℕ → ℕ → ℕ → ℝ),
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range m, F q₁ q₂ i) =
            ∑ i ∈ Finset.range m,
              ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), F q₁ q₂ i := fun F => by
          calc _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                    ∑ i ∈ Finset.range _, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), F q₁ q₂ i :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        have hBt :
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range 2,
                  ‖∑ v ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1))⌋₊,
                    ∑ p₂ ∈ Finset.Icc (lo 2) (hi 2),
                      ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊, ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt (z0Param x)),
                        if d * ℓ ∈ Finset.Icc L U then g01 v * γ p₂ * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (v * p₂ * (d * ℓ)) else 0‖) ≤
            (2 * C_t) * x / (Real.log x) ^ A_box := by
          rw [hSwap1]; exact (Finset.sum_le_sum hBtI).trans_eq (by simp; ring)
        have hBv :
            (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ∑ i ∈ Finset.range 3,
                  ‖∑ u ∈ Finset.Icc (⌊(2 : ℝ) ^ i * (P 0 * P 1 * P 2)⌋₊ + 1) ⌊2 * ((2 : ℝ) ^ i * (P 0 * P 1 * P 2))⌋₊,
                    ∑ d ∈ Finset.Icc 1 ⌊y1Param x ε Q₁ Q₂⌋₊,
                      ∑ p' ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p' : ℕ => p'.Prime ∧ z0Param x < (p' : ℝ)),
                        ∑ n ∈ Finset.Icc 1 U,
                          if y1Param x ε Q₁ Q₂ < (d : ℝ) * (p' : ℝ) ∧ IsRoughGt (p' : ℝ) d ∧ RoughWindows.IsRoughGe (p' : ℝ) n ∧ d * p' * n ∈ Finset.Icc L U
                          then g012 u * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (u * (d * p' * n)) else 0‖) ≤
            (3 * C_v) * x / (Real.log x) ^ A_box := by
          rw [hSwap1]; exact (Finset.sum_le_sum hBvI).trans_eq (by simp; ring)
        exact (hSum.trans (add_le_add hBt hBv)).trans_eq (by ring))
    exact hRes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hPprodLeX : (∏ i : Fin 3, P i) ≤ x := by
      rw [Fin.prod_univ_three]
      exact hP012le19.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans_eq (Real.rpow_one x))
    have hSm := sieveAsymptotic_primes_small_x_le (a := a) (r := 3) (L_tgt := L_tgt) (U_tgt := U_tgt) (A := A) (X₀ := X₀) (z := z1Param x ε)
      (P := P) (constraints := constraints) hA hx16 hxLt hReg.1 hReg.2.1 hQleX hP1 hPprodLeX
    have hCsm : 32 * (2 : ℝ) ^ (3 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ max C_big C_small :=
      (show 32 * (2 : ℝ) ^ (3 : ℕ) * X₀ ^ 3 * (Real.log X₀) ^ A ≤ C_small by dsimp [C_small]; linarith).trans (le_max_right _ _)
    exact hSm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsm hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end MaynardReduction.Sieve
