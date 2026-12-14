import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepBuchstab
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSift

/- Brun Type I discrepancy on a rough interval.
Finite support, divisor and AP arguments adapted from Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a, PrepLemmas2 and
BrunTypeI, Apache-2.0. The signed truncation tail here uses a direct
exponential tilt of the powerset and the finite prime budget from
TripleSift. No analytic hypothesis on primes in progressions is needed. -/

namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleDivisor TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

/- Pay exp 4 per selected prime, then remove the degree cutoff.
The factor recovered at degree r + 1 covers both the Euler product
and the full square of the log-log scale. -/
set_option maxHeartbeats 500000 in
theorem brun_rankin_tail {P : Finset ℕ} {f : ℕ → ℝ} {r : ℕ} {L : ℝ}
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hr : L ^ 2 / 3 ≤ (r : ℝ) + 1)
    (hc : Real.exp 4 * (∑ p ∈ P, f p) ≤ L ^ 2 / 3) :
    |∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r),
      (-1 : ℝ) ^ E.card * ∏ p ∈ E, f p| ≤ Real.exp (-(L ^ 2)) := by
  let g (p : ℕ) := Real.exp 4 * f p
  let w := Real.exp (-(((r : ℝ) + 1) * 4))
  let T := P.powerset.filter (fun E => ¬ E.card ≤ r)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hg : ∀ p ∈ P, 0 ≤ g p := fun p hp => mul_nonneg (Real.exp_pos _).le (hf p hp)
  have he : ∀ E ∈ T, |(-1 : ℝ) ^ E.card * ∏ p ∈ E, f p| ≤ w * ∏ p ∈ E, g p := by
    intro E hE
    obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hE
    have hsize : (r : ℝ) + 1 ≤ (E.card : ℝ) := by
      exact_mod_cast (show r + 1 ≤ E.card by omega)
    have hbudget : 1 ≤ w * Real.exp ((E.card : ℝ) * 4) := by
      dsimp only [w]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [hsize]
    have hpos : 0 ≤ ∏ p ∈ E, f p :=
      Finset.prod_nonneg fun p hp => hf p (Finset.mem_powerset.mp hsub hp)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]
    calc
      _ = 1 * ∏ p ∈ E, f p := (one_mul _).symm
      _ ≤ (w * Real.exp ((E.card : ℝ) * 4)) * ∏ p ∈ E, f p :=
        mul_le_mul_of_nonneg_right hbudget hpos
      _ = w * ∏ p ∈ E, g p := by
        dsimp only [g]
        rw [Real.exp_nat_mul, mul_assoc, Finset.prod_mul_distrib, Finset.prod_const]
  have hfull : (∑ E ∈ P.powerset, ∏ p ∈ E, g p) ≤ Real.exp (∑ p ∈ P, g p) := by
    rw [← Finset.prod_one_add, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hg p hp)) ?_
    intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ ∑ E ∈ T, |(-1 : ℝ) ^ E.card * ∏ p ∈ E, f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ E ∈ T, w * ∏ p ∈ E, g p := Finset.sum_le_sum he
    _ = w * ∑ E ∈ T, ∏ p ∈ E, g p := (Finset.mul_sum _ _ _).symm
    _ ≤ w * ∑ E ∈ P.powerset, ∏ p ∈ E, g p := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) ?_) hw
      exact fun E hE _ => Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.mp hE hp)
    _ ≤ w * Real.exp (∑ p ∈ P, g p) := mul_le_mul_of_nonneg_left hfull hw
    _ ≤ Real.exp (-(L ^ 2)) := by
      dsimp only [w, g]
      rw [← Real.exp_add, ← Finset.mul_sum, Real.exp_le_exp]
      linarith only [hr, hc]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem brun_fundamental_lemma_main_error (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x z : ℝ), x₀ ≤ x → 2 ≤ z → z ≤ z0Param x →
        let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
        ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
          (∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          ∀ (ω : ℕ → ℝ), (ω 1 = 1) →
            (∀ a b : ℕ, Nat.Coprime a b → ω (a * b) = ω a * ω b) →
            (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ κ) →
            |(∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) -
              ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))| ≤
              C * (Real.log x) ^ (-Real.log (Real.log x)) := by
  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let hBoundConst : ℝ := 36 * Real.exp 4 * κ
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((hLLTend.eventually_ge_atTop (max 20 hBoundConst)).and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max 100 x₀, by linarith [le_max_left (100 : ℝ) x₀], 1, by norm_num, ?_⟩
  intro x z hx hz2 hzz0 m r hr
  obtain ⟨hLLbig, hx100⟩ := hx₀ x ((le_max_right 100 x₀).trans hx)
  have hxPos : 0 < x := by linarith
  have hLL20 : 20 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hLLbig
  have hLLpos : 0 < Real.log (Real.log x) := by linarith
  have hLogXpos : 0 < Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have h2 := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log (Real.log_pos (by linarith))] at h2
    linarith [Real.exp_pos 1]
  have hLogXge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have h2 := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log hLogXpos] at h2
    linarith [Real.add_one_le_exp (1 : ℝ)]

  have hrLe : (r : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
    have hmLe : (m : ℝ) ≤ (Real.log (Real.log x)) ^ 2 / 4 := Nat.floor_le (by positivity)
    rcases hr with rfl | rfl <;> push_cast <;> nlinarith [hmLe, hLL20]
  have hSupp : ∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x := by
    intro d hd
    dsimp [brunWeight] at hd
    have hcond : Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ r := by
      by_contra hno
      rw [ite_eq_right (fun h => absurd h hno)] at hd
      exact hd rfl
    obtain ⟨hsq, hall, hcard⟩ := hcond
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
    refine ⟨hd1, ?_⟩
    have hdProd : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have hdLeZr : (d : ℝ) ≤ z ^ r := by
      calc
        (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := hdProd
        _ ≤ ∏ _p ∈ d.primeFactors, z := by
          have hStep : ∀ s : Finset ℕ, (∀ p ∈ s, (p : ℝ) ≤ z) → (∏ p ∈ s, (p : ℝ)) ≤ ∏ _p ∈ s, z := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.prod_insert hat]
              exact mul_le_mul (hs a (Finset.mem_insert_self _ _))
                (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
          exact hStep d.primeFactors hall
        _ = z ^ d.primeFactors.card := by simp
        _ ≤ z ^ r := pow_le_pow_right₀ (by linarith) hcard
    calc
      (d : ℝ) ≤ z ^ r := hdLeZr
      _ ≤ (z0Param x) ^ r := pow_le_pow_left₀ (by linarith) hzz0 r
      _ = x ^ ((r : ℝ) / (Real.log (Real.log x)) ^ 3) := by
        dsimp [z0Param]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
        congr 1; ring
      _ ≤ y0Param x := by
        dsimp [y0Param]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [div_le_div_iff₀ (by positivity) hLLpos]
        have hEq : (Real.log (Real.log x)) ^ 3 = (Real.log (Real.log x)) ^ 2 * Real.log (Real.log x) := by ring
        rw [hEq]; nlinarith [hrLe, hLLpos]
  refine ⟨hSupp, ?_⟩

  intro ω hω1 hωMul hωBd
  let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  have hProdExp : (∏ p ∈ P, (1 - ω p / (p : ℝ))) =
      ∑ E ∈ P.powerset, (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
    have h1 : ∀ p ∈ P, (1 - ω p / (p : ℝ)) = 1 + (-(ω p / (p : ℝ))) := fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hNegProd : (∏ p ∈ E, (-(ω p / (p : ℝ)))) = (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
      calc
        (∏ p ∈ E, (-(ω p / (p : ℝ)))) = ∏ p ∈ E, ((-1 : ℝ) * (ω p / (p : ℝ))) :=
          Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _p ∈ E, (-1 : ℝ)) * ∏ p ∈ E, (ω p / (p : ℝ)) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by simp
    exact hNegProd

  have hωProd : ∀ E ⊆ P, ω (∏ p ∈ E, p) / ((∏ p ∈ E, p : ℕ) : ℝ) = ∏ p ∈ E, (ω p / (p : ℝ)) := by
    intro E hEP
    induction E using Finset.induction_on with
    | empty => simp [hω1]
    | insert q t hqt ih =>
      rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
      have hqPr := (Finset.mem_filter.mp (hEP (Finset.mem_insert_self _ _))).2
      have htSub : t ⊆ P := (Finset.subset_insert q t).trans hEP
      have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hqPr (Finset.mem_filter.mp (htSub hp)).2).mpr (fun h => hqt (h ▸ hp))
      rw [hωMul q _ hcop, Nat.cast_mul, mul_div_mul_comm, ih htSub]
  have hBrunEq : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) =
      ∑ E ∈ P.powerset.filter (fun E => E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
    let Dsupp := (Finset.Icc 1 ⌊y0Param x⌋₊).filter (fun d : ℕ =>
      Squarefree d ∧ d.primeFactors.card ≤ r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z)
    have hSubEq : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) =
        ∑ d ∈ Dsupp, (-1 : ℝ) ^ d.primeFactors.card * (ω d / (d : ℝ)) := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun d : ℕ => Squarefree d ∧ d.primeFactors.card ≤ r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z)
        (Finset.Icc 1 ⌊y0Param x⌋₊))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdI, hsq, hcard, hall⟩ := Finset.mem_filter.mp hd
        have hmob : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
          have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
          have hnd := (Nat.squarefree_iff_nodup_primeFactorsList (Squarefree.ne_zero hsq)).mp hsq
          have hc : d.primeFactorsList.length = d.primeFactors.card := by
            rw [← List.toFinset_card_of_nodup hnd, Nat.toFinset_factors]
          rw [h1, ArithmeticFunction.cardFactors_apply, hc]; push_cast; rfl
        dsimp [brunWeight]; split_ifs with h'
        · rw [hmob]
        · exact absurd ⟨hsq, hall, hcard⟩ h'
      · intro d hd hnot
        dsimp [brunWeight]; split_ifs with h'
        · exact absurd (Finset.mem_filter.mpr ⟨hd, h'.1, h'.2.2, h'.2.1⟩) hnot
        · simp
    rw [hSubEq]
    symm
    have hProdSq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt]
        have hqPr := hs q (Finset.mem_insert_self _ _)
        have htPr : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
        exact (Nat.squarefree_mul hcop).mpr ⟨hqPr.squarefree, ih htPr⟩
    refine Finset.sum_bij (fun E _ => ∏ p ∈ E, p) ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hEP, hcard⟩ := Finset.mem_filter.mp hE
      have hSubP : E ⊆ P := Finset.mem_powerset.mp hEP
      have hPr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hSubP hp)).2
      have hpf : (∏ p ∈ E, p).primeFactors = E := Nat.primeFactors_prod hPr
      have hsq : Squarefree (∏ p ∈ E, p) := hProdSq E hPr
      have hAllZ : ∀ p ∈ (∏ p ∈ E, p).primeFactors, (p : ℝ) ≤ z := by
        intro p hp; rw [hpf] at hp
        exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSubP hp)).1).2).trans (Nat.floor_le (by linarith))
      have hd1 : 1 ≤ ∏ p ∈ E, p := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
      have hnz : brunWeight z r (∏ p ∈ E, p) ≠ 0 := by
        dsimp [brunWeight]; split_ifs with h'
        · have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
          rw [h1]; push_cast; exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
        · exact absurd ⟨hsq, hAllZ, by rwa [hpf]⟩ h'
      have hLeY0 : ∏ p ∈ E, p ≤ ⌊y0Param x⌋₊ := Nat.le_floor (hSupp _ hnz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hLeY0⟩, hsq, by rwa [hpf], hAllZ⟩
    · intro E₁ h1 E₂ h2 heq
      have hPr1 : ∀ p ∈ E₁, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hp)).2
      have hPr2 : ∀ p ∈ E₂, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hp)).2
      have hpf1 := Nat.primeFactors_prod hPr1
      have hpf2 := Nat.primeFactors_prod hPr2
      rw [← hpf1, ← hpf2, heq]
    · intro d hd
      obtain ⟨_, hsq, hcard, hall⟩ := Finset.mem_filter.mp hd
      refine ⟨d.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩,
        Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor (hall p hp)⟩, hpr⟩
    · intro E hE
      have hSubP : E ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hPr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hSubP hp)).2
      rw [Nat.primeFactors_prod hPr, hωProd E hSubP]

  rw [hBrunEq, hProdExp]
  have hDiff : (∑ E ∈ P.powerset.filter (fun E => E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) -
      (∑ E ∈ P.powerset, (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) =
      -(∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) := by
    have hSplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun E => E.card ≤ r)
      (fun E => (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)))
    linarith
  rw [hDiff, abs_neg]

  have hfNn : ∀ p ∈ P, 0 ≤ ω p / (p : ℝ) := fun p hp =>
    div_nonneg (hωBd p (Finset.mem_filter.mp hp).2).1 (Nat.cast_nonneg _)
  let S_ω : ℝ := ∑ p ∈ P, ω p / (p : ℝ)
  have hSωLe : S_ω ≤ κ * (12 * Real.log (Real.log x)) := by
    have h1 : S_ω ≤ κ * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      dsimp [S_ω]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hle := (hωBd p (Finset.mem_filter.mp hp).2).2
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    have hM2 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ 12 * Real.log (Real.log x) := by
      refine prime_sum_budget hLogXge2 (by linarith only [hLL20]) P ?_
      intro p hp
      have hz0_le : z0Param x ≤ x := by
        unfold z0Param
        have h1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 :=
          (div_le_one (pow_pos hLLpos 3)).mpr (one_le_pow₀ (by linarith only [hLL20]))
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) h1).trans_eq
          (Real.rpow_one x)
      obtain ⟨hpz, hpPr⟩ := Finset.mem_filter.mp hp
      exact ⟨hpPr, (Nat.cast_le.mpr (Finset.mem_Icc.mp hpz).2).trans
        ((Nat.floor_le (by linarith only [hz2] : 0 ≤ z)).trans (hzz0.trans hz0_le))⟩
    exact h1.trans (mul_le_mul_of_nonneg_left hM2 (by linarith only [hκ]))
  have hrLo : (Real.log (Real.log x)) ^ 2 / 3 ≤ (r + 1 : ℝ) := by
    have hmGt : (Real.log (Real.log x)) ^ 2 / 4 - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (Real.log x)) ^ 2 / 4)]
    rcases hr with rfl | rfl <;> push_cast <;> nlinarith [hmGt, hLL20]
  have hcost : Real.exp 4 * S_ω ≤ (Real.log (Real.log x)) ^ 2 / 3 := by
    have hκ' : 36 * Real.exp 4 * κ ≤ Real.log (Real.log x) :=
      (le_max_right _ _).trans hLLbig
    refine (mul_le_mul_of_nonneg_left hSωLe (Real.exp_pos 4).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hκ' hLLpos.le]
  have htail := brun_rankin_tail (f := fun p => ω p / (p : ℝ)) hfNn hrLo hcost
  refine htail.trans_eq ?_
  rw [Real.rpow_def_of_pos hLogXpos, one_mul]
  congr 1
  ring

lemma abs_card_ap_Icc_sub_le (L₁ L₂ m : ℕ) (b : ℤ) (hm : 1 ≤ m) :
    |(((Finset.Icc L₁ L₂).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
      ((Finset.Icc L₁ L₂).card : ℝ) / (m : ℝ)| ≤ 1 := by
  by_cases hLU : L₁ ≤ L₂
  · have hCard : (Finset.Icc L₁ L₂).card = L₂ + 1 - L₁ := Nat.card_Icc L₁ L₂

    let len := L₂ + 1 - L₁
    let S := (Finset.range len).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))
    have hBij : ((Finset.Icc L₁ L₂).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - b))).card = S.card := by
      refine Finset.card_bij (fun n _ => n - L₁) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [Nat.add_sub_of_le h1]
      · intro n₁ h1 n₂ h2 heq
        have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      · intro k hk
        obtain ⟨hkR, hdvd⟩ := Finset.mem_filter.mp hk
        have hlt := Finset.mem_range.mp hkR
        refine ⟨L₁ + k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩, by omega⟩
    rw [hBij, hCard]

    let q := len / m
    let r := len % m
    have hlenEq : len = q * m + r := (Nat.div_add_mod' len m).symm
    have hrLt : r < m := Nat.mod_lt len (by omega)

    have hBlockOne : ∀ a : ℕ, ((Finset.Ico a (a + m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card = 1 := by
      intro a
      let rem : ℤ := (b - ((L₁ + a : ℕ) : ℤ)) % (m : ℤ)
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hmZ.ne'
      have hremLt : rem < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      let k₀ : ℕ := a + rem.toNat
      have hk0Mem : k₀ ∈ (Finset.Ico a (a + m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hEq : (((L₁ + k₀ : ℕ) : ℤ) - b) = rem - (b - ((L₁ + a : ℕ) : ℤ)) := by
          have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
          dsimp [k₀]; rw [this]; ring
        rw [hEq]
        refine ⟨-((b - ((L₁ + a : ℕ) : ℤ)) / (m : ℤ)), ?_⟩
        have hdm := Int.emod_add_mul_ediv (b - ((L₁ + a : ℕ) : ℤ)) (m : ℤ)
        dsimp [rem]; push_cast at hdm ⊢; linarith
      refine Finset.card_eq_one.mpr ⟨k₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hk0Mem, ?_⟩⟩
      intro k hk
      obtain ⟨hkI, hdvd1⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk0I, hdvd2⟩ := Finset.mem_filter.mp hk0Mem
      have hdiff : (m : ℤ) ∣ ((k : ℤ) - (k₀ : ℤ)) := by
        have hsub := dvd_sub hdvd1 hdvd2
        convert hsub using 1; push_cast; ring
      obtain ⟨t, ht⟩ := hdiff
      obtain ⟨ha1, hb1⟩ := Finset.mem_Ico.mp hkI
      obtain ⟨ha2, hb2⟩ := Finset.mem_Ico.mp hk0I
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
          omega
        · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
          omega
      rw [ht0, mul_zero] at ht
      omega

    have hFull : ∀ t : ℕ, ((Finset.range (t * m)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card = t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hU : Finset.range ((t + 1) * m) = Finset.range (t * m) ∪ Finset.Ico (t * m) (t * m + m) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; ring_nf; omega
        have hD : Disjoint (Finset.range (t * m)) (Finset.Ico (t * m) (t * m + m)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
        rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hBlockOne]
    have hRemLe1 : ((Finset.Ico (q * m) (q * m + r)).filter (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card ≤ 1 := by
      have hSub : Finset.Ico (q * m) (q * m + r) ⊆ Finset.Ico (q * m) (q * m + m) :=
        Finset.Ico_subset_Ico_right (by omega)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans_eq (hBlockOne (q * m))
    have hSplitS : S.card = q + ((Finset.Ico (q * m) (q * m + r)).filter
        (fun k : ℕ => (m : ℤ) ∣ (((L₁ + k : ℕ) : ℤ) - b))).card := by
      have hU : Finset.range len = Finset.range (q * m) ∪ Finset.Ico (q * m) (q * m + r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) (q * m + r)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      dsimp only [S]
      rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hFull q]
    have hLo : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : q ≤ S.card)
    have hHi : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : S.card ≤ q + 1)
    have hLenDiv : (q : ℝ) ≤ (len : ℝ) / (m : ℝ) ∧ (len : ℝ) / (m : ℝ) ≤ (q : ℝ) + 1 := by
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hlenR : (len : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hlenEq
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hrM : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrLt.le
      rw [hlenR, add_div, mul_div_cancel_right₀ _ hmPos.ne']
      constructor
      · have : 0 ≤ (r : ℝ) / (m : ℝ) := div_nonneg hr0 hmPos.le; linarith
      · have : (r : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hrM hmPos.le; linarith
    rw [abs_le]
    constructor <;> linarith
  · have hEmpty : Finset.Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hLU
    rw [hEmpty]; simp

lemma abs_card_dvd_coprime_Icc_sub_le (L₁ L₂ d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hcop : Nat.Coprime d q) :
    |(((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) -
      ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ))| ≤
      (q.divisors.card : ℝ) := by
  have hMobInd : ∀ ℓ : ℕ, (if Nat.Coprime ℓ q then (1 : ℝ) else 0) =
      ∑ g ∈ q.divisors, if g ∣ ℓ then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0 := by
    intro ℓ
    have h1 : (∑ g ∈ q.divisors, if g ∣ ℓ then ((ArithmeticFunction.moebius g : ℤ) : ℝ) else 0) =
        ∑ g ∈ (Nat.gcd ℓ q).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hgcd0 : Nat.gcd ℓ q ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right ℓ (by omega))
      exact ⟨fun ⟨⟨hgq, _⟩, hgℓ⟩ => ⟨Nat.dvd_gcd hgℓ hgq, hgcd0⟩,
        fun ⟨hgd, _⟩ => ⟨⟨hgd.trans (Nat.gcd_dvd_right ℓ q), by omega⟩, hgd.trans (Nat.gcd_dvd_left ℓ q)⟩⟩
    rw [h1]
    have hMobZ : (∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g) =
        if Nat.gcd ℓ q = 1 then (1 : ℤ) else 0 := by
      have hAt : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (Nat.gcd ℓ q) = (1 : ArithmeticFunction ℤ) (Nat.gcd ℓ q) :=
        congrArg (fun f => f (Nat.gcd ℓ q)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hAt
      have hEq : (∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g) =
          ∑ g ∈ (Nat.gcd ℓ q).divisors, ArithmeticFunction.moebius g *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ((Nat.gcd ℓ q) / g) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hdiv0 : (Nat.gcd ℓ q) / g ≠ 0 := fun h0 => by
          have := Nat.mul_div_cancel' (Nat.mem_divisors.mp hg).1; rw [h0, mul_zero] at this
          have := (Nat.mem_divisors.mp hg).2; omega
        simp [ArithmeticFunction.zeta_apply, hdiv0]
      rw [hEq]; exact hAt
    have hCast : (∑ g ∈ (Nat.gcd ℓ q).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ)) =
        if Nat.gcd ℓ q = 1 then (1 : ℝ) else 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hMobZ
      simpa using this
    rw [hCast]
  have hCardEq :
      (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) =
      ∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) := by
    have h1 : (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) =
        ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => d ∣ ℓ), if Nat.Coprime ℓ q then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]; simp
    rw [h1]
    simp_rw [hMobInd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgDvdQ : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hcopDG : Nat.Coprime d g := hcop.coprime_dvd_right hgDvdQ
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext ℓ
    simp only [Finset.mem_filter, sub_zero, Int.natCast_dvd_natCast]
    exact ⟨fun ⟨hI, hdℓ, hgℓ⟩ => ⟨hI, hcopDG.mul_dvd_of_dvd_of_dvd hdℓ hgℓ⟩,
      fun ⟨hI, hdg⟩ => ⟨hI, (dvd_mul_right d g).trans hdg, (dvd_mul_left g d).trans hdg⟩⟩
  have hMainEq :
      ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) =
      ∑ g ∈ q.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ)) := by
    have h1 := sum_divisors_moebius_div_eq_totient_div hq
    have h2 : ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) =
        (((Finset.Icc L₁ L₂).card : ℝ) / (d : ℝ)) * ((q.totient : ℝ) / (q : ℝ)) := by ring
    rw [h2, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by push_cast; ring
  rw [hCardEq, hMainEq, ← Finset.sum_sub_distrib]
  calc
    |∑ g ∈ q.divisors, (((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) -
        ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ)))|
        ≤ ∑ g ∈ q.divisors, |((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            ((((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => ((d * g : ℕ) : ℤ) ∣ ((ℓ : ℤ) - 0))).card : ℝ) -
             ((Finset.Icc L₁ L₂).card : ℝ) / ((d * g : ℕ) : ℝ))| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      rw [mul_sub]
    _ ≤ ∑ _g ∈ q.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
        have := (Nat.mem_divisors.mp hg).1; rw [h0, zero_dvd_iff] at this; omega)
      have hmob : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ 1 := by
        rcases eq_or_ne (ArithmeticFunction.moebius g) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree g := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul hmob (abs_card_ap_Icc_sub_le L₁ L₂ (d * g) 0 (by nlinarith))
              (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    _ = (q.divisors.card : ℝ) := by simp

private lemma crt_ap_dvd_iff {d q : ℕ} (b : ℤ) (hcop : Nat.Coprime d q) :
    ∃ c : ℤ, ∀ ℓ : ℕ, ((q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) ↔ (((q * d : ℕ) : ℤ) ∣ ((ℓ : ℤ) - c)) := by
  let u : ℤ := Nat.gcdA d q
  let v : ℤ := Nat.gcdB d q
  have hBez : (d : ℤ) * u + (q : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab d q
    rw [hcop.gcd_eq_one] at h
    simpa [u, v] using h.symm
  refine ⟨b * (d : ℤ) * u, fun ℓ => ?_⟩
  constructor
  · rintro ⟨hq, hd⟩
    have hdZ : (d : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := by
      have hd' : (d : ℤ) ∣ (ℓ : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (d : ℤ) ∣ b * (d : ℤ) * u := ⟨b * u, by ring⟩
      exact dvd_sub hd' h2
    have hqZ : (q : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := by
      have hEq : (ℓ : ℤ) - b * (d : ℤ) * u = ((ℓ : ℤ) - b) + (q : ℤ) * (b * v) := by
        linear_combination -b * hBez
      rw [hEq]; exact dvd_add hq (dvd_mul_right _ _)
    have hcopZ : IsCoprime (q : ℤ) (d : ℤ) := hcop.symm.isCoprime
    push_cast
    exact hcopZ.mul_dvd hqZ hdZ
  · intro hqd
    push_cast at hqd
    have hq0 : (q : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := (dvd_mul_right (q : ℤ) (d : ℤ)).trans hqd
    have hd0 : (d : ℤ) ∣ ((ℓ : ℤ) - b * (d : ℤ) * u) := (dvd_mul_left (d : ℤ) (q : ℤ)).trans hqd
    constructor
    · have hEq : (ℓ : ℤ) - b = ((ℓ : ℤ) - b * (d : ℤ) * u) - (q : ℤ) * (b * v) := by
        linear_combination b * hBez
      rw [hEq]; exact dvd_sub hq0 (dvd_mul_right _ _)
    · have hdZ : (d : ℤ) ∣ (ℓ : ℤ) := by
        have hEq : (ℓ : ℤ) = ((ℓ : ℤ) - b * (d : ℤ) * u) + (d : ℤ) * (b * u) := by ring
        rw [hEq]; exact dvd_add hd0 (dvd_mul_right _ _)
      exact Int.natCast_dvd_natCast.mp hdZ

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma brun_typeI_pointwise_apR
    {x z C_brun : ℝ} {a : ℤ} {q k L₁ L₂ : ℕ}
    (hx16 : 16 ≤ x) (hq1 : 1 ≤ q) (hcopQ : Nat.Coprime q a.natAbs) (hL1 : 1 ≤ L₁)
    (hCbrunPos : 0 ≤ C_brun) (hy0Nn : 0 ≤ y0Param x)
    (hBrunSpec :
      let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
      ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        (∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
        ∀ (ω : ℕ → ℝ), (ω 1 = 1) →
          (∀ u v : ℕ, Nat.Coprime u v → ω (u * v) = ω u * ω v) →
          (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ 1) →
          |(∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) -
            ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))| ≤
            C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :
    |∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)| ≤
      2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
      (1 + (q.divisors.card : ℝ)) * y0Param x := by
  by_cases hcopKQ : Nat.Coprime k q
  · obtain ⟨b, hcopB, hApC⟩ := apWeightC_mul_coprime a hq1 hcopQ hcopKQ
    have hApR : ∀ ℓ : ℕ, apWeightR a q (k * ℓ) = apWeightR b q ℓ := fun ℓ => by
      have h := hApC ℓ
      rw [mul_comm] at h
      exact Complex.ofReal_injective h
    have hEqSum :
        (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)) =
        (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ (q : ℤ) ∣ ((ℓ : ℤ) - b))).card : ℝ) -
        ((1 : ℝ) / (q.totient : ℝ)) *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ Nat.Coprime ℓ q)).card : ℝ) := by
      have h1 := Finset.sum_congr rfl fun ℓ (_ : ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ)) => hApR ℓ
      have hUnf : ∀ ℓ : ℕ, apWeightR b q ℓ =
          (if (q : ℤ) ∣ ((ℓ : ℤ) - b) then (1 : ℝ) else 0) -
          (if Nat.Coprime ℓ q then (1 : ℝ) / (q.totient : ℝ) else 0) := fun _ => rfl
      rw [h1]
      simp_rw [hUnf]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_filter, Finset.filter_filter]
      simp [mul_comm]
    rw [hEqSum]
    let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
    let D := Finset.Icc 1 ⌊y0Param x⌋₊
    let ω : ℕ → ℝ := fun d => if Nat.Coprime d q then (1 : ℝ) else 0
    have hω1 : ω 1 = 1 := by simp [ω]
    have hωMul : ∀ u v : ℕ, Nat.Coprime u v → ω (u * v) = ω u * ω v := fun u v _ => by
      dsimp only [ω]
      by_cases hu : Nat.Coprime u q <;> by_cases hv : Nat.Coprime v q
      · have huv : Nat.Coprime (u * v) q := Nat.coprime_mul_iff_left.mpr ⟨hu, hv⟩
        simp only [eq_true huv, eq_true hu, eq_true hv, ↓reduceIte, mul_one]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hv (Nat.coprime_mul_iff_left.mp h).2
        simp only [eq_false huv, eq_true hu, eq_false hv, ↓reduceIte, mul_zero]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hu (Nat.coprime_mul_iff_left.mp h).1
        simp only [eq_false huv, eq_false hu, eq_true hv, ↓reduceIte, zero_mul]
      · have huv : ¬ Nat.Coprime (u * v) q := fun h => hu (Nat.coprime_mul_iff_left.mp h).1
        simp only [eq_false huv, eq_false hu, eq_false hv, ↓reduceIte, zero_mul]
    have hωBd : ∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ 1 := fun p _ => by
      dsimp [ω]; split_ifs <;> norm_num
    let W : ℝ := ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))
    let M : ℝ := ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * W
    let E_main : ℝ := C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))
    have hDcard : (D.card : ℝ) ≤ y0Param x := by
      have h1 : D.card = ⌊y0Param x⌋₊ := by simp [D, Nat.card_Icc]
      rw [h1]; exact Nat.floor_le hy0Nn
    have hBrunAbs1 : ∀ r d : ℕ, |brunWeight z r d| ≤ 1 := fun r d => by
      dsimp [brunWeight]
      split_ifs with h
      · rw [ArithmeticFunction.moebius_apply_of_squarefree h.1]; simp
      · simp

    have hBrunSwap : ∀ (r : ℕ) (hrm : r = 2 * m ∨ r = 2 * m + 1) (P : ℕ → Prop),
        (∑ ℓ ∈ (Finset.Icc L₁ L₂).filter P, ∑ d ∈ ℓ.divisors, brunWeight z r d) =
        ∑ d ∈ D, brunWeight z r d * (((Finset.Icc L₁ L₂).filter (fun ℓ => P ℓ ∧ d ∣ ℓ)).card : ℝ) := by
      intro r hrm P
      have hSupp := (hBrunSpec r hrm).1
      have hIn' : ∀ ℓ ∈ (Finset.Icc L₁ L₂).filter P,
          (∑ d ∈ ℓ.divisors, brunWeight z r d) = ∑ d ∈ D, if d ∣ ℓ then brunWeight z r d else 0 := by
        intro ℓ hℓ
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩) ?_
        intro d hd hnot
        by_contra hnz
        obtain ⟨hd1, hdY0⟩ := hSupp d hnz
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdY0⟩, (Nat.mem_divisors.mp hd).1⟩)
      rw [Finset.sum_congr rfl hIn', Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

    let S₁ : ℝ := (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ (q : ℤ) ∣ ((ℓ : ℤ) - b))).card : ℝ)
    have hS1Approx : ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        |(∑ d ∈ D, brunWeight z r d *
            (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) - M| ≤
        E_main + y0Param x := by
      intro r hrm
      have hMainErr := (hBrunSpec r hrm).2 ω hω1 hωMul hωBd
      have hTermErr :
          |(∑ d ∈ D, brunWeight z r d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) -
            ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
              (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))| ≤ y0Param x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ d ∈ D, |brunWeight z r d *
                ((((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) -
                  ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ)))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            exact le_of_eq (congrArg abs (by ring))
          _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [abs_mul]
            have hCardErr : |(((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) -
                ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ))| ≤ 1 := by
              by_cases hcopDQ : Nat.Coprime d q
              · obtain ⟨c, hc⟩ := crt_ap_dvd_iff b hcopDQ
                have hFiltEq : (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) =
                    (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (((q * d : ℕ) : ℤ) ∣ ((ℓ : ℤ) - c))) := by
                  ext ℓ; simp only [Finset.mem_filter, hc]
                rw [hFiltEq]
                have hRhs : ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (ω d / (d : ℝ)) =
                    ((Finset.Icc L₁ L₂).card : ℝ) / ((q * d : ℕ) : ℝ) := by
                  have hωd : ω d = 1 := by dsimp [ω]; simp only [eq_true hcopDQ, ↓reduceIte]
                  rw [hωd]; push_cast; ring
                rw [hRhs]
                exact abs_card_ap_Icc_sub_le L₁ L₂ (q * d) c (by nlinarith)
              · have hEmpty : (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro ℓ hℓ
                  obtain ⟨_, hqDvd, hdDvd⟩ := Finset.mem_filter.mp hℓ
                  let g := Nat.gcd d q
                  have hgNe1 : g ≠ 1 := hcopDQ
                  have hgd : (g : ℤ) ∣ (ℓ : ℤ) := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left d q).trans hdDvd)
                  have hgq : (g : ℤ) ∣ ((ℓ : ℤ) - b) := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d q)).trans hqDvd
                  have hgb : (g : ℤ) ∣ b := by
                    have hsub := dvd_sub hgd hgq
                    simpa using hsub
                  have hgbN : g ∣ b.natAbs := Int.natCast_dvd.mp hgb
                  have hg1 : g ∣ Nat.gcd q b.natAbs := Nat.dvd_gcd (Nat.gcd_dvd_right d q) hgbN
                  rw [hcopB.gcd_eq_one] at hg1
                  exact hgNe1 (Nat.eq_one_of_dvd_one hg1)
                rw [hEmpty]; dsimp [ω]; simp only [hcopDQ, ↓reduceIte]; simp
            calc |brunWeight z r d| * _ ≤ 1 * 1 := mul_le_mul (hBrunAbs1 r d) hCardErr (abs_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          _ = (D.card : ℝ) := by simp
          _ ≤ y0Param x := hDcard
      have hMulMain : |((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
            (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M| ≤ E_main := by
        dsimp [M, E_main]
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        calc _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :=
              mul_le_mul_of_nonneg_left hMainErr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
      calc
        _ = |((∑ d ∈ D, brunWeight z r d *
                (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) -
              ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))) +
            (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M)| := by
          congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hTermErr, hMulMain])
    have hS1Bounds : |S₁ - M| ≤ E_main + y0Param x := by
      have hUp : S₁ ≤ ∑ d ∈ D, brunWeight z (2 * m) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ) := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m) (Or.inl rfl) (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b))).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS1Eq : S₁ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₁]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS1Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).1, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).2
      have hLo : (∑ d ∈ D, brunWeight z (2 * m + 1) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) ≤ S₁ := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m + 1) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b) ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m + 1) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m + 1) (Or.inr rfl) (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b))).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS1Eq : S₁ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - b)),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₁]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS1Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).2, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).1
      have hAup := (abs_sub_le_iff.mp (hS1Approx (2 * m) (Or.inl rfl))).1
      have hAlo := (abs_sub_le_iff.mp (hS1Approx (2 * m + 1) (Or.inr rfl))).2
      exact abs_sub_le_iff.mpr ⟨by linarith only [hUp, hAup], by linarith only [hLo, hAlo]⟩

    let S₂ : ℝ := (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ ∧ Nat.Coprime ℓ q)).card : ℝ)
    have hPhiPos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hS2Approx : ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
        |((1 : ℝ) / (q.totient : ℝ)) *
            (∑ d ∈ D, brunWeight z r d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) - M| ≤
        E_main + (q.divisors.card : ℝ) * y0Param x := by
      intro r hrm
      have hMainErr := (hBrunSpec r hrm).2 ω hω1 hωMul hωBd
      have hTermErr :
          |((1 : ℝ) / (q.totient : ℝ)) *
              (∑ d ∈ D, brunWeight z r d *
                (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) -
            ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
              (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))| ≤
          (q.divisors.card : ℝ) * y0Param x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ d ∈ D, |((1 : ℝ) / (q.totient : ℝ)) * brunWeight z r d *
                ((((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) -
                  ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) * ω d)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            refine le_of_eq (congrArg abs ?_)
            field_simp [hPhiPos.ne']
          _ ≤ ∑ _d ∈ D, (q.divisors.card : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))]
            have hCardErr : |(((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) -
                ((Finset.Icc L₁ L₂).card : ℝ) * (q.totient : ℝ) / ((q : ℝ) * (d : ℝ)) * ω d| ≤
                (q.divisors.card : ℝ) := by
              by_cases hcopDQ : Nat.Coprime d q
              · have hωd : ω d = 1 := by simp [ω, hcopDQ]
                rw [hωd, mul_one]
                have hFiltEq : (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ) =
                    (Finset.Icc L₁ L₂).filter (fun ℓ => d ∣ ℓ ∧ Nat.Coprime ℓ q) := by
                  ext ℓ; simp only [Finset.mem_filter, and_comm]
                rw [hFiltEq]
                exact abs_card_dvd_coprime_Icc_sub_le L₁ L₂ d q hd1 hq1 hcopDQ
              · have hEmpty : (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro ℓ hℓ
                  obtain ⟨_, hcopLQ, hdDvd⟩ := Finset.mem_filter.mp hℓ
                  exact hcopDQ (hcopLQ.coprime_dvd_left hdDvd)
                rw [hEmpty]; dsimp [ω]; simp only [hcopDQ, ↓reduceIte]; simp
            have hInvPhiLe1 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := by
              have h1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
              exact div_le_one_of_le₀ h1 hPhiPos.le
            have hProd1 : ((1 : ℝ) / (q.totient : ℝ)) * |brunWeight z r d| ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul hInvPhiLe1 (hBrunAbs1 r d) (abs_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            calc _ ≤ 1 * (q.divisors.card : ℝ) := mul_le_mul hProd1 hCardErr (abs_nonneg _) (by norm_num)
              _ = (q.divisors.card : ℝ) := one_mul _
          _ = (D.card : ℝ) * (q.divisors.card : ℝ) := by simp
          _ ≤ y0Param x * (q.divisors.card : ℝ) := mul_le_mul_of_nonneg_right hDcard (Nat.cast_nonneg _)
          _ = (q.divisors.card : ℝ) * y0Param x := mul_comm _ _
      have hMulMain : |((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) *
            (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M| ≤ E_main := by
        dsimp [M, E_main]
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        calc _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (C_brun * (Real.log x) ^ (-Real.log (Real.log x))) :=
              mul_le_mul_of_nonneg_left hMainErr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
      calc
        _ = |(((1 : ℝ) / (q.totient : ℝ)) *
                (∑ d ∈ D, brunWeight z r d *
                  (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) -
              ((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ)))) +
            (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ) * (∑ d ∈ D, brunWeight z r d * (ω d / (d : ℝ))) - M)| := by
          congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hTermErr, hMulMain])
    have hS2Bounds : |((1 : ℝ) / (q.totient : ℝ)) * S₂ - M| ≤ E_main + (q.divisors.card : ℝ) * y0Param x := by
      have hUp : S₂ ≤ ∑ d ∈ D, brunWeight z (2 * m) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ) := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m) (Or.inl rfl) (fun ℓ => Nat.Coprime ℓ q)).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS2Eq : S₂ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₂]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS2Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).1, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).2
      have hLo : (∑ d ∈ D, brunWeight z (2 * m + 1) d *
          (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) ≤ S₂ := by
        have hSwEq :
            (∑ d ∈ D, brunWeight z (2 * m + 1) d *
              (((Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q ∧ d ∣ ℓ)).card : ℝ)) =
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
              ∑ d ∈ ℓ.divisors, brunWeight z (2 * m + 1) d := by
          exact (Finset.sum_congr rfl fun d _ => by congr 3; ext ℓ; simp only [Finset.mem_filter]).trans
            ((hBrunSwap (2 * m + 1) (Or.inr rfl) (fun ℓ => Nat.Coprime ℓ q)).symm.trans
              (Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter]) fun _ _ => rfl))
        rw [hSwEq]
        have hS2Eq : S₂ = ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => Nat.Coprime ℓ q),
            if IsRoughGt z ℓ then (1 : ℝ) else 0 := by
          dsimp [S₂]; rw [← Finset.sum_filter, Finset.filter_filter]; simp [and_comm]
        rw [hS2Eq]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := hL1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
        by_cases hr : IsRoughGt z ℓ
        · simp only [hr, ↓reduceIte, ((brunWeight_sieve_bounds z m hℓ1).1 hr).2, le_refl]
        · simp only [hr, ↓reduceIte]; exact ((brunWeight_sieve_bounds z m hℓ1).2 hr).1
      have hUp' := mul_le_mul_of_nonneg_left hUp (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
      have hLo' := mul_le_mul_of_nonneg_left hLo (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
      have hAup := (abs_sub_le_iff.mp (hS2Approx (2 * m) (Or.inl rfl))).1
      have hAlo := (abs_sub_le_iff.mp (hS2Approx (2 * m + 1) (Or.inr rfl))).2
      exact abs_sub_le_iff.mpr ⟨by linarith only [hUp', hAup], by linarith only [hLo', hAlo]⟩

    calc
      |S₁ - (1 : ℝ) / (q.totient : ℝ) * S₂|
          = |(S₁ - M) - ((1 : ℝ) / (q.totient : ℝ) * S₂ - M)| := by congr 1; ring
      _ ≤ |S₁ - M| + |(1 : ℝ) / (q.totient : ℝ) * S₂ - M| := abs_sub _ _
      _ ≤ (E_main + y0Param x) + (E_main + (q.divisors.card : ℝ) * y0Param x) := add_le_add hS1Bounds hS2Bounds
      _ = 2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
            (1 + (q.divisors.card : ℝ)) * y0Param x := by dsimp [E_main]; ring
  ·
    have hZero : ∀ ℓ : ℕ, apWeightR a q (k * ℓ) = 0 := fun ℓ => by
      dsimp [apWeightR]
      have hNotCop : ¬ Nat.Coprime (k * ℓ) q := fun h => hcopKQ (Nat.coprime_mul_iff_left.mp h).1
      have hNotDvd : ¬ ((q : ℤ) ∣ (((k * ℓ : ℕ) : ℤ) - a)) := by
        intro hdvd
        let g := Nat.gcd k q
        have hgNe1 : g ≠ 1 := hcopKQ
        have hgk : (g : ℤ) ∣ ((k * ℓ : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left k q).trans (dvd_mul_right k ℓ))
        have hgq : (g : ℤ) ∣ (((k * ℓ : ℕ) : ℤ) - a) :=
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right k q)).trans hdvd
        have hga : (g : ℤ) ∣ a := by simpa using dvd_sub hgk hgq
        have hg1 : g ∣ Nat.gcd q a.natAbs := Nat.dvd_gcd (Nat.gcd_dvd_right k q) (Int.natCast_dvd.mp hga)
        rw [hcopQ.gcd_eq_one] at hg1
        exact hgNe1 (Nat.eq_one_of_dvd_one hg1)
      rw [Int.natCast_mul] at hNotDvd
      simp only [hNotDvd, hNotCop, ↓reduceIte, sub_self]
    rw [Finset.sum_eq_zero fun ℓ _ => hZero ℓ, abs_zero]
    have h1 : 0 ≤ 2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    linarith [h1, mul_nonneg (show (0 : ℝ) ≤ 1 + (q.divisors.card : ℝ) by positivity) hy0Nn]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
theorem brun_typeI_smooth_apC
    (a : ℤ) {ε B₀ c_x A : ℝ} (hε : 0 < ε) (_hB0 : 0 ≤ B₀) (hcx : 0 < c_x) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x z Q K L : ℝ) (K₁ K₂ L₁ L₂ : ℕ) (η : ℕ → ℂ),
        16 ≤ x → 2 ≤ z → z ≤ z0Param x →
        1 ≤ Q → Q ≤ x → 1 ≤ K → K ≤ x → 1 ≤ L →
        K * L ≤ c_x * x → K * Q ≤ x ^ (1 - ε) →
        1 ≤ K₁ → K₂ ≤ ⌊2 * K⌋₊ → 1 ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η →
        ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨x_brun, hxBrun16, C_brun, hCbrunPos, hBrunAll⟩ := brun_fundamental_lemma_main_error 1 le_rfl

  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hEvLL : ∀ᶠ x : ℝ in atTop, max (2 / ε) (A + (2 ^ k₀ : ℝ) + 4) ≤ Real.log (Real.log x) :=
    hLLTend.eventually_ge_atTop _
  have hEvLog : ∀ᶠ x : ℝ in atTop,
      (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A ≤ x ^ (ε / 2) := by
    let E : ℝ := (2 ^ k₀ : ℝ) + 4 + A
    have hEpos : 0 < E := by dsimp [E]; positivity
    have ho := (isLittleO_log_rpow_rpow_atTop E (show 0 < ε / 2 by linarith)).bound
      (show (0 : ℝ) < (1 / 3) ^ E by positivity)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hLog2x1 : Real.log (2 * x) + 1 ≤ 3 * Real.log x := by
      have hle : 2 * x ≤ x ^ 2 := by nlinarith only [hx16]
      have h1 : Real.log (2 * x) ≤ 2 * Real.log x :=
        (Real.log_le_log (by linarith) hle).trans_eq (by rw [Real.log_pow]; ring)
      linarith
    have h2' : (Real.log x) ^ E ≤ (1 / 3) ^ E * x ^ (ε / 2) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le E),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (ε / 2))] using hx
    have h1' : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A ≤ (3 * Real.log x) ^ E := by
      have hnn : 0 ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      calc
        (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) * (Real.log x) ^ A
            ≤ (3 * Real.log x) ^ (2 ^ k₀ + 4) * (3 * Real.log x) ^ A :=
          mul_le_mul (pow_le_pow_left₀ hnn hLog2x1 _)
            (Real.rpow_le_rpow hlogPos.le (by linarith) hA.le) (by positivity) (by positivity)
        _ = (3 * Real.log x) ^ ((2 ^ k₀ + 4 : ℕ) : ℝ) * (3 * Real.log x) ^ A := by rw [Real.rpow_natCast]
        _ = (3 * Real.log x) ^ E := by
          rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [E]; push_cast; ring
    calc
      _ ≤ (3 * Real.log x) ^ E := h1'
      _ = (3 : ℝ) ^ E * (Real.log x) ^ E := Real.mul_rpow (by norm_num) hlogPos.le
      _ ≤ (3 : ℝ) ^ E * ((1 / 3) ^ E * x ^ (ε / 2)) := mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = ((3 : ℝ) * (1 / 3)) ^ E * x ^ (ε / 2) := by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
      _ = x ^ (ε / 2) := by norm_num
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hEvLL.and (hEvLog.and (eventually_ge_atTop (max 16 x_brun))))
  let X₀ : ℝ := max 16 x₁
  let C_big : ℝ := 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) + 16
  let C_small : ℝ := 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x z Q K L K₁ K₂ L₁ L₂ η hx16 hz2 hzz0 hQ1 hQleX hK1 hKleX hL1R hKL hKQ hK1_1 hK2le hL1_1 hL2le hDivη
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]

  have hSumη : (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) ≤ 2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀) := by
    have hFl1 : 1 ≤ ⌊2 * K⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hFlLe : (⌊2 * K⌋₊ : ℝ) ≤ 2 * K := Nat.floor_le (by linarith)
    have hSubK : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := Finset.Icc_subset_Icc hK1_1 hK2le
    have hEachK : ∀ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ‖η k‖ ≤ ((k.divisors.card : ℝ) ^ k₀) := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩)
      calc ‖η k‖ ≤ (k.divisors.card : ℝ) ^ B₀ := hDivη k hk1
        _ ≤ (k.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (k.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
    have hLogLe : Real.log (⌊2 * K⌋₊ : ℝ) + 1 ≤ Real.log (2 * x) + 1 := by
      have := Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (show 2 * K ≤ 2 * x by linarith))
      linarith
    have hLogNn : 0 ≤ Real.log (⌊2 * K⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * K⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
    calc
      (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖)
          ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ((k.divisors.card : ℝ) ^ k₀) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSubK (fun _ _ _ => norm_nonneg _)).trans
          (Finset.sum_le_sum hEachK)
      _ ≤ (⌊2 * K⌋₊ : ℝ) * (Real.log (⌊2 * K⌋₊ : ℝ) + 1) ^ (2 ^ k₀) := sum_divisors_pow_le_log k₀ hFl1
      _ ≤ (2 * K) * (Real.log (2 * x) + 1) ^ (2 ^ k₀) :=
        mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLogLe _) (by positivity) (by linarith)
  have hLcard : ((Finset.Icc L₁ L₂).card : ℝ) ≤ 2 * L := by
    have h1 : (Finset.Icc L₁ L₂).card ≤ L₂ := by
      have hSub : Finset.Icc L₁ L₂ ⊆ Finset.Icc 1 L₂ := Finset.Icc_subset_Icc_left hL1_1
      exact (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr (h1.trans hL2le)).trans (Nat.floor_le (by linarith))
  have hQcard : (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q := by
    have hSub : (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by linarith))
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hLLbig, hLogBound, hxBase⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hxBrun : x_brun ≤ x := (le_max_right 16 x_brun).trans hxBase
    have hBrunSpec := hBrunAll x z hxBrun hz2 hzz0
    have hy0Nn : 0 ≤ y0Param x := Real.rpow_nonneg hxPos.le _

    have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
          ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x)) +
            (1 + (q.divisors.card : ℝ)) * y0Param x) := by
      intro q hq
      obtain ⟨hqI, hcopQ⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hqI).1; omega
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      have hReal : ‖∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ =
          |∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightR a q (k * ℓ)| := by
        dsimp [apWeightC]; rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      rw [hReal]
      exact mul_le_mul_of_nonneg_left
        (brun_typeI_pointwise_apR hx16 hq1 hcopQ hL1_1 hCbrunPos.le hy0Nn hBrunSpec) (norm_nonneg _)
    have hSum1 := Finset.sum_le_sum hEachQ
    rw [← Finset.mul_sum] at hSum1
    simp_rw [Finset.sum_add_distrib] at hSum1

    have hSumInvQ : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ)) ≤ 2 := by
      calc
        _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / Q := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqGtQ : Q < (q : ℝ) := by
            have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            linarith [Nat.lt_floor_add_one Q]
          exact one_div_le_one_div_of_le (by linarith) hqGtQ.le
        _ = (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) / Q := by
          simp [div_eq_mul_inv]
        _ ≤ (2 * Q) / Q := div_le_div_of_nonneg_right hQcard (by linarith)
        _ = 2 := by field_simp [(show (0 : ℝ) < Q by linarith).ne']

    have hSumTauQ : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          (1 + (q.divisors.card : ℝ))) ≤ 4 * Q * (Real.log (2 * x) + 1) ^ 2 := by
      have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
      have hSubQ : (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hLogLe : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ Real.log (2 * x) + 1 := by
        have := Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (show 2 * Q ≤ 2 * x by linarith)); linarith
      have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
      have hLogGe1 : (1 : ℝ) ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      have hTau1 : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (q.divisors.card : ℝ)) ≤
          2 * Q * (Real.log (2 * x) + 1) ^ 2 := by
        calc
          _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 1) := by
            simp only [pow_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg hSubQ (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 hFl1
          _ ≤ (2 * Q) * (Real.log (2 * x) + 1) ^ 2 := by
            simpa using mul_le_mul hFlLe (pow_le_pow_left₀ hLogNn hLogLe 2) (by positivity) (by linarith)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : 2 * Q ≤ 2 * Q * (Real.log (2 * x) + 1) ^ 2 := by
        have hsq : (1 : ℝ) ≤ (Real.log (2 * x) + 1) ^ 2 := one_le_pow₀ hLogGe1
        nlinarith only [hsq, hQ1]
      linarith only [hQcard, hTau1, h1]

    have hPiece1 :
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))) ≤
        32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by
      have hPull : (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            2 * C_brun * (((Finset.Icc L₁ L₂).card : ℝ) / (q : ℝ)) * (Real.log x) ^ (-Real.log (Real.log x))) =
          (2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x))) *
            (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hPull]
      have hLog2x1 : Real.log (2 * x) + 1 ≤ 3 * Real.log x := by
        have hle : 2 * x ≤ x ^ 2 := by nlinarith only [hx16]
        have h1 : Real.log (2 * x) ≤ 2 * Real.log x :=
          (Real.log_le_log (by linarith) hle).trans_eq (by rw [Real.log_pow]; ring)
        linarith
      have hLogPow : (Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) ≤
          (3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A := by
        have hnn : 0 ≤ Real.log (2 * x) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
        have h1 : (Real.log (2 * x) + 1) ^ (2 ^ k₀) ≤ (3 : ℝ) ^ (2 ^ k₀) * (Real.log x) ^ (2 ^ k₀) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hnn hLog2x1 _
        have hExp : (Real.log x) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) ≤ 1 / (Real.log x) ^ A := by
          rw [← Real.rpow_natCast (Real.log x) (2 ^ k₀), ← Real.rpow_add hlogPos,
            le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A), ← Real.rpow_add hlogPos]
          have hNeg : ((2 ^ k₀ : ℕ) : ℝ) + -Real.log (Real.log x) + A ≤ 0 := by
            have := (le_max_right (2 / ε) (A + (2 ^ k₀ : ℝ) + 4)).trans hLLbig
            push_cast; linarith
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hNeg).trans_eq (Real.rpow_zero _)
        calc
          _ ≤ ((3 : ℝ) ^ (2 ^ k₀) * (Real.log x) ^ (2 ^ k₀)) * (Real.log x) ^ (-Real.log (Real.log x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlogPos.le _)
          _ = (3 : ℝ) ^ (2 ^ k₀) * ((Real.log x) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x))) := by ring
          _ ≤ (3 : ℝ) ^ (2 ^ k₀) * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = (3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A := by ring
      have hStep1 :
          (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
            ((2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x))) *
              (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 : ℝ) / (q : ℝ))) ≤
          (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) *
            ((2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x))) * 2) := by
        have hPowNn : 0 ≤ (Real.log x) ^ (-Real.log (Real.log x)) := Real.rpow_nonneg hlogPos.le _
        have hL2Nn : 0 ≤ 2 * C_brun * ((Finset.Icc L₁ L₂).card : ℝ) * (Real.log x) ^ (-Real.log (Real.log x)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos.le) (Nat.cast_nonneg _)) hPowNn
        have hR2Nn : 0 ≤ 2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbrunPos.le) (by linarith)) hPowNn
        have hSumηRnn : 0 ≤ 2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀) :=
          mul_nonneg (by linarith) (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith)]) _)
        refine mul_le_mul hSumη ?_ (mul_nonneg hL2Nn (Finset.sum_nonneg fun _ _ => by positivity)) hSumηRnn
        refine mul_le_mul ?_ hSumInvQ (Finset.sum_nonneg fun _ _ => by positivity) hR2Nn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLcard (by positivity)) hPowNn
      have hPowNn' : 0 ≤ (Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x)) :=
        mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith)]) _)
          (Real.rpow_nonneg hlogPos.le _)
      calc
        _ ≤ (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) *
              ((2 * C_brun * (2 * L) * (Real.log x) ^ (-Real.log (Real.log x))) * 2) := hStep1
        _ = 16 * C_brun * (K * L) * ((Real.log (2 * x) + 1) ^ (2 ^ k₀) * (Real.log x) ^ (-Real.log (Real.log x))) := by ring
        _ ≤ 16 * C_brun * (c_x * x) * ((3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKL (by positivity)) hLogPow hPowNn' (by positivity)
        _ ≤ 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by
          have hnn : 0 ≤ C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A := by positivity
          have hEq : 16 * C_brun * (c_x * x) * ((3 : ℝ) ^ (2 ^ k₀) / (Real.log x) ^ A) =
              16 * (C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A) := by ring
          have hEq2 : 32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A =
              32 * (C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A) := by ring
          linarith only [hnn, hEq, hEq2]

    have hPiece2 :
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            (1 + (q.divisors.card : ℝ)) * y0Param x) ≤
        16 * x / (Real.log x) ^ A := by
      rw [← Finset.sum_mul]
      have hy0Le : y0Param x ≤ x ^ (ε / 2) := by
        dsimp [y0Param]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hLL := (le_max_left (2 / ε) (A + (2 ^ k₀ : ℝ) + 4)).trans hLLbig
        have hLLpos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hLL
        rw [div_le_iff₀ hLLpos]
        have h1 : 1 = (ε / 2) * (2 / ε) := by field_simp [hε.ne']
        have h2 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ ε / 2 by linarith)
        linarith only [h1, h2]
      have hLog2xGe1 : (1 : ℝ) ≤ Real.log (2 * x) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
      have hPow2Le4 : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 2) ≤ (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) :=
        pow_le_pow_right₀ hLog2xGe1 (by omega)
      have hStep1 :
          (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) *
            ((∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (1 + (q.divisors.card : ℝ))) * y0Param x) ≤
          (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * ((4 * Q * (Real.log (2 * x) + 1) ^ 2) * x ^ (ε / 2)) :=
        mul_le_mul hSumη (mul_le_mul hSumTauQ hy0Le hy0Nn (by positivity))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hy0Nn) (by positivity)
      have hLogDiv : (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) ≤ x ^ (ε / 2) / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]; exact hLogBound
      calc
        _ ≤ (2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * ((4 * Q * (Real.log (2 * x) + 1) ^ 2) * x ^ (ε / 2)) := hStep1
        _ = 8 * (K * Q) * x ^ (ε / 2) * (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 2) := by rw [pow_add]; ring
        _ ≤ 8 * x ^ (1 - ε) * x ^ (ε / 2) * (Real.log (2 * x) + 1) ^ (2 ^ k₀ + 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQ (by norm_num)) (by positivity))
            hPow2Le4 (by positivity) (by positivity)
        _ ≤ 8 * x ^ (1 - ε) * x ^ (ε / 2) * (x ^ (ε / 2) / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hLogDiv (by positivity)
        _ = 8 * (x ^ (1 - ε) * x ^ (ε / 2) * x ^ (ε / 2)) / (Real.log x) ^ A := by ring
        _ = 8 * x / (Real.log x) ^ A := by
          have hXeq : x ^ (1 - ε) * x ^ (ε / 2) * x ^ (ε / 2) = x := by
            rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
            have : 1 - ε + ε / 2 + ε / 2 = 1 := by ring
            rw [this, Real.rpow_one]
          rw [hXeq]
        _ ≤ 16 * x / (Real.log x) ^ A := by
          have hnn : 0 ≤ x / (Real.log x) ^ A := by positivity
          linarith only [hnn, show 8 * x / (Real.log x) ^ A = 8 * (x / (Real.log x) ^ A) by ring,
            show 16 * x / (Real.log x) ^ A = 16 * (x / (Real.log x) ^ A) by ring]
    have hComb :
        32 * C_brun * c_x * (3 : ℝ) ^ (2 ^ k₀) * x / (Real.log x) ^ A + 16 * x / (Real.log x) ^ A =
        C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
    rw [mul_add] at hSum1
    exact (by linarith only [hSum1, hPiece1, hPiece2, hComb] :
      _ ≤ C_big * x / (Real.log x) ^ A).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
          ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖ ≤
        (∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
      have hAp2 : ∀ n, ‖apWeightC a q n‖ ≤ 2 := fun n => by
        have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have h1 := norm_apWeightC_le a q n
        have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        _ ≤ ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), ‖apWeightC a q (k * ℓ)‖ := norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), (2 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => hAp2 (k * ℓ)
        _ = (((Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ)).card : ℝ) * 2 := by simp
        _ ≤ ((Finset.Icc L₁ L₂).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by norm_num)
        _ ≤ (2 * L) * 2 := mul_le_mul_of_nonneg_right hLcard (by norm_num)
        _ = 4 * L := by ring
    have hLogLe1 : Real.log (2 * x) + 1 ≤ Real.log (2 * X₀) + 1 := by
      have := Real.log_le_log (by linarith) (by linarith : 2 * x ≤ 2 * X₀); linarith
    have hLogLe2 : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hTriv :
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, η k *
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (fun ℓ => IsRoughGt z ℓ), apWeightC a q (k * ℓ)‖) ≤
        16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x := by
      calc
        _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
              ((∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L)) := Finset.sum_le_sum hEachQ
        _ = (((dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) *
              ((∑ k ∈ Finset.Icc K₁ K₂, ‖η k‖) * (4 * L)) := by simp
        _ ≤ (2 * Q) * ((2 * K * (Real.log (2 * x) + 1) ^ (2 ^ k₀)) * (4 * L)) :=
          mul_le_mul hQcard (mul_le_mul_of_nonneg_right hSumη (by linarith)) (by positivity) (by linarith)
        _ = 16 * (K * L) * Q * (Real.log (2 * x) + 1) ^ (2 ^ k₀) := by ring
        _ ≤ 16 * (c_x * x) * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) := by
          have hnn : 0 ≤ Real.log (2 * x) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hKL (by norm_num)) (hQleX.trans hxLt.le) (by linarith) (by positivity))
            (pow_le_pow_left₀ hnn hLogLe1 _) (by positivity) (by positivity)
        _ = 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x := by ring
    refine hTriv.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith
    calc
      16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x * (Real.log x) ^ A
          ≤ 16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogLe2 (by
          have : 0 ≤ Real.log (2 * X₀) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X₀ by dsimp [X₀]; linarith [le_max_left (16 : ℝ) x₁]); linarith
          have hX0pos : 0 ≤ X₀ := by dsimp [X₀]; linarith [le_max_left (16 : ℝ) x₁]
          positivity)
      _ = (16 * c_x * X₀ * (Real.log (2 * X₀) + 1) ^ (2 ^ k₀) * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le

end
end MaynardReduction.TypePrep
