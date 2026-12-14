import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrimeWindows

/- Weak Siegel Walfisz with extra coprimality. The finite max-prime
bijection, excluded squares, restriction operations, leaf identities and convolution
are adapted from SiegelWalfiszGrhPart1, SiegelWalfiszGrh and PrepLemmas2
of Meredith2328, Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a.
The analytic argument below instead uses unconditional sub-half BV
and a logarithmic lower bound for the largest prime. The same bijection
is upgraded to logarithmic weights for the Mangoldt leaf. -/
namespace MaynardReduction.RoughWindows
open Finset Filter TripleBDH TripleBoxes TripleDispersion PrimeWindows
open scoped Classical Topology
noncomputable section

def IsRoughGe (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p:ℝ)

def buchstabAlpha (z₂ z₁ : ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁ then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

lemma abs_buchstabAlpha_le_one (z₂ z₁ : ℝ) (d : ℕ) : |buchstabAlpha z₂ z₁ d| ≤ 1 := by
  dsimp [buchstabAlpha]
  split_ifs
  · have h1 : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    exact_mod_cast h1
  · norm_num

def SiegelWalfiszSubintervalAt (B₀ : ℝ) (C_SW : ℝ → ℝ) (N : ℝ) (α : ℕ → ℂ) : Prop :=
  ∀ (A : ℝ), 1 < A →
    ∀ (L' U' : ℕ), ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
      ∀ (d q : ℕ), 1 ≤ d → 1 ≤ q →
        ∀ (b : ℤ), Nat.Coprime q b.natAbs →
          ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
              α n * apWeightC b q n‖ ≤
            C_SW A * N * ((Nat.divisors d).card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A

lemma siegelWalfiszAt_of_subinterval {B₀ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) :
    SiegelWalfiszAt B₀ C_SW N α := by
  intro A hA d q hd hq b hcop
  have hEq : dyadicIoc N = Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊ := by
    ext n; simp only [dyadicIoc, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hEq]
  exact h A hA (⌊N⌋₊ + 1) ⌊2 * N⌋₊ (Nat.lt_succ_self _) le_rfl d q hd hq b hcop

lemma siegelWalfiszSubinterval_restrict_Icc {B₀ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) (L₁ U₁ : ℕ) :
    SiegelWalfiszSubintervalAt B₀ C_SW N (fun n => if n ∈ Finset.Icc L₁ U₁ then α n else 0) := by
  intro A hA L' U' hL' hU' d q hd hq b hcop
  let L₂ : ℕ := max L' L₁
  let U₂ : ℕ := min U' U₁
  have hEq :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
        (if n ∈ Finset.Icc L₁ U₁ then α n else 0) * apWeightC b q n) =
      ∑ n ∈ (Finset.Icc L₂ U₂).filter (fun n => Nat.Coprime n d), α n * apWeightC b q n := by
    have h1 : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          (if n ∈ Finset.Icc L₁ U₁ then α n else 0) * apWeightC b q n) =
        ∑ n ∈ ((Finset.Icc L' U').filter (fun n => Nat.Coprime n d)).filter (fun n => n ∈ Finset.Icc L₁ U₁),
          α n * apWeightC b q n := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, L₂, U₂, max_le_iff, le_min_iff]; tauto
  rw [hEq]
  exact h A hA L₂ U₂ (lt_of_lt_of_le hL' (le_max_left _ _)) ((min_le_left _ _).trans hU') d q hd hq b hcop

lemma siegelWalfiszSubinterval_mono_B0 {B₀ B₁ : ℝ} {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (hB : B₀ ≤ B₁) (hC : ∀ A, 1 < A → 0 ≤ C_SW A) (hN : 1 ≤ N)
    (h : SiegelWalfiszSubintervalAt B₀ C_SW N α) :
    SiegelWalfiszSubintervalAt B₁ C_SW N α := by
  intro A hA L' U' hL' hU' d q hd hq b hcop
  have h1 := h A hA L' U' hL' hU' d q hd hq b hcop
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hpow : (d.divisors.card : ℝ) ^ (max B₀ 1) ≤ (d.divisors.card : ℝ) ^ (max B₁ 1) :=
    Real.rpow_le_rpow_of_exponent_le hdiv1 (max_le_max_right 1 hB)
  have hCnn : 0 ≤ C_SW A * N := mul_nonneg (hC A hA) (by linarith)
  exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCnn)
    (Real.rpow_nonneg (Real.log_nonneg hN) A))

lemma card_not_squarefree_rough_le {U : ℕ} {z : ℝ} (hz2 : 2 ≤ z) :
    (((Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n)).card : ℝ) ≤
      2 * (U : ℝ) / z := by
  let K₀ : ℕ := ⌊z⌋₊
  have hK0ge2 : 2 ≤ K₀ := Nat.le_floor hz2
  have hSub : (Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n) ⊆
      (Finset.Icc (K₀ + 1) U).biUnion (fun k => (Finset.Icc 1 U).filter (fun n => k * k ∣ n)) := by
    intro n hn
    obtain ⟨hnI, hrough, hnsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hnI
    rw [Squarefree] at hnsq
    push Not at hnsq
    obtain ⟨x, hxDvd, hxNotUnit⟩ := hnsq
    have hx2 : 2 ≤ x := by
      have hx0 : x ≠ 0 := by intro h0; rw [h0, zero_mul, zero_dvd_iff] at hxDvd; omega
      have hx1 : x ≠ 1 := by intro h1; exact hxNotUnit (h1 ▸ isUnit_one)
      omega
    let p := x.minFac
    have hpPr : p.Prime := Nat.minFac_prime (by omega)
    have hpDvdX : p ∣ x := Nat.minFac_dvd x
    have hppDvdN : p * p ∣ n := (mul_dvd_mul hpDvdX hpDvdX).trans hxDvd
    have hpDvdN : p ∣ n := (dvd_mul_right p p).trans hppDvdN
    have hpGtZ : z < (p : ℝ) := hrough p hpPr hpDvdN
    have hpLo : K₀ + 1 ≤ p := by
      have h1 : (K₀ : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hpGtZ
      have h2 : K₀ < p := by exact_mod_cast h1
      omega
    have hpHi : p ≤ U := by
      have h1 : p ≤ p * p := Nat.le_mul_self p
      have h2 : p * p ≤ n := Nat.le_of_dvd (by omega) hppDvdN
      omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hpLo, hpHi⟩,
      Finset.mem_filter.mpr ⟨hnI, hppDvdN⟩⟩
  have hCardEach : ∀ k ∈ Finset.Icc (K₀ + 1) U,
      (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ) ≤
        (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hInj : ((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card ≤ U / (k * k) := by
      have hMap : ((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).image (fun n => n / (k * k)) ⊆
          Finset.Icc 1 (U / (k * k)) := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hnI
        have hkkPos : 0 < k * k := by positivity
        have hpos : 1 ≤ n / (k * k) := by
          obtain ⟨q, rfl⟩ := hdvd
          rw [Nat.mul_div_cancel_left q hkkPos]
          exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hn1; omega)
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hnU⟩
      have hInjOn : Set.InjOn (fun n => n / (k * k)) (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)) : Set ℕ) := by
        intro n₁ h1 n₂ h2 heq
        dsimp only at heq
        have d1 := (Finset.mem_filter.mp h1).2
        have d2 := (Finset.mem_filter.mp h2).2
        rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
      calc _ = (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).image (fun n => n / (k * k))).card :=
            (Finset.card_image_of_injOn hInjOn).symm
        _ ≤ (Finset.Icc 1 (U / (k * k))).card := Finset.card_le_card hMap
        _ = U / (k * k) := by simp [Nat.card_Icc]
    have hDivLe : ((U / (k * k) : ℕ) : ℝ) ≤ (U : ℝ) / ((k : ℝ) * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : U / (k * k) * (k * k) ≤ U := Nat.div_mul_le_self U (k * k)
      exact_mod_cast h1
    have hStep : (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) := by
      have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1Pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hEq : (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) = (1 : ℝ) / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hkPos.ne', hk1Pos.ne']; ring
      rw [hEq]
      exact one_div_le_one_div_of_le (mul_pos hk1Pos hkPos) (by nlinarith only [hkPos])
    calc
      (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ)
          ≤ ((U / (k * k) : ℕ) : ℝ) := Nat.cast_le.mpr hInj
      _ ≤ (U : ℝ) / ((k : ℝ) * (k : ℝ)) := hDivLe
      _ = (U : ℝ) * ((1 : ℝ) / ((k : ℝ) * (k : ℝ))) := by rw [mul_one_div]
      _ ≤ (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg U)
  have hTel : (∑ k ∈ Finset.Icc (K₀ + 1) U, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ))) ≤ 1 / (K₀ : ℝ) := by
    by_cases hKU : K₀ + 1 ≤ U
    · have hRec : ∀ m : ℕ, K₀ ≤ m →
          (∑ k ∈ Finset.Icc (K₀ + 1) m, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ))) =
          1 / (K₀ : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIns : Finset.Icc (K₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (K₀ + 1) m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIns, Finset.sum_insert (by simp), ih]
          push_cast; ring
      rw [hRec U (by omega)]
      have : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
      linarith
    · have hEmpty : Finset.Icc (K₀ + 1) U = ∅ := Finset.Icc_eq_empty hKU
      rw [hEmpty, Finset.sum_empty]; positivity
  have hInvK0 : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / z := by
    have hK0Pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (show 0 < K₀ by omega)
    have hlt : z < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0ge2
    rw [div_le_div_iff₀ hK0Pos (by linarith), one_mul]
    linarith
  calc
    (((Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n)).card : ℝ)
        ≤ (((Finset.Icc (K₀ + 1) U).biUnion (fun k => (Finset.Icc 1 U).filter (fun n => k * k ∣ n))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hSub)
    _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) U, (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) U, (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
      Finset.sum_le_sum hCardEach
    _ = (U : ℝ) * ∑ k ∈ Finset.Icc (K₀ + 1) U, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (U : ℝ) * (1 / (K₀ : ℝ)) := mul_le_mul_of_nonneg_left hTel (Nat.cast_nonneg U)
    _ ≤ (U : ℝ) * (2 / z) := mul_le_mul_of_nonneg_left hInvK0 (Nat.cast_nonneg U)
    _ = 2 * (U : ℝ) / z := by ring

def maxPrimeOrZero (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

lemma maxPrimeOrZero_pos_props {n : ℕ} (hn2 : 2 ≤ n) :
    (maxPrimeOrZero n).Prime ∧
    maxPrimeOrZero n ∣ n ∧
    ∀ q ∈ n.primeFactors, q ≤ maxPrimeOrZero n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hEq : maxPrimeOrZero n = n.primeFactors.max' hne := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
  rw [hEq]
  have hmem := Finset.max'_mem n.primeFactors hne
  exact ⟨(Nat.mem_primeFactors.mp hmem).1, (Nat.mem_primeFactors.mp hmem).2.1,
    fun q hq => Finset.le_max' n.primeFactors q hq⟩

lemma maxPrimeOrZero_lt_of_squarefree {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n) :
    maxPrimeOrZero (n / maxPrimeOrZero n) < maxPrimeOrZero n := by
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hnotDvd : ¬ (p ∣ m) := by
    intro hdvd
    have hpp : p * p ∣ n := by
      have : p * p ∣ p * m := mul_dvd_mul_left p hdvd
      rwa [Nat.mul_div_cancel' hpDvd] at this
    exact hpPr.not_isUnit (hsq p hpp)
  by_cases hne : m.primeFactors.Nonempty
  · have hEq : maxPrimeOrZero m = m.primeFactors.max' hne := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
    rw [hEq]
    have hmem := Finset.max'_mem m.primeFactors hne
    have hqPr := (Nat.mem_primeFactors.mp hmem).1
    have hqDvdM := (Nat.mem_primeFactors.mp hmem).2.1
    have hqDvdN : m.primeFactors.max' hne ∣ n := hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd)
    have hle : m.primeFactors.max' hne ≤ p :=
      hmax _ (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdN, by omega⟩)
    have hneP : m.primeFactors.max' hne ≠ p := fun heq => hnotDvd (heq ▸ hqDvdM)
    omega
  · have hEq : maxPrimeOrZero m = 0 := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
    rw [hEq]; exact hpPr.pos

lemma maxPrimeOrZero_mul_prime {m p : ℕ} (hm1 : 1 ≤ m) (hpPr : p.Prime)
    (hgt : maxPrimeOrZero m < p) :
    maxPrimeOrZero (p * m) = p := by
  have hpm2 : 2 ≤ p * m := by nlinarith [hpPr.two_le, hm1]
  have hne : (p * m).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  simp only [maxPrimeOrZero, hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hpPr, dvd_mul_right p m, by omega⟩))
  refine Finset.max'_le _ _ _ fun q hq => ?_
  obtain ⟨hqPr, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqPr.dvd_mul.mp hqDvd with hqp | hqm
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hqPr hpPr).mp hqp)
  · have hneM : m.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hqPr, hqm, by omega⟩⟩
    have hqLe : q ≤ maxPrimeOrZero m := by
      simp only [maxPrimeOrZero, hneM, ↓reduceDIte]
      exact Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hqPr, hqm, by omega⟩)
    omega

lemma apWeightC_mul_coprime (b : ℤ) {q m : ℕ} (_hq1 : 1 ≤ q)
    (hcopQ : Nat.Coprime q b.natAbs) (hcopM : Nat.Coprime m q) :
    ∃ b' : ℤ, Nat.Coprime q b'.natAbs ∧ ∀ p : ℕ, apWeightC b q (p * m) = apWeightC b' q p := by
  let invM : ℤ := Nat.gcdA m q
  have hBez : (m : ℤ) * invM + (q : ℤ) * Nat.gcdB m q = 1 := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hcopM.gcd_eq_one] at h
    simpa [invM] using h.symm
  have hcopInv : Nat.Coprime q invM.natAbs := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    let g := Nat.gcd q invM.natAbs
    have hgq : (g : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hgi : (g : ℤ) ∣ invM := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hg1 : (g : ℤ) ∣ 1 := by
      rw [← hBez]
      exact dvd_add (dvd_mul_of_dvd_right hgi _) (dvd_mul_of_dvd_left hgq _)
    exact Int.natCast_dvd_natCast.mp hg1 |> Nat.eq_one_of_dvd_one
  refine ⟨b * invM, ?_, ?_⟩
  · rw [Int.natAbs_mul]; exact hcopQ.mul_right hcopInv
  · intro p
    dsimp [apWeightC, apWeightR]
    have hDvdIff : ((q : ℤ) ∣ (((p * m : ℕ) : ℤ) - b)) ↔ ((q : ℤ) ∣ ((p : ℤ) - b * invM)) := by
      constructor
      · intro h
        have h1 : (q : ℤ) ∣ (((p * m : ℕ) : ℤ) - b) * invM := dvd_mul_of_dvd_left h invM
        have hEq : (p : ℤ) - b * invM =
            (((p * m : ℕ) : ℤ) - b) * invM + (q : ℤ) * ((p : ℤ) * Nat.gcdB m q) := by
          push_cast
          linear_combination -(p : ℤ) * hBez
        rw [hEq]; exact dvd_add h1 (dvd_mul_right _ _)
      · intro h
        have h1 : (q : ℤ) ∣ ((p : ℤ) - b * invM) * (m : ℤ) := dvd_mul_of_dvd_left h (m : ℤ)
        have hEq : (((p * m : ℕ) : ℤ) - b) =
            ((p : ℤ) - b * invM) * (m : ℤ) - (q : ℤ) * (b * Nat.gcdB m q) := by
          push_cast
          linear_combination b * hBez
        rw [hEq]; exact dvd_sub h1 (dvd_mul_right _ _)
    have hCopIff : Nat.Coprime (p * m) q ↔ Nat.Coprime p q := by
      rw [Nat.coprime_mul_iff_left]; exact and_iff_left hcopM
    push_cast at hDvdIff
    simp only [hDvdIff, hCopIff]

set_option maxHeartbeats 1200000 in
lemma sum_squarefree_rough_maxPrime_split (flag : Bool)
    {L' U' d q : ℕ} {z U_p : ℝ} {b : ℤ} {c_sgn : ℂ} {g α : ℕ → ℂ}
    (hL2 : 2 ≤ L') (hz2 : 2 ≤ z)
    (hAlpha : ∀ n ∈ Finset.Icc L' U', IsRoughGt z n → Squarefree n →
      α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) * (primeFactor flag (maxPrimeOrZero n):ℂ) else 0) :
    (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n),
        α n * apWeightC b q n) =
      ∑ m ∈ (Finset.Icc 1 ⌊(U' : ℝ) / z⌋₊).filter (fun m => Nat.Coprime m d ∧ IsRoughGt z m ∧ Squarefree m),
        c_sgn * g m *
          ∑ p ∈ (Finset.Icc (max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1))))
                            (min ⌊U_p⌋₊ (U' / m))).filter (fun p => p.Prime ∧ ¬ (p ∣ d)),
            (primeFactor flag p:ℂ) * apWeightC b q (p * m) := by
  let S_n := ((Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n)).filter
    (fun n => (maxPrimeOrZero n : ℝ) ≤ U_p)
  let Mset := (Finset.Icc 1 ⌊(U' : ℝ) / z⌋₊).filter (fun m => Nat.Coprime m d ∧ IsRoughGt z m ∧ Squarefree m)
  let Pset : ℕ → Finset ℕ := fun m =>
    (Finset.Icc (max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1))))
                (min ⌊U_p⌋₊ (U' / m))).filter (fun p => p.Prime ∧ ¬ (p ∣ d))
  have hLhsEq :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n),
        α n * apWeightC b q n) =
      ∑ n ∈ S_n, c_sgn * g (n / maxPrimeOrZero n) * ((primeFactor flag (maxPrimeOrZero n):ℂ) * apWeightC b q n) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnI, _, hrough, hsq⟩ := Finset.mem_filter.mp hn
    rw [hAlpha n hnI hrough hsq]
    split_ifs <;> ring
  have hRhsEq :
      (∑ m ∈ Mset, c_sgn * g m * ∑ p ∈ Pset m, (primeFactor flag p:ℂ) * apWeightC b q (p * m)) =
      ∑ mp ∈ Mset.sigma Pset, c_sgn * g mp.1 * ((primeFactor flag mp.2:ℂ) * apWeightC b q (mp.2 * mp.1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  rw [hLhsEq, hRhsEq]
  refine Finset.sum_bij (fun n _ => ⟨n / maxPrimeOrZero n, maxPrimeOrZero n⟩) ?_ ?_ ?_ ?_
  ·
    intro n hn
    obtain ⟨hn1, hpUp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hcop, hrough, hsq⟩ := Finset.mem_filter.mp hn1
    obtain ⟨hnLo, hnHi⟩ := Finset.mem_Icc.mp hnI
    have hn2 : 2 ≤ n := hL2.trans hnLo
    obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
    let p := maxPrimeOrZero n
    let m := n / p
    have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
    have hpGtZ : z < (p : ℝ) := hrough p hpPr hpDvd
    have hmHi : m ≤ ⌊(U' : ℝ) / z⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by linarith)]
      have h1 : (m : ℝ) * z < (m : ℝ) * (p : ℝ) := mul_lt_mul_of_pos_left hpGtZ (by exact_mod_cast hm1)
      have h2 : (m : ℝ) * (p : ℝ) ≤ (U' : ℝ) := by
        have : m * p ≤ U' := by rw [mul_comm, hpm]; exact hnHi
        exact_mod_cast this
      linarith
    have hmCop : Nat.Coprime m d := by
      rw [← hpm] at hcop; exact (Nat.coprime_mul_iff_left.mp hcop).2
    have hmRough : IsRoughGt z m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    have hmSq : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
    have hUp0 : 0 ≤ U_p := le_trans (Nat.cast_nonneg p) hpUp
    have hpLeUp : p ≤ ⌊U_p⌋₊ := Nat.le_floor hpUp
    have hpLeUm : p ≤ U' / m := by
      rw [Nat.le_div_iff_mul_le (by omega), hpm]; exact hnHi
    have hpGe3 : 3 ≤ p := by
      have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz2 hpGtZ
      have : 2 < p := by exact_mod_cast this
      omega
    have hpGeZ : ⌊z⌋₊ + 1 ≤ p := by
      have : (⌊z⌋₊ : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hpGtZ
      have : ⌊z⌋₊ < p := by exact_mod_cast this
      omega
    have hpGeM : maxPrimeOrZero m + 1 ≤ p := maxPrimeOrZero_lt_of_squarefree hn2 hsq
    have hpGeL : (L' - 1) / m + 1 ≤ p := by
      have hlt : (L' - 1) / m < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [hpm]; omega)
      omega
    have hpNotDvd : ¬ (p ∣ d) := by
      rw [← hpm] at hcop
      exact (Nat.Prime.coprime_iff_not_dvd hpPr).mp (Nat.coprime_mul_iff_left.mp hcop).1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmHi⟩, hmCop, hmRough, hmSq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hpGe3 (max_le hpGeZ (max_le hpGeM hpGeL)),
        le_min hpLeUp hpLeUm⟩, hpPr, hpNotDvd⟩⟩
  ·
    intro n₁ h1 n₂ h2 heq
    have h1n : 2 ≤ n₁ := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
    have h2n : 2 ≤ n₂ := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
    have hp1 := (maxPrimeOrZero_pos_props h1n).2.1
    have hp2 := (maxPrimeOrZero_pos_props h2n).2.1
    have hfst : n₁ / maxPrimeOrZero n₁ = n₂ / maxPrimeOrZero n₂ := congrArg Sigma.fst heq
    have hsnd : maxPrimeOrZero n₁ = maxPrimeOrZero n₂ := congrArg Sigma.snd heq
    rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, hfst, hsnd]
  ·
    intro mp hmp
    obtain ⟨hmMem, hpMem⟩ := Finset.mem_sigma.mp hmp
    obtain ⟨hmI, hmCop, hmRough, hmSq⟩ := Finset.mem_filter.mp hmMem
    obtain ⟨hpI, hpPr, hpNotDvd⟩ := Finset.mem_filter.mp hpMem
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpI
    have hpGeZ : ⌊z⌋₊ + 1 ≤ mp.2 := (le_max_left _ _).trans ((le_max_right _ _).trans hpLo)
    have hpGeM : maxPrimeOrZero mp.1 + 1 ≤ mp.2 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpLo))
    have hpGeL : (L' - 1) / mp.1 + 1 ≤ mp.2 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpLo))
    have hpLeUp : mp.2 ≤ ⌊U_p⌋₊ := hpHi.trans (min_le_left _ _)
    have hpLeUm : mp.2 ≤ U' / mp.1 := hpHi.trans (min_le_right _ _)
    have hMaxEq : maxPrimeOrZero (mp.2 * mp.1) = mp.2 :=
      maxPrimeOrZero_mul_prime hm1 hpPr (by omega)
    have hDivEq : (mp.2 * mp.1) / maxPrimeOrZero (mp.2 * mp.1) = mp.1 := by
      rw [hMaxEq, Nat.mul_div_cancel_left _ hpPr.pos]
    have hLo : L' ≤ mp.2 * mp.1 := by
      have hlt : (L' - 1) / mp.1 < mp.2 := by omega
      have hmul := (Nat.div_lt_iff_lt_mul (by omega : 0 < mp.1)).mp hlt
      omega
    have hHi : mp.2 * mp.1 ≤ U' := (Nat.le_div_iff_mul_le (by omega)).mp hpLeUm
    have hCopPM : Nat.Coprime (mp.2 * mp.1) d :=
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hpPr).mpr hpNotDvd, hmCop⟩
    have hGtZ : z < (mp.2 : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (mp.2 : ℝ) := by exact_mod_cast hpGeZ
      linarith [Nat.lt_floor_add_one z]
    have hRoughPM : IsRoughGt z (mp.2 * mp.1) := fun r hr hrd => by
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp]
      · exact hmRough r hr hrm
    have hNotDvdM : ¬ (mp.2 ∣ mp.1) := by
      intro hdvd
      have hneM : mp.1.primeFactors.Nonempty := ⟨mp.2, Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩⟩
      have hle : mp.2 ≤ maxPrimeOrZero mp.1 := by
        simp only [maxPrimeOrZero, hneM, ↓reduceDIte]
        exact Finset.le_max' _ mp.2 (Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩)
      omega
    have hSqPM : Squarefree (mp.2 * mp.1) :=
      (Nat.squarefree_mul ((Nat.Prime.coprime_iff_not_dvd hpPr).mpr hNotDvdM)).mpr ⟨hpPr.squarefree, hmSq⟩
    have hUpLe : (maxPrimeOrZero (mp.2 * mp.1) : ℝ) ≤ U_p := by
      rw [hMaxEq]
      have hUpNn : 0 ≤ U_p := by
        by_contra hlt; push Not at hlt
        have h0 : ⌊U_p⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have : 3 ≤ mp.2 := (le_max_left _ _).trans hpLo
        omega
      exact (Nat.cast_le.mpr hpLeUp).trans (Nat.floor_le hUpNn)
    refine ⟨mp.2 * mp.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hLo, hHi⟩, hCopPM, hRoughPM, hSqPM⟩, hUpLe⟩, ?_⟩
    exact Sigma.ext hDivEq (by simpa [hDivEq] using hMaxEq)
  ·
    intro n hn
    have hn2 : 2 ≤ n := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    have hpDvd := (maxPrimeOrZero_pos_props hn2).2.1
    rw [Nat.mul_div_cancel' hpDvd]

lemma blocked_apWeight {b : ℤ} {q m : ℕ} (hq : q.Coprime b.natAbs)
    (hm : ¬m.Coprime q) (p : ℕ) : apWeightC b q (p*m) = 0 := by
  have h₁ : ¬(p*m).Coprime q := fun h => hm (Nat.coprime_mul_iff_left.mp h).2
  have h₂ : ¬(q:ℤ) ∣ ((p*m:ℕ):ℤ)-b := by
    intro hd
    let g := m.gcd q
    have hg₁ : (g:ℤ) ∣ ((p*m:ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
    have hg₂ : (g:ℤ) ∣ (q:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hg₃ : (g:ℤ) ∣ b := (dvd_sub_right hg₁).mp (hg₂.trans hd)
    have h := Nat.dvd_gcd (Nat.gcd_dvd_right m q) (Int.natCast_dvd.mp hg₃)
    rw [hq.gcd_eq_one] at h
    exact hm (Nat.eq_one_of_dvd_one h)
  rw [apWeightC,apWeightR,ite_eq_right h₂,ite_eq_right h₁,sub_zero,Complex.ofReal_zero]

lemma norm_weight {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (n : ℕ) : ‖apWeightC a q n‖ ≤ 1 := by
  rw [apWeightC,Complex.norm_real,Real.norm_eq_abs]
  exact abs_ap hq a n

lemma z0_power_window (Y : ℝ) :
    ∀ᶠ x : ℝ in atTop, 16 ≤ x ∧ Y ≤ z0Param x ∧ 2 ≤ z0Param x ∧
      Real.log (4*x) ≤ (Real.log (z0Param x))^2 := by
  let V := max 2 Y
  have hv : 2 ≤ V := le_max_left _ _
  have hv' : 0 < V := by linarith
  have hvlog : 0 < Real.log V := Real.log_pos (by linarith)
  have hslow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 6 (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (16:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log V)^2),
    Real.tendsto_log_atTop.eventually hslow] with x hx hL hV hs
  have hx' : 0 < x := by linarith
  let L := Real.log x
  have hL' : 0 < L := by unfold L; linarith
  have hLL : 0 < Real.log L := Real.log_pos (by unfold L; linarith)
  have hz : 0 < z0Param x := Real.rpow_pos_of_pos hx' _
  have he : Real.log (z0Param x) = L/(Real.log L)^3 := by
    rw [z0Param, Real.log_rpow hx']
    unfold L
    ring
  have hfast : 2*L ≤ (Real.log (z0Param x))^2 := by
    rw [he,div_pow,← pow_mul,le_div_iff₀ (by positivity)]
    have h₁ : (Real.log L)^6 ≤ Real.sqrt L := by
      simpa only [L,Real.rpow_ofNat,Real.sqrt_eq_rpow] using hs
    have h₂ : 2*Real.sqrt L ≤ L := by
      have h₃ := Real.sq_sqrt hL'.le
      have h₄ : 4 ≤ L := hL
      nlinarith [Real.sqrt_nonneg L]
    have h₃ : 2*(Real.log L)^6 ≤ L := by linarith
    exact (le_of_eq (by ring : 2*L*(Real.log L)^(3*2) = L*(2*(Real.log L)^6))).trans
      ((mul_le_mul_of_nonneg_left h₃ hL'.le).trans_eq (by ring))
  have hz₁ : V ≤ z0Param x := by
    have hp : 0 < Real.log (z0Param x) := he.symm ▸ (by positivity : 0 < L/(Real.log L)^3)
    rw [← Real.log_le_log_iff hv' hz]
    change (Real.log V)^2 ≤ L at hV
    nlinarith
  have h4 := Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : 4 ≤ x)
  refine ⟨hx,(le_max_right _ _).trans hz₁,hv.trans hz₁,?_⟩
  rw [Real.log_mul (by norm_num) hx'.ne']
  exact (show Real.log 4 + Real.log x ≤ 2*L by unfold L; linarith).trans hfast

def saving (x A : ℝ) := (Real.log (4*x))^(A+2)

structure Window (x A C : ℝ) : Prop where
  hx : 16 ≤ x
  hc : 0 < C
  hz : 2 ≤ z0Param x
  cost : saving x A ≤ z0Param x
  prime : ∀ y : ℝ, z0Param x ≤ y → ∀ (flag : Bool) (a : ℤ) (q d L U : ℕ),
    1 ≤ q → 1 ≤ d → q.Coprime a.natAbs → 1 ≤ L → U ≤ ⌊y⌋₊ →
      ‖sifted flag a q d L U‖ ≤ C*y*(d.divisors.card:ℝ)/saving x A

lemma window_eventually (A : ℝ) (ha : 1 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, Window x A C := by
  let B := 2*(A+2)
  have hB : 0 < B := by unfold B; linarith
  obtain ⟨C,hC,h⟩ := sifted_intervals B hB
  have hl := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow B zero_lt_one
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (h.and hl)
  refine ⟨C,hC,?_⟩
  filter_upwards [z0_power_window Y] with x hh
  obtain ⟨hx,hz,hu,he⟩ := hh
  have hz₀ : 0 < z0Param x := by linarith
  have hm : 0 < Real.log (4*x) := Real.log_pos (by linarith)
  have hl₀ : 0 < Real.log (z0Param x) := Real.log_pos (by linarith)
  have hs (y : ℝ) (hy : z0Param x ≤ y) : saving x A ≤ (Real.log y)^B := by
    apply (Real.rpow_le_rpow hm.le he (by linarith : 0 ≤ A+2)).trans
    rw [← Real.rpow_natCast (Real.log (z0Param x)) 2,← Real.rpow_mul hl₀.le]
    push_cast
    exact Real.rpow_le_rpow hl₀.le (Real.log_le_log hz₀ hy) hB.le
  refine ⟨hx,hC,hu,(hs _ le_rfl).trans (by simpa only [Real.rpow_one] using (hY _ hz).2),?_⟩
  intro y hy flag b q d L U hq hd hb hL hU
  have hy₀ := hz₀.trans_le hy
  apply ((hY y (hz.trans hy)).1 flag b q d L U hq hd hb hL hU).trans
  exact div_le_div_of_nonneg_left (by positivity) (by unfold saving; positivity) (hs y hy)

lemma log_four {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log (4*x) :=
  log_floor_bound (by linarith)

lemma Window.band {x A C N : ℝ} (H : Window x A C) {q d U m : ℕ} {b : ℤ}
    (hN : 3 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) (hb : q.Coprime b.natAbs)
    (hU : U ≤ ⌊2*N⌋₊) (hm : m ∈ Icc 1 ⌊(U:ℝ)/z0Param x⌋₊)
    (flag : Bool) {L W : ℕ} (hl : 1 ≤ L) (hw : W ≤ U/m) :
    ‖∑ p ∈ (Icc L W).filter (fun p => p.Prime ∧ ¬p ∣ d),
      (primeFactor flag p:ℂ) * apWeightC b q (p*m)‖ ≤
        (2*C*N*(d.divisors.card:ℝ)/saving x A)*(1/(m:ℝ)) := by
  have hC := H.hc
  have hx := H.hx
  have hz : 0 < z0Param x := by linarith [H.hz]
  have hlog := log_four hx
  have hp : 0 < Real.log (4*x) := by linarith
  have hN' : 0 < N := by linarith
  have hu := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by positivity : 0 ≤ 2*N))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hm).1
  have hy : z0Param x ≤ 2*N/(m:ℝ) := by
    have h := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity :
      0 ≤ (U:ℝ)/z0Param x))
    rw [le_div_iff₀ hz] at h
    rw [le_div_iff₀ hm',mul_comm]
    exact h.trans hu
  have hw' : W ≤ ⌊2*N/(m:ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hm']
    exact le_trans (by exact_mod_cast ((Nat.mul_le_mul_right m hw).trans (Nat.div_mul_le_self U m)) :
      (W:ℝ)*m ≤ U) hu
  by_cases hm₀ : m.Coprime q
  · obtain ⟨b',hb',he⟩ := apWeightC_mul_coprime b hq hb hm₀
    simp_rw [he]
    exact (H.prime _ hy flag b' q d L W hq hd hb' hl hw').trans_eq (by ring)
  simp only [blocked_apWeight hb hm₀,mul_zero,sum_const_zero,norm_zero]
  unfold saving
  positivity

lemma harmonic_cost {x N : ℝ} (hx : 16 ≤ x) (hn : N ≤ 2*x)
    {S : Finset ℕ} (hs : ∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ 2*N) :
    ∑ n ∈ S, 1/(n:ℝ) ≤ 2*Real.log (4*x) := by
  let V := ⌊4*x⌋₊
  have hv : 1 ≤ V := Nat.le_floor (by push_cast; linarith)
  have hsub : S ⊆ Icc 1 V := by
    intro n h
    obtain ⟨h₁,h₂⟩ := hs n h
    exact mem_Icc.mpr ⟨h₁,Nat.le_floor (by linarith)⟩
  have h₁ := Real.log_le_log (by exact_mod_cast (show 0 < V from hv) : (0:ℝ) < V)
    (Nat.floor_le (by linarith : 0 ≤ 4*x))
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => 1/(n:ℝ)) hsub (fun _ _ _ => by positivity)).trans
  exact (harmonic_le_log_add_one hv).trans (by linarith [log_four hx])

lemma pay_saving {x A N : ℝ} (hx : 16 ≤ x) (ha : 1 < A) (hn : 3 ≤ N) (hu : N ≤ 2*x) :
    1/z0Param x ≤ 1/saving x A → Real.log (4*x)/saving x A ≤ 1/(Real.log N)^A ∧
    1/z0Param x ≤ 1/(Real.log N)^A := by
  intro hz
  have hn' : 0 < N := by linarith
  have h₀ := log_four hx
  have h : 0 < Real.log (4*x) := by linarith
  have h₁ := Real.log_pos (by linarith : 1 < N)
  have hh := Real.rpow_le_rpow h₁.le (Real.log_le_log hn' (by linarith : N ≤ 4*x))
    (by linarith : 0 ≤ A)
  have hs : Real.log (4*x)/saving x A ≤ 1/(Real.log N)^A := by
    unfold saving
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,Real.rpow_add h,
      Real.rpow_two,mul_comm _ ((Real.log N)^A)]
    exact mul_le_mul hh (by nlinarith) h.le (by positivity)
  exact ⟨hs,hz.trans ((div_le_div_of_nonneg_right h₀ (by unfold saving; positivity)).trans hs)⟩

lemma rough_error {x A C N : ℝ} (H : Window x A C) {q d L U : ℕ} (b : ℤ)
    (hN : 3 ≤ N) (hq : 1 ≤ q) (hL : ⌊N⌋₊ < L) (hU : U ≤ ⌊2*N⌋₊)
    {α : ℕ → ℂ} (hα : ∀ n ∈ dyadicIoc N, ‖α n‖ ≤ 2) :
    ‖∑ n ∈ (Icc L U).filter (fun n => n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ ¬Squarefree n),
      α n * apWeightC b q n‖ ≤ 8*N*(1/z0Param x) := by
  let S := (Icc L U).filter fun n => n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ ¬Squarefree n
  have hz := H.hz
  have hsub : S ⊆ (Icc 1 U).filter (fun n => IsRoughGt (z0Param x) n ∧ ¬Squarefree n) := by
    intro n hn
    obtain ⟨hi,_,hr⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₂⟩,hr⟩
  have hh := (Nat.cast_le.mpr (card_le_card hsub)).trans (card_not_squarefree_rough_le hz)
  have hux := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by linarith : 0 ≤ 2*N))
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _n ∈ S, (2:ℝ))
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_weight hq b n)).trans
      (hα n (mem_Ioc.mpr ⟨hL.trans_le h₁,h₂.trans hU⟩))
  rw [sum_const,nsmul_eq_mul]
  have hh' := hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hux (by norm_num : (0:ℝ) ≤ 2)) (by linarith))
  exact (mul_le_mul_of_nonneg_right hh' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma rough_split {x : ℝ} {q d L U : ℕ} (b : ℤ) {α : ℕ → ℂ}
    (hs : RoughSupported (z0Param x) α) :
    (∑ n ∈ (Icc L U).filter (fun n => n.Coprime d), α n * apWeightC b q n) =
      (∑ n ∈ (Icc L U).filter (fun n => n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ Squarefree n),
        α n * apWeightC b q n) +
      (∑ n ∈ (Icc L U).filter (fun n => n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ ¬Squarefree n),
        α n * apWeightC b q n) := by
  have he (n : ℕ) : (if n.Coprime d then α n * apWeightC b q n else 0) =
      (if n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ Squarefree n
        then α n * apWeightC b q n else 0) +
      (if n.Coprime d ∧ IsRoughGt (z0Param x) n ∧ ¬Squarefree n
        then α n * apWeightC b q n else 0) := by
    by_cases h : α n = 0
    · simp [h]
    by_cases h' : Squarefree n <;> simp [h',hs n h]
  simp only [sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun n _ => he n

set_option maxHeartbeats 1000000 in
lemma rough_main (flag : Bool) {x N A C U_p : ℝ} {q d L U : ℕ} {b : ℤ} {α g : ℕ → ℂ} {c : ℂ}
    (H : Window x A C) (ha : 1 < A) (hN : 3 ≤ N) (hu : N ≤ 2*x)
    (hL : ⌊N⌋₊ < L) (hU : U ≤ ⌊2*N⌋₊) (hd : 1 ≤ d) (hq : 1 ≤ q) (hb : q.Coprime b.natAbs)
    (hα : ∀ n ∈ dyadicIoc N, ‖α n‖ ≤ 2) (hg : ∀ m, ‖g m‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hr : RoughSupported (z0Param x) α)
    (hS : ∀ n ∈ dyadicIoc N, IsRoughGt (z0Param x) n → Squarefree n →
      α n = if (maxPrimeOrZero n:ℝ) ≤ U_p then c * g (n / maxPrimeOrZero n) *
        (primeFactor flag (maxPrimeOrZero n):ℂ) else 0) :
    ‖∑ n ∈ (Icc L U).filter (fun n => n.Coprime d), α n * apWeightC b q n‖ ≤
      (4*C+8)*N*(d.divisors.card:ℝ)/(Real.log N)^A := by
  have hl₂ : 2 ≤ L := by
    have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
    omega
  have hS' (n : ℕ) (hn : n ∈ Icc L U) := hS n (mem_Ioc.mpr
    ⟨hL.trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hU⟩)
  have hz : 1 ≤ z0Param x := by linarith [H.hz]
  have hN' : 0 < N := by linarith
  have hc' := H.hc
  have hl₀ : 0 < Real.log (4*x) := by linarith [log_four H.hx]
  have hs₀ : 0 < saving x A := by unfold saving; positivity
  have ht : 1 ≤ (d.divisors.card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd d,by omega⟩⟩)
  obtain ⟨h₁,h₂⟩ := pay_saving H.hx ha hN hu (one_div_le_one_div_of_le hs₀ H.cost)
  let S := (Icc 1 ⌊(U:ℝ)/z0Param x⌋₊).filter fun m =>
    m.Coprime d ∧ IsRoughGt (z0Param x) m ∧ Squarefree m
  have hs (m : ℕ) (hm : m ∈ S) : 1 ≤ m ∧ (m:ℝ) ≤ 2*N := by
    obtain ⟨h,h'⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have hu' := (Nat.cast_le.mpr hU).trans (Nat.floor_le (by positivity : 0 ≤ 2*N))
    have hz' : 0 < z0Param x := by linarith
    exact ⟨h,((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity :
      0 ≤ (U:ℝ)/z0Param x))).trans ((div_le_self (by positivity) hz).trans hu')⟩
  rw [rough_split b hr,sum_squarefree_rough_maxPrime_split flag hl₂ H.hz hS']
  apply (norm_add_le _ _).trans
  apply le_trans (b:=4*C*N*(d.divisors.card:ℝ)*(1/(Real.log N)^A) +
    8*N*(d.divisors.card:ℝ)*(1/(Real.log N)^A)) _ (by exact le_of_eq (by ring))
  refine add_le_add ?_ ((rough_error H b hN hq hL hU hα).trans
    (mul_le_mul (le_mul_of_one_le_right (by positivity) ht) h₂
      (one_div_nonneg.mpr (by linarith)) (by positivity)))
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ m ∈ S, (2*C*N*(d.divisors.card:ℝ)/saving x A)*(1/(m:ℝ)))
  · refine sum_le_sum fun m hm => ?_
    rw [norm_mul,norm_mul]
    have hc₁ := (mul_le_of_le_one_right (norm_nonneg c) (hg m)).trans hc
    apply (mul_le_of_le_one_left (norm_nonneg _) hc₁).trans
    exact H.band hN hq hd hb hU (mem_filter.mp hm).1 flag
      (le_trans (by decide : 1 ≤ 3) (le_max_left _ _)) (min_le_right _ _)
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (harmonic_cost H.hx hu hs)
    (by positivity : 0 ≤ 2*C*N*(d.divisors.card:ℝ)/saving x A)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₁ (by positivity))

lemma trivial_window {N : ℝ} {q d L U : ℕ} (b : ℤ) {α : ℕ → ℂ}
    (hN : 3 ≤ N) (hL : ⌊N⌋₊ < L) (hU : U ≤ ⌊2*N⌋₊) (hq : 1 ≤ q)
    (hα : ∀ n ∈ dyadicIoc N, ‖α n‖ ≤ 2) :
    ‖∑ n ∈ (Icc L U).filter (fun n => n.Coprime d), α n * apWeightC b q n‖ ≤ 4*N := by
  let S := (Icc L U).filter (fun n => n.Coprime d)
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _n ∈ S, (2:ℝ))
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_weight hq b n)).trans
      (hα n (mem_Ioc.mpr ⟨hL.trans_le h₁,h₂.trans hU⟩))
  rw [sum_const,nsmul_eq_mul]
  have hs : S.card ≤ U := by
    have hh := card_filter_le (Icc L U) (fun n => n.Coprime d)
    rw [Nat.card_Icc] at hh
    unfold S
    omega
  have hh := (Nat.cast_le.mpr (hs.trans hU)).trans (Nat.floor_le (by linarith : 0 ≤ 2*N))
  linarith

set_option maxHeartbeats 1000000 in
theorem rough_SW (flag : Bool) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N U_p : ℝ) (c : ℂ) (g α : ℕ → ℂ),
        16 ≤ x → 3 ≤ N → N ≤ 2*x →
        (∀ n ∈ dyadicIoc N, ‖α n‖ ≤ 2) → (∀ m, ‖g m‖ ≤ 1) → ‖c‖ ≤ 1 →
        RoughSupported (z0Param x) α →
        (∀ n ∈ dyadicIoc N, IsRoughGt (z0Param x) n → Squarefree n →
          α n = if (maxPrimeOrZero n:ℝ) ≤ U_p then c * g (n / maxPrimeOrZero n) *
            (primeFactor flag (maxPrimeOrZero n):ℂ) else 0) →
        SiegelWalfiszSubintervalAt 1 C_SW N α := by
  have h (A : ℝ) : ∃ C X : ℝ, 0 < C ∧ 16 ≤ X ∧
      (1 < A → ∀ x, X ≤ x → Window x A C) := by
    by_cases ha : 1 < A
    · obtain ⟨C,hC,h⟩ := window_eventually A ha
      obtain ⟨X,hX⟩ := eventually_atTop.mp h
      exact ⟨C,max 16 X,hC,le_max_left _ _,fun _ x hx => hX x (le_trans (le_max_right _ _) hx)⟩
    exact ⟨1,16,by norm_num,le_rfl,fun h => (ha h).elim⟩
  choose C X hC hX he using h
  refine ⟨fun A => 4*C A+8+4*(Real.log (4*X A))^A,?_,?_⟩
  · intro A
    have hc := hC A
    have hl := Real.log_pos (by linarith [hX A] : 1 < 4*X A)
    positivity
  intro x N U_p c g α _hx hn hu hα hg hc hr hs A ha L U hl hU d q hd hq b hb
  rw [max_self,Real.rpow_one]
  have hn' : 0 < N := by linarith
  have hn₀ := Real.log_pos (by linarith : 1 < N)
  have ht : 1 ≤ (d.divisors.card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd d,by omega⟩⟩)
  have hl₀ := Real.log_pos (by linarith [hX A] : 1 < 4*X A)
  have hC' := hC A
  by_cases hx : X A ≤ x
  · apply (rough_main flag (he A ha _ hx) ha hn hu hl hU hd hq hb hα hg hc hr hs).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn'.le)
      (by positivity)) (by positivity)
  apply (trivial_window b hn hl hU hq hα).trans
  rw [le_div_iff₀ (by positivity)]
  have h₁ := Real.rpow_le_rpow hn₀.le
    (Real.log_le_log hn' (by linarith [hX A] : N ≤ 4*X A)) (by linarith : 0 ≤ A)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) ht)
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hn'.le
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_add_of_nonneg_left (by positivity))

theorem siegelWalfiszSubinterval_of_maxPrime_split
    {ε : ℝ} (_hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N U_p : ℝ) (c_sgn : ℂ) (g α : ℕ → ℂ),
        16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖g m‖ ≤ 1) → ‖c_sgn‖ ≤ 1 →
        RoughSupported (z0Param x) α →
        (∀ n ∈ dyadicIoc N, IsRoughGt (z0Param x) n → Squarefree n →
          α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) else 0) →
        SiegelWalfiszSubintervalAt 1 C_SW N α := by
  obtain ⟨C,hC,h⟩ := rough_SW false
  refine ⟨C,hC,?_⟩
  intro x N U_p c g α hx hN _hN' hU hα hg hc hr hs
  refine h x N U_p c g α hx hN hU (fun n _ => (hα n).trans (by norm_num)) hg hc hr ?_
  intro n hn hR hS
  simpa [primeFactor] using hs n hn hR hS

theorem siegelWalfiszSubinterval_prime
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  refine hMain x N (2 * N) 1 (fun m => if m = 1 then (1 : ℂ) else 0)
    (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by split_ifs <;> simp)
    (fun m => by split_ifs <;> simp)
    (by simp)
    (fun n hn => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hn (by simp [h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2)
    ?_
  intro n hn hrough _
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
  have hpLe2N : (maxPrimeOrZero n : ℝ) ≤ 2 * N := by
    have h1 : maxPrimeOrZero n ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  simp only [hpLe2N, ite_true, one_mul]
  by_cases hnPr : n.Prime
  · have hEqP : maxPrimeOrZero n = n := (Nat.prime_dvd_prime_iff_eq hpPr hnPr).mp hpDvd
    have hgtZ : z0Param x < (n : ℝ) := hrough n hnPr dvd_rfl
    simp [hnPr, hgtZ, hEqP, Nat.div_self (by omega : 0 < n)]
  · have hDivNe1 : n / maxPrimeOrZero n ≠ 1 := by
      intro h1
      have hEq : maxPrimeOrZero n = n := by
        have := Nat.mul_div_cancel' hpDvd; rw [h1, mul_one] at this; exact this
      exact hnPr (hEq ▸ hpPr)
    simp [hnPr, hDivNe1]

theorem siegelWalfiszSubinterval_rough_ge
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N P' : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x → P' ≤ N →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hε
  refine ⟨C_SW, hPos, fun x N P' hx hN3 hNxEps hN2x hP'leN => ?_⟩
  refine hMain x N (2 * N) 1 (fun m => if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (1 : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by split_ifs <;> simp)
    (fun m => by split_ifs <;> simp)
    (by simp)
    (fun n hn => by
      have hcond : IsRoughGt (z0Param x) n ∧ IsRoughGe P' n := by by_contra h; exact hn (by simp [h])
      exact hcond.1)
    ?_
  intro n hn hrough _
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hpLe2N : (p : ℝ) ≤ 2 * N := by
    have h1 : p ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hRoughP'Iff : IsRoughGe P' n ↔ IsRoughGe P' m := by
    constructor
    · exact fun h r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    · intro hM r hr hrd
      rw [← hpm] at hrd
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp
        rw [heq]
        by_cases hmEq1 : m = 1
        · have hpn : p = n := by rw [← hpm, hmEq1, mul_one]
          rw [hpn]
          have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
          linarith [Nat.lt_floor_add_one N]
        · have hm2 : 2 ≤ m := by omega
          let q := m.minFac
          have hqPr : q.Prime := Nat.minFac_prime (by omega)
          have hqDvdM : q ∣ m := Nat.minFac_dvd m
          have hqGeP' : P' ≤ (q : ℝ) := hM q hqPr hqDvdM
          have hqLeP : q ≤ p := hmax q (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
          exact hqGeP'.trans (Nat.cast_le.mpr hqLeP)
      · exact hM r hr hrm
  change (if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0) =
    if (p : ℝ) ≤ 2 * N then 1 * (if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (1 : ℂ) else 0) else 0
  simp only [hpLe2N, ↓reduceIte, one_mul]
  by_cases hMP' : IsRoughGe P' m
  · simp only [hrough, hRoughP'Iff.mpr hMP', hRoughM, hMP', and_self, ↓reduceIte]
  · have hNP' : ¬ IsRoughGe P' n := fun h => hMP' (hRoughP'Iff.mp h)
    simp only [hNP', hMP', and_false, ↓reduceIte]

theorem siegelWalfiszSubinterval_rough_gt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hGe⟩ := siegelWalfiszSubinterval_rough_ge hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  have h := hGe x N 0 hx hN3 hNxEps hN2x (by linarith)
  have hFun : (fun n : ℕ => if IsRoughGt (z0Param x) n ∧ IsRoughGe 0 n then (1 : ℂ) else 0) =
      (fun n : ℕ => if IsRoughGt (z0Param x) n then (1 : ℂ) else 0) := by
    funext n; simp [IsRoughGe]
  rwa [hFun] at h

theorem siegelWalfiszSubinterval_buchstabAlpha
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N z₁ P' : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x → P' ≤ N →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then
            (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hε
  refine ⟨C_SW, hPos, fun x N z₁ P' hx hN3 hNxEps hN2x hP'leN => ?_⟩
  refine hMain x N z₁ (-1)
    (fun m => if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by
      split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one (z0Param x) z₁ n
      · simp)
    (fun m => by
      split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one (z0Param x) z₁ m
      · simp)
    (by simp)
    (fun n hn => by
      have hcond : IsRoughGt (z0Param x) n ∧ IsRoughGe P' n := by by_contra h; exact hn (by simp [h])
      exact hcond.1)
    ?_
  intro n hn hrough hsq
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hSqM : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
  have hRoughP'Iff : IsRoughGe P' n ↔ IsRoughGe P' m := by
    constructor
    · exact fun h r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    · intro hM r hr hrd
      rw [← hpm] at hrd
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp
        rw [heq]
        by_cases hmEq1 : m = 1
        · have hpn : p = n := by rw [← hpm, hmEq1, mul_one]
          rw [hpn]
          have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
          linarith [Nat.lt_floor_add_one N]
        · have hm2 : 2 ≤ m := by omega
          let q := m.minFac
          have hqPr : q.Prime := Nat.minFac_prime (by omega)
          have hqDvdM : q ∣ m := Nat.minFac_dvd m
          have hqGeP' : P' ≤ (q : ℝ) := hM q hqPr hqDvdM
          have hqLeP : q ≤ p := hmax q (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
          exact hqGeP'.trans (Nat.cast_le.mpr hqLeP)
      · exact hM r hr hrm

  have hAlphaEq : (buchstabAlpha (z0Param x) z₁ n : ℂ) =
      if (p : ℝ) ≤ z₁ then (-1 : ℂ) * (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0 := by
    have hAllIff : (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) ↔
        ((p : ℝ) ≤ z₁ ∧ (1 ≤ m ∧ ∀ r ∈ m.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁)) := by
      constructor
      · rintro ⟨_, h⟩
        refine ⟨(h p (Nat.mem_primeFactors.mpr ⟨hpPr, hpDvd, by omega⟩)).2, hm1, fun r hr => ?_⟩
        obtain ⟨hrPr, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
        exact h r (Nat.mem_primeFactors.mpr ⟨hrPr, hrDvd.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
      · rintro ⟨hpZ1, _, _⟩
        refine ⟨by omega, fun r hr => ?_⟩
        obtain ⟨hrPr, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
        exact ⟨hrough r hrPr hrDvd, (Nat.cast_le.mpr (hmax r hr)).trans hpZ1⟩
    have hOmega : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors m + 1 := by
      rw [← hpm, ArithmeticFunction.cardFactors_mul hpPr.ne_zero (by omega : m ≠ 0),
        ArithmeticFunction.cardFactors_apply_prime hpPr, add_comm]
    dsimp [buchstabAlpha]
    by_cases hpZ1 : (p : ℝ) ≤ z₁
    · simp only [hpZ1, ↓reduceIte]
      by_cases hM : 1 ≤ m ∧ ∀ r ∈ m.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁
      · have hN := hAllIff.mpr ⟨hpZ1, hM⟩
        split_ifs
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
          ArithmeticFunction.moebius_apply_of_squarefree hSqM, hOmega, pow_succ]
        push_cast; ring
      · have hN : ¬ (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) :=
          fun h => hM (hAllIff.mp h).2
        simp only [hN, hM, ↓reduceIte]; simp
    · have hN : ¬ (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) :=
        fun h => hpZ1 (hAllIff.mp h).1
      simp only [hpZ1, hN, ↓reduceIte]; simp
  change (if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) =
    if (p : ℝ) ≤ z₁ then (-1 : ℂ) * (if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then
      (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0) else 0
  by_cases hMP' : IsRoughGe P' m
  · have hNP' : IsRoughGe P' n := hRoughP'Iff.mpr hMP'
    simp only [hrough, hNP', hRoughM, hMP', and_self, ↓reduceIte]
    exact hAlphaEq
  · have hNP' : ¬ IsRoughGe P' n := fun h => hMP' (hRoughP'Iff.mp h)
    simp only [hNP', hMP', and_false, ↓reduceIte, mul_zero, ite_self]

theorem siegelWalfiszSubinterval_moebius_rough
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  refine hMain x N (2 * N) (-1)
    (fun m => if IsRoughGt (z0Param x) m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by
      split_ifs
      · rw [Complex.norm_intCast]
        rcases eq_or_ne (ArithmeticFunction.moebius n) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree n := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp)
    (fun m => by
      split_ifs
      · rw [Complex.norm_intCast]
        rcases eq_or_ne (ArithmeticFunction.moebius m) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree m := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp)
    (by simp)
    (fun n hn => by by_contra h; exact hn (by simp [h]))
    ?_
  intro n hn hrough hsq
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hpLe2N : (p : ℝ) ≤ 2 * N := by
    have h1 : p ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hSqM : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
  have hOmega : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors m + 1 := by
    rw [← hpm, ArithmeticFunction.cardFactors_mul hpPr.ne_zero (by omega : m ≠ 0),
      ArithmeticFunction.cardFactors_apply_prime hpPr, add_comm]
  change (if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) =
    if (p : ℝ) ≤ 2 * N then (-1 : ℂ) * (if IsRoughGt (z0Param x) m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) else 0
  simp only [hrough, hpLe2N, hRoughM, ↓reduceIte]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.moebius_apply_of_squarefree hSqM,
    hOmega, pow_succ]
  push_cast; ring

theorem siegelWalfiszSubinterval_vonMangoldt_rough
    {ε : ℝ} (_hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then
            ((ArithmeticFunction.vonMangoldt n / Real.log (2*x):ℝ):ℂ) else 0) := by
  obtain ⟨C,hC,h⟩ := rough_SW true
  refine ⟨C,hC,?_⟩
  intro x N hx hN _hN' hU
  have hlog := log_floor_bound (by linarith : 16 ≤ 2*x)
  have hl : 0 < Real.log (2*x) := by linarith
  have in_box (n : ℕ) (hn : n ∈ dyadicIoc N) : 2 ≤ n ∧ (n:ℝ) ≤ 2*N := by
    have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact ⟨by omega,(Nat.cast_le.mpr h₂).trans (Nat.floor_le (by linarith))⟩
  refine h x N (2*N) ((1/Real.log (2*x):ℝ):ℂ) (fun m => if m=1 then 1 else 0)
    _ hx hN hU ?_ (fun m => by split_ifs <;> simp) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn',hnu⟩ := in_box n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h₁ := Real.log_le_log hp (by nlinarith : (n:ℝ) ≤ (2*x)^2)
    rw [Real.log_pow] at h₁
    push_cast at h₁
    split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl.le),div_le_iff₀ hl]
      exact ArithmeticFunction.vonMangoldt_le_log.trans h₁
    norm_num
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hl,one_mul]
    exact hlog
  · intro n hn
    by_contra h'
    exact hn (by simp [h'])
  intro n hn hr hs
  obtain ⟨hn₂,hnu⟩ := in_box n hn
  obtain ⟨hp,hd,_⟩ := maxPrimeOrZero_pos_props hn₂
  have hle := (Nat.cast_le.mpr (Nat.le_of_dvd (by omega : 0 < n) hd)).trans hnu
  simp only [hr,hle,↓reduceIte]
  by_cases hpr : n.Prime
  · have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    simp only [he,Nat.div_self (by omega : 0 < n),↓reduceIte,primeFactor,
      ArithmeticFunction.vonMangoldt_apply_prime hpr]
    push_cast
    ring
  have h₀ : ArithmeticFunction.vonMangoldt n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpow =>
      hpr (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpow⟩)
  have hne : n/maxPrimeOrZero n ≠ 1 := by
    intro he
    have h₁ := Nat.mul_div_cancel' hd
    rw [he,mul_one] at h₁
    exact hpr (h₁ ▸ hp)
  simp [hne,h₀]

def restrictedConv (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0

lemma divisorBounded_restrictedConv {B₁ B₂ : ℝ} (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    {I₁ I₂ : Finset ℕ} (hI1 : ∀ k ∈ I₁, 1 ≤ k) (hI2 : ∀ m ∈ I₂, 1 ≤ m)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₁ α) (hβ : DivisorBounded B₂ β) :
    DivisorBounded (B₁ + B₂ + 1) (restrictedConv I₁ I₂ α β) := by
  intro n hn1
  dsimp [restrictedConv]
  have hPairEq :
      (∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0) =
      ∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), α k * β (n / k) := by
    calc
      (∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0)
          = ∑ k ∈ I₁, (if k ∣ n ∧ n / k ∈ I₂ then α k * β (n / k) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := hI1 k hk
        by_cases hcond : k ∣ n ∧ n / k ∈ I₂
        · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (n / k)]
          · simp only [Nat.mul_div_cancel' hcond.1, ↓reduceIte]
          · intro m _ hne
            have : k * m ≠ n := fun hkm => hne (by rw [← hkm, Nat.mul_div_cancel_left m (by omega)])
            simp [this]
          · intro hnot; exact (hnot hcond.2).elim
        · split_ifs
          refine Finset.sum_eq_zero fun m hm => ?_
          have : k * m ≠ n := fun hkm => hcond ⟨⟨m, hkm.symm⟩, by rwa [← hkm, Nat.mul_div_cancel_left m (by omega)]⟩
          simp [this]
      _ = _ := (Finset.sum_filter _ _).symm
  rw [hPairEq]
  have hSub : I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂) ⊆ n.divisors := fun k hk =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2.1, by omega⟩
  have hEach : ∀ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂),
      ‖α k * β (n / k)‖ ≤ (n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂ := by
    intro k hk
    obtain ⟨hkI1, hkDvd, hnkI2⟩ := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := hI1 k hkI1
    have hnk1 : 1 ≤ n / k := hI2 (n / k) hnkI2
    have hdivK : (k.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hkDvd))
    have hdivNK : ((n / k).divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hkDvd)))
    rw [norm_mul]
    exact mul_le_mul ((hα k hk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hdivK hB1))
      ((hβ (n / k) hnk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hdivNK hB2))
      (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdivPos : (0 : ℝ) < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
  calc
    ‖∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), α k * β (n / k)‖
        ≤ ∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), ‖α k * β (n / k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) :=
      Finset.sum_le_sum hEach
    _ = ((I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂)).card : ℝ) * ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) := by
      simp
    _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) (by positivity)
    _ = (n.divisors.card : ℝ) ^ (B₁ + B₂ + 1) := by
      rw [Real.rpow_add hdivPos, Real.rpow_add hdivPos, Real.rpow_one]; ring

lemma roughSupported_restrictedConv {z : ℝ} {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ}
    (hα : RoughSupported z α) (hβ : RoughSupported z β) :
    RoughSupported z (restrictedConv I₁ I₂ α β) := by
  intro n hne
  have hex : ∃ k ∈ I₁, ∃ m ∈ I₂, k * m = n ∧ α k * β m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    dsimp [restrictedConv]
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m hm => ?_
    split_ifs with hkm
    · exact hall k hk m hm hkm
    · rfl
  obtain ⟨k, _, m, _, rfl, hkmNe⟩ := hex
  have hαNe : α k ≠ 0 := left_ne_zero_of_mul hkmNe
  have hβNe : β m ≠ 0 := right_ne_zero_of_mul hkmNe
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with hpk | hpm
  · exact hα k hαNe p hp hpk
  · exact hβ m hβNe p hp hpm

/- In contrast to splitting at q ≤ z, the row vanishes exactly when
the second factor is not invertible. The prime and rough functions
are therefore convolved at every q with one bound. -/
set_option maxHeartbeats 2200000 in
theorem siegelWalfiszSubinterval_convolve
    {ε B₁ B₂ c₂ : ℝ} {C_SW₁ : ℝ → ℝ}
    (hε : 0 < ε) (_hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hc2 : 0 < c₂)
    (hCSW1 : ∀ A, 1 < A → 0 < C_SW₁ A) :
    ∃ C_SW₂ : ℝ → ℝ, (∀ A, 0 < C_SW₂ A) ∧
      ∀ (x K M N : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (α β : ℕ → ℂ),
        16 ≤ x → 3 ≤ K → 1 ≤ M → 3 ≤ N →
        x ^ ε ≤ K → K ≤ 2 * x → M ≤ 2 * x → x ^ ε ≤ N → N ≤ 2 * x → K * M ≤ c₂ * N →
        ⌊K⌋₊ < L₁ → U₁ ≤ ⌊2 * K⌋₊ → 1 ≤ L₂ → U₂ ≤ ⌊2 * M⌋₊ →
        DivisorBounded B₁ α → DivisorBounded B₂ β →
        RoughSupported (z0Param x) α → RoughSupported (z0Param x) β →
        SiegelWalfiszSubintervalAt B₁ C_SW₁ K α →
        SiegelWalfiszSubintervalAt (B₁ + B₂ + 1) C_SW₂ N
          (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β) := by
  let k₂ : ℕ := ⌈B₂⌉₊
  let Btot : ℝ := B₁ + B₂ + 1
  let A_up : ℝ → ℝ := fun A => max A 1 + (2 ^ k₂ : ℝ) + 2
  let C_big : ℝ → ℝ := fun A =>
    2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)
  have hCSW2pos : ∀ A, 0 < C_big A := by
    intro A
    have hA1 : 1 < A_up A := by dsimp [A_up]; linarith [le_max_right A 1,
      show (0 : ℝ) ≤ (2 ^ k₂ : ℝ) by positivity]
    have h1 := hCSW1 (A_up A) hA1
    dsimp [C_big]
    positivity
  refine ⟨C_big, hCSW2pos, ?_⟩
  intro x K M N L₁ U₁ L₂ U₂ α β hx16 hK3 hM1 hN3 hKxEps _hK2x hM2x _hNxEps hN2x hKMc2 hL1 hU1 hL2 hU2 _hDivα hDivβ _hRα hRβ hSWα
    A hA1 L' U' hL' hU' d q hd1 hq1 b hcopQ
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogNge1 : 1 ≤ Real.log N := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hN3)
    rwa [Real.log_exp] at h2
  have hlog4xGe1 : 1 ≤ Real.log (4 * x) :=
    hlogNge1.trans (Real.log_le_log (by linarith) (by linarith))
  have hLogNle4x : Real.log N ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
  let Mset := (Finset.Icc L₂ U₂).filter (fun m => Nat.Coprime m d ∧ IsRoughGt (z0Param x) m)
  have hSwapEq :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
        restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n) =
      ∑ m ∈ Mset, β m *
        ∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
          α k * apWeightC b q (k * m) := by

    have h1 :
        (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n) =
        ∑ m ∈ Finset.Icc L₂ U₂, ∑ k ∈ Finset.Icc L₁ U₁,
          if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
            α k * β m * apWeightC b q (k * m)
          else 0 := by
      dsimp [restrictedConv]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      have hSw2 : (∑ k ∈ Finset.Icc L₁ U₁, ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
            ∑ m ∈ Finset.Icc L₂ U₂, if k * m = n then α k * β m * apWeightC b q n else 0) =
          ∑ k ∈ Finset.Icc L₁ U₁, ∑ m ∈ Finset.Icc L₂ U₂,
            ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
              if k * m = n then α k * β m * apWeightC b q n else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSw2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_ite_eq]
    rw [h1]
    have hFilterM :
        (∑ m ∈ Finset.Icc L₂ U₂, ∑ k ∈ Finset.Icc L₁ U₁,
          if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
            α k * β m * apWeightC b q (k * m)
          else 0) =
        ∑ m ∈ Mset, ∑ k ∈ Finset.Icc L₁ U₁,
          if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
            α k * β m * apWeightC b q (k * m)
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hmem
      · have hcop : Nat.Coprime m d := (Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp hmem).2).2
        have hβ0 : β m = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hm, hcop, hRβ m hne⟩)
        rw [hβ0, mul_zero, zero_mul]
      · rfl
    rw [hFilterM]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, hmCop, _⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := hL2.trans (Finset.mem_Icc.mp hmI).1
    have hL'1 : 1 ≤ L' := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); omega
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hSetEq : (Finset.Icc L₁ U₁).filter (fun k => k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d)) =
        (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff, Nat.coprime_mul_iff_left]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, ⟨hkmLo, hkmHi⟩, hkCop, _⟩
        have hlo : (L' - 1) / m + 1 ≤ k := by
          have hlt : (L' - 1) / m < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          omega
        have hhi : k ≤ U' / m := (Nat.le_div_iff_mul_le (by omega)).mpr hkmHi
        exact ⟨⟨⟨hk1, hlo⟩, ⟨hk2, hhi⟩⟩, hkCop⟩
      · rintro ⟨⟨⟨hk1, hlo⟩, ⟨hk2, hhi⟩⟩, hkCop⟩
        have hkmLo : L' ≤ k * m := by
          have hlt : (L' - 1) / m < k := by omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hlt
          omega
        have hkmHi : k * m ≤ U' := (Nat.le_div_iff_mul_le (by omega)).mp hhi
        exact ⟨⟨hk1, hk2⟩, ⟨hkmLo, hkmHi⟩, hkCop, hmCop⟩
    rw [hSetEq]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hSwapEq]
  have hAupGt1 : 1 < A_up A := by
    dsimp [A_up]; linarith [le_max_right A 1, show (0 : ℝ) ≤ (2 ^ k₂ : ℝ) by positivity]
  have hEachM : ∀ m ∈ Mset,
      ‖β m * ∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
          α k * apWeightC b q (k * m)‖ ≤
      ((m.divisors.card : ℝ) ^ k₂) *
        (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) := by
    intro m hm
    obtain ⟨hmI, _, _⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := hL2.trans (Finset.mem_Icc.mp hmI).1
    have hβBd : ‖β m‖ ≤ ((m.divisors.card : ℝ) ^ k₂) := by
      have hd1' : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
      calc ‖β m‖ ≤ (m.divisors.card : ℝ) ^ B₂ := hDivβ m hm1
        _ ≤ (m.divisors.card : ℝ) ^ (k₂ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1' (Nat.le_ceil B₂)
        _ = (m.divisors.card : ℝ) ^ k₂ := Real.rpow_natCast _ k₂
    have hInBd : ‖∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
          α k * apWeightC b q (k * m)‖ ≤
        C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A) := by
      by_cases hcopMQ : Nat.Coprime m q
      · obtain ⟨b', hcopB', hApEq⟩ := apWeightC_mul_coprime b hq1 hcopQ hcopMQ
        simp_rw [hApEq]
        exact hSWα (A_up A) hAupGt1 _ _ (lt_of_lt_of_le hL1 (le_max_left _ _))
          ((min_le_left _ _).trans hU1) d q hd1 hq1 b' hcopB'
      simp only [blocked_apWeight hcopQ hcopMQ,mul_zero,sum_const_zero,norm_zero]
      have hc := hCSW1 (A_up A) hAupGt1
      have hl := Real.log_pos (by linarith : 1 < K)
      positivity
    rw [norm_mul]
    exact mul_le_mul hβBd hInBd (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) k₂)

  have hMsum : (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) ≤
      2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂) := by
    have hFl1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hSub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨hL2.trans hlo, hhi.trans hU2⟩
    have hbd := sum_divisors_pow_le_log k₂ hFl1
    have hFlLe : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
    have hLogM : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ 2 * Real.log (4 * x) := by
      have h1 : Real.log (⌊2 * M⌋₊ : ℝ) ≤ Real.log (4 * x) :=
        Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (by linarith))
      linarith
    have hLogNn : 0 ≤ Real.log (⌊2 * M⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
    have hPow := pow_le_pow_left₀ hLogNn hLogM (2 ^ k₂)
    rw [mul_pow] at hPow
    calc
      (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂))
          ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ k₂) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ k₂) := hbd
      _ ≤ (2 * M) * ((2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) :=
        mul_le_mul hFlLe hPow (by positivity) (by linarith)
      _ = 2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂) := by ring
  have hLogKge : (ε / 2) * Real.log (4 * x) ≤ Real.log K := by
    have h1 : ε * Real.log x ≤ Real.log K := by
      have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) ε) hKxEps
      rwa [Real.log_rpow (by linarith)] at this
    have h2 : Real.log (4 * x) ≤ 2 * Real.log x := by
      calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith only [hx16])
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    nlinarith only [h1, h2, hε]
  have hLogKpos : 0 < Real.log K := Real.log_pos (by linarith)
  have hLogKpow : (ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A) ≤ (Real.log K) ^ (A_up A) := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hLogKge (by linarith)
  have hInvLogK : (1 : ℝ) / (Real.log K) ^ (A_up A) ≤ (2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A) := by
    have h1 : (1 : ℝ) / (Real.log K) ^ (A_up A) ≤
        1 / ((ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A)) :=
      one_div_le_one_div_of_le (by positivity) hLogKpow
    have hInv : ((ε / 2) ^ (A_up A))⁻¹ = (2 / ε) ^ (A_up A) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    calc
      _ ≤ 1 / ((ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A)) := h1
      _ = ((ε / 2) ^ (A_up A))⁻¹ / (Real.log (4 * x)) ^ (A_up A) := by
        rw [one_div, mul_inv, ← div_eq_mul_inv]
      _ = (2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A) := by rw [hInv]
  have hLogRatio : (Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A) ≤ 1 / (Real.log N) ^ A := by
    rw [← Real.rpow_natCast (Real.log (4 * x)) (2 ^ k₂),
      div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hlogNpos A), one_mul]
    calc
      (Real.log (4 * x)) ^ ((2 ^ k₂ : ℕ) : ℝ) * (Real.log N) ^ A
          ≤ (Real.log (4 * x)) ^ ((2 ^ k₂ : ℕ) : ℝ) * (Real.log (4 * x)) ^ A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogNpos.le hLogNle4x (by linarith)) (by positivity)
      _ = (Real.log (4 * x)) ^ (((2 ^ k₂ : ℕ) : ℝ) + A) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ (Real.log (4 * x)) ^ (A_up A) := by
        refine Real.rpow_le_rpow_of_exponent_le hlog4xGe1 ?_
        dsimp [A_up]; push_cast; linarith [le_max_left A 1]
  have hDivMono : (d.divisors.card : ℝ) ^ (max B₁ 1) ≤ (d.divisors.card : ℝ) ^ (max Btot 1) :=
    Real.rpow_le_rpow_of_exponent_le hdiv1 (max_le_max_right 1 (by dsimp [Btot]; linarith))
  have hCSW1pos : 0 < C_SW₁ (A_up A) := hCSW1 (A_up A) hAupGt1
  have hSumNorm := (norm_sum_le _ _).trans (Finset.sum_le_sum hEachM)
  rw [← Finset.sum_mul] at hSumNorm
  have hMain :
      (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) *
        (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) ≤
      C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A := by
    have hStep1 :
        (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) *
          (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) ≤
        (2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) *
          (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max Btot 1) *
            ((2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A))) := by
      refine mul_le_mul hMsum ?_ (by positivity) (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hDivMono (by positivity)) hInvLogK (by positivity) (by positivity)
    have hEq1 :
        (2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) *
          (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max Btot 1) *
            ((2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A))) =
        (2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * (K * M) *
          (d.divisors.card : ℝ) ^ (max Btot 1) *
          ((Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A)) := by ring
    rw [hEq1] at hStep1
    have hKMsub : (2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * (K * M) ≤
        (2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * N := by
      have := mul_le_mul_of_nonneg_left hKMc2
        (show 0 ≤ 2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) by positivity)
      linarith [show 2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) * (c₂ * N) =
        2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) * N by ring]
    have hCbigLe : 2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) ≤ C_big A :=
      le_rfl
    calc
      _ ≤ (2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * N *
            (d.divisors.card : ℝ) ^ (max Btot 1) *
            ((Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A)) :=
        hStep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKMsub (by positivity)) (by positivity))
      _ ≤ C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) * (1 / (Real.log N) ^ A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbigLe (by linarith)) (by positivity))
          hLogRatio (by positivity) (by positivity)
      _ = C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A := by ring
  exact hSumNorm.trans hMain

end
end MaynardReduction.RoughWindows
