import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepBuchstab
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.LargeFactors

/- Small Type II: dyadic bilinear engine and diagonal exceptions.
Adapted finite combinatorics from Meredith2328, Goldbach commit
10ed3398bc0117481174ea2782e043bb1e15d31a, SmallTypeIIPart1,
SmallTypeIIPart2 and SmallTypeII. The local proof uses private AP
weights, the unconditional rough SW windows and the private two-scale
dispersion statements. -/
namespace MaynardReduction.TypePrep
open Finset Filter TripleBoxes TripleDispersion TripleBDH RoughWindows
open scoped BigOperators Classical
noncomputable section

lemma bilinearDisc_eq_sum_restrictedConv {a : ℤ} {q X : ℕ} {M N : ℝ} {α β : ℕ → ℂ}
    (_hM : 0 ≤ M) (_hN : 0 ≤ N) (hX : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ X) :
    bilinearDisc a q M N α β =
      ∑ r ∈ Finset.Icc 1 X, restrictedConv (dyadicIoc M) (dyadicIoc N) β α r * apWeightC a q r := by
  refine Eq.trans ?_ (sum_mul_eq_sum_restrictedConv (w:=apWeightC a q) ?_)
  · unfold bilinearDisc
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [mul_comm (α n) (β m)]
  · intro m hm n hn
    exact mem_Icc.mpr ⟨Nat.mul_pos ((Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1)
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1),
      (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans hX⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma smallTypeII_range2_single_q_le
    {a : ℤ} {ε A_triv B₀ c₁ c₂ C_f2 x N M Q₁ Q₂ Q : ℝ} {X_f : ℕ} {C_SW : ℝ → ℝ} {α β f : ℕ → ℂ}
    (hε : 0 < ε) (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (hQmin : Q₁ * Q₂ ≤ Q) (hQmax : Q ≤ 2 * Q₁ * Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hN3 : 3 ≤ N) (hNgeE : x ^ internalEps ε ≤ N)
    (h2le : (2 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hQltHalf : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * internalEps ε) * N ^ ((1 : ℝ) / 2))
    (hNleOverlap : N ≤ x ^ ((5 : ℝ) / 6 - 6 * internalEps ε) / (Q₁ * Q₂) ^ ((4 : ℝ) / 3))
    (hBilEq : ∀ q : ℕ, bilinearDisc a q M N α β = ∑ r ∈ Finset.Icc 1 X_f, f r * apWeightC a q r)
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β)
    (hRoughα : RoughSupported (z0Param x) α) (hSWα : SiegelWalfiszAt B₀ C_SW N α)
    (hF2 : ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x → (1 : ℝ) / 2 ≤ Q₁ → 1 ≤ Q₂ → 3 ≤ N → 1 ≤ M →
      x ^ ((1 : ℝ) / 2 - internalEps ε) ≤ Q₁ * Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
      c₁ * x ≤ N * M → N * M ≤ c₂ * x →
      x ^ internalEps ε * Q₁ < N →
      N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * internalEps ε) →
      N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * internalEps ε) →
      N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * internalEps ε) →
      Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * internalEps ε) * N ^ ((1 : ℝ) / 2) →
      ∀ (α β : ℕ → ℂ), DivisorBounded B₀ α → DivisorBounded B₀ β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt B₀ C_SW N α →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
          C_f2 * x / (Real.log x) ^ A_triv) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ‖∑ r ∈ Finset.Icc 1 X_f, f r * apWeightC a q r‖) ≤
    C_f2 * x / (Real.log x) ^ A_triv := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith
  have hHalfQ_lo : x ^ ((1 : ℝ) / 2 - ε₁) ≤ (1 / 2) * Q := by
    calc
      x ^ ((1 : ℝ) / 2 - ε₁) = x ^ ((1 : ℝ) / 2 - ε₁ / 2) / x ^ (ε₁ / 2) := by
        rw [← Real.rpow_sub hxPos]; congr 1; ring
      _ ≤ (Q₁ * Q₂) / 2 := div_le_div₀ (by positivity) hQlo (by norm_num) h2le
      _ ≤ (1 / 2) * Q := by linarith only [hQmin]
  have hHalfQ_hi : (1 / 2) * Q ≤ x ^ ((11 : ℝ) / 21) :=
    (show (1 / 2) * Q ≤ Q₁ * Q₂ by linarith only [hQmax]).trans hQprod11
  have hQ1ltN : x ^ ε₁ * (1 / 2) < N := by
    have h1 : x ^ ε₁ * (1 / 2) < x ^ ε₁ * 1 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    linarith only [h1, hNgeE]
  have hHalfQ_lt : (1 / 2) * Q < x ^ ((1 : ℝ) / 2 - 2 * ε₁) * N ^ ((1 : ℝ) / 2) :=
    (show (1 / 2) * Q ≤ Q₁ * Q₂ by linarith only [hQmax]).trans_lt hQltHalf
  have hN3Q4 : N ^ 3 * (Q₁ * Q₂) ^ 4 ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) := by
    have h1 : N ^ 3 ≤ (x ^ ((5 : ℝ) / 6 - 6 * ε₁) / (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hNleOverlap 3
    have hEq : (x ^ ((5 : ℝ) / 6 - 6 * ε₁) / (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 =
        x ^ ((5 : ℝ) / 2 - 18 * ε₁) / (Q₁ * Q₂) ^ 4 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ _) 3, ← Real.rpow_natCast ((Q₁ * Q₂) ^ _) 3,
        ← Real.rpow_mul hxPos.le, ← Real.rpow_mul (by positivity)]
      have e1 : ((5 : ℝ) / 6 - 6 * ε₁) * ((3 : ℕ) : ℝ) = (5 : ℝ) / 2 - 18 * ε₁ := by push_cast; ring
      have e2 : ((4 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by push_cast; ring
      rw [e1, e2, Real.rpow_natCast]
    rw [hEq, le_div_iff₀ (by positivity)] at h1; exact h1
  have hQ2_A : N ^ 6 * ((1 : ℝ) / 2) ^ 3 * Q ^ 2 < x ^ (2 - 15 * ε₁) := by
    have hStep : N ^ 6 * (Q₁ * Q₂) ^ 2 ≤ x ^ (2 - 33 * ε₁) := by
      have hSq : (N ^ 3 * (Q₁ * Q₂) ^ 4) ^ 2 ≤ (x ^ ((5 : ℝ) / 2 - 18 * ε₁)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hN3Q4 2
      have hQ6 : x ^ (3 - 3 * ε₁) ≤ (Q₁ * Q₂) ^ 6 := by
        calc x ^ (3 - 3 * ε₁) = (x ^ ((1 : ℝ) / 2 - ε₁ / 2)) ^ 6 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          _ ≤ (Q₁ * Q₂) ^ 6 := pow_le_pow_left₀ (by positivity) hQlo 6
      have hEq1 : (N ^ 3 * (Q₁ * Q₂) ^ 4) ^ 2 = (N ^ 6 * (Q₁ * Q₂) ^ 2) * (Q₁ * Q₂) ^ 6 := by ring
      have hEq2 : (x ^ ((5 : ℝ) / 2 - 18 * ε₁)) ^ 2 = x ^ (5 - 36 * ε₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
      rw [hEq1, hEq2] at hSq
      have hDiv' : N ^ 6 * (Q₁ * Q₂) ^ 2 ≤ x ^ (5 - 36 * ε₁) / (Q₁ * Q₂) ^ 6 :=
        (le_div_iff₀ (by positivity)).mpr hSq
      exact hDiv'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hQ6).trans_eq
        (by rw [← Real.rpow_sub hxPos]; congr 1; ring))
    have hQsq : Q ^ 2 ≤ 4 * (Q₁ * Q₂) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hQmax 2
      linarith only [this, show (2 * Q₁ * Q₂) ^ 2 = 4 * (Q₁ * Q₂) ^ 2 by ring]
    have hHalf : N ^ 6 * ((1 : ℝ) / 2) ^ 3 * Q ^ 2 ≤ (1 / 2) * (N ^ 6 * (Q₁ * Q₂) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hQsq (show 0 ≤ N ^ 6 * ((1 : ℝ) / 2) ^ 3 by positivity)
      linarith only [h1, show N ^ 6 * ((1 : ℝ) / 2) ^ 3 * (4 * (Q₁ * Q₂) ^ 2) =
        (1 / 2) * (N ^ 6 * (Q₁ * Q₂) ^ 2) by ring]
    calc
      _ ≤ (1 / 2) * x ^ (2 - 33 * ε₁) := hHalf.trans (mul_le_mul_of_nonneg_left hStep (by norm_num))
      _ < 1 * x ^ (2 - 33 * ε₁) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = x ^ (2 - 33 * ε₁) := one_mul _
      _ ≤ x ^ (2 - 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])
  have hQ2_B : N ^ 3 * ((1 : ℝ) / 2) ^ 3 * Q ^ 3 < x ^ (2 - 15 * ε₁) := by
    have hProd : N ^ 3 * ((1 : ℝ) / 2) ^ 3 * Q ^ 3 ≤ N ^ 3 * (Q₁ * Q₂) ^ 3 := by
      have h1 : ((1 : ℝ) / 2) * Q ≤ Q₁ * Q₂ := by linarith only [hQmax]
      have h3 := pow_le_pow_left₀ (by linarith) h1 3
      rw [mul_pow] at h3
      have h2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ N ^ 3 by positivity)
      linarith only [h2, show N ^ 3 * (((1 : ℝ) / 2) ^ 3 * Q ^ 3) = N ^ 3 * ((1 : ℝ) / 2) ^ 3 * Q ^ 3 by ring]
    have hDiv' : N ^ 3 * (Q₁ * Q₂) ^ 3 ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) / (Q₁ * Q₂) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hN3Q4, show N ^ 3 * (Q₁ * Q₂) ^ 3 * (Q₁ * Q₂) = N ^ 3 * (Q₁ * Q₂) ^ 4 by ring]
    calc
      _ ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) / (Q₁ * Q₂) := hProd.trans hDiv'
      _ ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) / x ^ ((1 : ℝ) / 2 - ε₁ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hQlo
      _ = x ^ (2 - (35 / 2) * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
      _ < x ^ (2 - 15 * ε₁) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith only [hε1Pos])
  have hQ2_C : N ^ 3 * ((1 : ℝ) / 2) ^ 3 * Q ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε₁) := by
    have hQ4 : Q ^ 4 ≤ 16 * (Q₁ * Q₂) ^ 4 := by
      have := pow_le_pow_left₀ (by linarith) hQmax 4
      linarith only [this, show (2 * Q₁ * Q₂) ^ 4 = 16 * (Q₁ * Q₂) ^ 4 by ring]
    have hStep : N ^ 3 * ((1 : ℝ) / 2) ^ 3 * Q ^ 4 ≤ 2 * (N ^ 3 * (Q₁ * Q₂) ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left hQ4 (show 0 ≤ N ^ 3 * ((1 : ℝ) / 2) ^ 3 by positivity)
      linarith only [h1, show N ^ 3 * ((1 : ℝ) / 2) ^ 3 * (16 * (Q₁ * Q₂) ^ 4) =
        2 * (N ^ 3 * (Q₁ * Q₂) ^ 4) by ring]
    calc
      _ ≤ 2 * x ^ ((5 : ℝ) / 2 - 18 * ε₁) := hStep.trans (mul_le_mul_of_nonneg_left hN3Q4 (by norm_num))
      _ ≤ x ^ (ε₁ / 2) * x ^ ((5 : ℝ) / 2 - 18 * ε₁) := mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = x ^ ((5 : ℝ) / 2 - (35 / 2) * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      _ < x ^ ((5 : ℝ) / 2 - 15 * ε₁) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith only [hε1Pos])
  have hFouv := hF2 x N M ((1 : ℝ) / 2) Q hx16 le_rfl (by nlinarith only [hQ1, hQ2, hQmin])
    hN3 hM1 hHalfQ_lo hHalfQ_hi hNMlo hNMhi hQ1ltN hQ2_A hQ2_B hQ2_C hHalfQ_lt
    α β hDivα hDivβ hRoughα hSWα
  have hFilt1 : (dyadicIoc ((1 : ℝ) / 2)).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) = {1} := by
    rw [dyadicIoc_half_eq_singleton]
    ext q₁; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Nat.coprime_one_left _⟩⟩
  rw [hFilt1, Finset.sum_singleton] at hFouv
  simpa only [one_mul, hBilEq] using hFouv

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma smallTypeII_range2_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_f2 C_div x N M Q₁ Q₂ : ℝ} {C_SW : ℝ → ℝ} {α β : ℕ → ℂ}
    (hε : 0 < ε) (hB0 : 1 ≤ B₀)
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hQ7_4 : Q₁ ^ 7 * Q₂ ^ 4 < x ^ ((7 : ℝ) / 3 - (175 / 3) * ε))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hN3 : 3 ≤ N) (hNgeE : x ^ internalEps ε ≤ N) (hNleQ1 : N ≤ x ^ internalEps ε * Q₁)
    (h2le : (2 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hQltHalf : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * internalEps ε) * N ^ ((1 : ℝ) / 2))
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β)
    (hRoughα : RoughSupported (z0Param x) α) (hSWα : SiegelWalfiszAt B₀ C_SW N α)
    (hF2 : ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x → (1 : ℝ) / 2 ≤ Q₁ → 1 ≤ Q₂ → 3 ≤ N → 1 ≤ M →
      x ^ ((1 : ℝ) / 2 - internalEps ε) ≤ Q₁ * Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
      c₁ * x ≤ N * M → N * M ≤ c₂ * x →
      x ^ internalEps ε * Q₁ < N →
      N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * internalEps ε) →
      N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * internalEps ε) →
      N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * internalEps ε) →
      Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * internalEps ε) * N ^ ((1 : ℝ) / 2) →
      ∀ (α β : ℕ → ℂ), DivisorBounded B₀ α → DivisorBounded B₀ β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt B₀ C_SW N α →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
          C_f2 * x / (Real.log x) ^ (2 * A + ((2 ^ (2 * ⌈B₀ + B₀ + 1⌉₊) + 40 : ℕ) : ℝ)))
    (hDiv : ∀ (x Q : ℝ) (X : ℕ) (f : ℕ → ℂ), 16 ≤ x → 1 ≤ Q → Q ≤ x ^ ((3 : ℝ) / 4) →
      X ≤ ⌊4 * c₂ * x⌋₊ → DivisorBounded (B₀ + B₀ + 1) f →
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
        C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀ + B₀ + 1⌉₊) + 40)) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
      2 * (C_f2 + C_div) * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith
  let B_f : ℝ := B₀ + B₀ + 1
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_triv : ℝ := 2 * A + (D_div : ℝ)
  let X_f : ℕ := ⌊4 * c₂ * x⌋₊
  let f : ℕ → ℂ := restrictedConv (dyadicIoc M) (dyadicIoc N) β α
  have hXprod : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ X_f := by
    apply Nat.le_floor
    have h1 : ((⌊2 * M⌋₊ * ⌊2 * N⌋₊ : ℕ) : ℝ) ≤ (2 * M) * (2 * N) := by
      rw [Nat.cast_mul]; exact mul_le_mul (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith))
        (Nat.cast_nonneg _) (by linarith)
    linarith only [h1, hNMhi]
  have hBilEq : ∀ q : ℕ, bilinearDisc a q M N α β = ∑ r ∈ Finset.Icc 1 X_f, f r * apWeightC a q r :=
    fun q => bilinearDisc_eq_sum_restrictedConv (by linarith) (by linarith) hXprod
  have hDivF : DivisorBounded B_f f :=
    divisorBounded_restrictedConv (by linarith) (by linarith)
      (fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega)
      (fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega) hDivβ hDivα
  have hNleOverlap : N ≤ x ^ ((5 : ℝ) / 6 - 6 * ε₁) / (Q₁ * Q₂) ^ ((4 : ℝ) / 3) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : (N * (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) := by
      have hStep : (N * (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 ≤ x ^ (3 * ε₁) * (Q₁ ^ 7 * Q₂ ^ 4) := by
        have h1 : N ^ 3 ≤ x ^ (3 * ε₁) * Q₁ ^ 3 := by
          calc N ^ 3 ≤ (x ^ ε₁ * Q₁) ^ 3 := pow_le_pow_left₀ (by linarith) hNleQ1 3
            _ = (x ^ ε₁) ^ 3 * Q₁ ^ 3 := mul_pow _ _ _
            _ = x ^ (3 * ε₁) * Q₁ ^ 3 := by
              rw [← Real.rpow_natCast (x ^ ε₁) 3, ← Real.rpow_mul hxPos.le]; congr 2; push_cast; ring
        have h2 : ((Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 = Q₁ ^ 4 * Q₂ ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : ((4 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast, mul_pow]
        rw [mul_pow, h2]
        calc N ^ 3 * (Q₁ ^ 4 * Q₂ ^ 4) ≤ (x ^ (3 * ε₁) * Q₁ ^ 3) * (Q₁ ^ 4 * Q₂ ^ 4) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = x ^ (3 * ε₁) * (Q₁ ^ 7 * Q₂ ^ 4) := by ring
      calc
        (N * (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3
            ≤ x ^ (3 * ε₁) * (Q₁ ^ 7 * Q₂ ^ 4) := hStep
        _ ≤ x ^ (3 * ε₁) * x ^ ((7 : ℝ) / 3 - (175 / 3) * ε) :=
          mul_le_mul_of_nonneg_left hQ7_4.le (by positivity)
        _ = x ^ ((7 : ℝ) / 3 + 3 * ε₁ - (175 / 3) * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((5 : ℝ) / 2 - 18 * ε₁) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε, hε1Le])
    by_contra hgt; push Not at hgt
    have h3gt : (x ^ ((5 : ℝ) / 6 - 6 * ε₁)) ^ 3 < (N * (Q₁ * Q₂) ^ ((4 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have hEqR : (x ^ ((5 : ℝ) / 6 - 6 * ε₁)) ^ 3 = x ^ ((5 : ℝ) / 2 - 18 * ε₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
    rw [hEqR] at h3gt; linarith only [h3, h3gt]
  have h2Qle34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := by
    calc
      2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
      _ ≤ x ^ (ε₁ / 2) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2le hQprod11 (by positivity) (by positivity)
      _ = x ^ (ε₁ / 2 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
      _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
  have hQ12le34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := (by nlinarith only [hQ1, hQ2] : Q₁ * Q₂ ≤ 2 * Q₁ * Q₂).trans h2Qle34
  have hS1 := smallTypeII_range2_single_q_le (A_triv := A_triv) (C_SW := C_SW) hε hx16 hQ1 hQ2
    le_rfl (by nlinarith only [hQ1, hQ2]) hQlo hQprod11 hM1 hNMlo hNMhi hN3 hNgeE h2le hQltHalf
    hNleOverlap hBilEq hDivα hDivβ hRoughα hSWα hF2
  have hS2 := smallTypeII_range2_single_q_le (A_triv := A_triv) (C_SW := C_SW) hε hx16 hQ1 hQ2
    (by nlinarith only [hQ1, hQ2]) le_rfl hQlo hQprod11 hM1 hNMlo hNMhi hN3 hNgeE h2le hQltHalf
    hNleOverlap hBilEq hDivα hDivβ hRoughα hSWα hF2
  have hD1 := hDiv x (Q₁ * Q₂) X_f f hx16 (by nlinarith only [hQ1, hQ2]) hQ12le34 le_rfl hDivF
  have hD2 := hDiv x (2 * Q₁ * Q₂) X_f f hx16 (by nlinarith only [hQ1, hQ2]) h2Qle34 le_rfl hDivF
  have hBridge := sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) hx16 hQ1 hQ2 hS1 hS2 hD1 hD2
  simpa only [← hBilEq] using hBridge

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma smallTypeII_small_x_le
    {a : ℤ} {ε A B₀ c₂ X₀ x N M Q₁ Q₂ : ℝ} {α β : ℕ → ℂ}
    (hε : 0 < ε) (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hM1 : 1 ≤ M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N)
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
      (32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * ⌈B₀⌉₊)) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨_, hε1Le, _⟩ := internalEps_props hε
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have h11 : x ^ ((11 : ℝ) / 21) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans (hQprod11.trans h11)
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans (hQprod11.trans h11)
  have hNge1 : 1 ≤ N := by
    have hDen : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
      calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ (x ^ ((11 : ℝ) / 21)) ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hQprod11 (by norm_num)
        _ = x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_mul hxPos.le]; norm_num
    have h1' : (1 : ℝ) ≤ x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hDen.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le]))
    exact h1'.trans hNlo
  have hMle : 2 * M ≤ 4 * c₂ * X₀ := by
    have h1 : M ≤ N * M := by nlinarith only [hM1, hNge1]
    nlinarith only [h1, hNMhi, hc2, hxLt, hxPos]
  have hNle : 2 * N ≤ 4 * c₂ * X₀ := by
    have h1 : N ≤ N * M := by nlinarith only [hM1, hNge1]
    nlinarith only [h1, hNMhi, hc2, hxLt, hxPos]
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤ 8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hDivBd : ∀ {f : ℕ → ℂ}, DivisorBounded B₀ f → ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) ≤ 4 * c₂ * X₀ →
        ‖f n‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by
      intro f hf n hn1 hnLe
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have hTauLe : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
        have hSub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
      calc ‖f n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hf n hn1
        _ ≤ (n.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (n.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hTauLe, hnLe]) k₀
    have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
      have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    have hCardN : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
      have hSub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    dsimp [bilinearDisc]
    calc
      ‖∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, α n * β m * apWeightC a (q₁ * q₂) (m * n)‖
          ≤ ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n * β m * apWeightC a (q₁ * q₂) (m * n)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _m ∈ dyadicIoc M, ∑ _n ∈ dyadicIoc N, (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hmBd : (m : ℝ) ≤ 4 * c₂ * X₀ :=
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans hMle
        have hnBd : (n : ℝ) ≤ 4 * c₂ * X₀ :=
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))).trans hNle
        rw [norm_mul, norm_mul]
        have h1 := hDivBd hDivα hn1 hnBd
        have h2 := hDivBd hDivβ hm1 hmBd
        have h3 := hAp2 (m * n)
        calc
          ‖α n‖ * ‖β m‖ * ‖apWeightC a (q₁ * q₂) (m * n)‖
              ≤ ((4 * c₂ * X₀ + 1) ^ k₀ * (4 * c₂ * X₀ + 1) ^ k₀) * 2 :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
          _ = 2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by rw [mul_comm _ 2, ← pow_add, ← two_mul]
      _ = ((dyadicIoc M).card : ℝ) * ((dyadicIoc N).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by simp [mul_assoc]
      _ ≤ (2 * M) * (2 * N) * (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCardM hCardN (Nat.cast_nonneg _) (by linarith)) (by positivity)
      _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
      _ ≤ 8 * (c₂ * x) * (4 * c₂ * X₀ + 1) ^ (2 * k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNMhi (by norm_num)) (by positivity)
      _ = 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
  have hCardQ2 : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
    intro Q hQ hQle
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀))) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ2 Q₁ hQ1 hQ1leX) (hCardQ2 Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc
    (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀))) * (Real.log x) ^ A
        = 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * x * (Real.log x) ^ A := by ring
    _ ≤ 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
theorem smallTypeII_of_fouvry_smallDivisor
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} (C_SW : ℝ → ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N →
        N ≤ 8 * z1Param x ε →
        ∀ (α β : ℕ → ℂ),
          DivisorBounded B₀ α → DivisorBounded B₀ β →
          RoughSupported (z0Param x) α →
          SiegelWalfiszAt B₀ C_SW N α →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
            C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, h100ε1⟩ := internalEps_props hε
  have hε1_1000 : ε₁ ≤ (1 : ℝ) / 1000 := hε1Le.trans (by norm_num)
  let B_f : ℝ := B₀ + B₀ + 1
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_triv : ℝ := 2 * A + (D_div : ℝ)
  have hAtrivPos : 0 < A_triv := by dsimp [A_triv]; positivity

  obtain ⟨C_f1, hCf1Pos, hF1⟩ := hFouvry a ha ε₁ A B₀ c₁ c₂ C_SW hε1Pos hε1_1000 hA hB0 hc1 hc12
  obtain ⟨C_f2, hCf2Pos, hF2⟩ := hFouvry a ha ε₁ A_triv B₀ c₁ c₂ C_SW hε1Pos hε1_1000 hAtrivPos hB0 hc1 hc12
  obtain ⟨C_sd, hCsdPos, hSD⟩ := hSmallDiv a ha ε₁ A B₀ c₁ c₂ C_SW hε1Pos hε1_1000 hA hB0 hc1 hc12
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 4 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)

  let X₀ : ℝ := max 100 (max ((8 : ℝ) ^ (2 / ε₁)) ((3 : ℝ) ^ (100 : ℝ)))
  have hX0_100 : 100 ≤ X₀ := le_max_left _ _
  have hX0Pos : 0 < X₀ := by linarith
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := max C_f1 (max (2 * (C_f2 + C_div)) C_sd)
  let C_small : ℝ :=
    32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := lt_of_lt_of_le hCf1Pos (le_max_left _ _)
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x N M Q₁ Q₂ hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi α β hDivα hDivβ hRoughα hSWα
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hQprodLt, hQ23_31, hQ3_2, hQ3_4, hQ7_4⟩ := maynardModuliRegion_smallTypeII_bounds hx16 hReg
  obtain ⟨hQ1, hQ2, hCons1, hCons2, hCons3⟩ := hReg
  have hQ1Pos : 0 < Q₁ := by linarith
  have hQ2Pos : 0 < Q₂ := by linarith
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    hQprodLt.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  by_cases hxBig : X₀ ≤ x
  · have h8le : (8 : ℝ) ≤ x ^ (ε₁ / 2) := by
      have h1 : (8 : ℝ) ^ (2 / ε₁) ≤ x := (le_max_left _ _).trans ((le_max_right 100 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ε₁ / 2 by linarith)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at h2
      have hExp : (2 / ε₁) * (ε₁ / 2) = 1 := by dsimp [ε₁]; field_simp [hε1Pos.ne']
      rwa [hExp, Real.rpow_one] at h2
    have h2le : (2 : ℝ) ≤ x ^ (ε₁ / 2) := (by norm_num : (2 : ℝ) ≤ 8).trans h8le
    have h3le : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
      have h1 : (3 : ℝ) ^ (100 : ℝ) ≤ x := (le_max_right _ _).trans ((le_max_right 100 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h2
      norm_num at h2; exact h2

    have hNge100 : x ^ ((1 : ℝ) / 100) ≤ N := by
      have hDen : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
        calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
            ≤ (x ^ ((11 : ℝ) / 21)) ^ ((15 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) hQprod11 (by norm_num)
          _ = x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_mul hxPos.le]; norm_num
      have h1 : x ^ ((1 : ℝ) / 56 - 25 * ε₁) ≤ x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        calc
          x ^ ((1 : ℝ) / 56 - 25 * ε₁) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
              ≤ x ^ ((1 : ℝ) / 56 - 25 * ε₁) * x ^ ((55 : ℝ) / 56) :=
            mul_le_mul_of_nonneg_left hDen (by positivity)
          _ = x ^ (1 - 25 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans
        (h1.trans hNlo)
    have hN3 : 3 ≤ N := h3le.trans hNge100
    have hNge2e : x ^ (2 * ε₁) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans hNge100
    have hNgeE : x ^ ε₁ ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])).trans hNge2e

    have hNhi6 : N ≤ x ^ ((1 : ℝ) / 7 + 6 * ε₁) := by
      calc N ≤ 8 * x ^ ((1 : ℝ) / 7 + 5 * ε₁) := hNhi
        _ ≤ x ^ (ε₁ / 2) * x ^ ((1 : ℝ) / 7 + 5 * ε₁) := mul_le_mul_of_nonneg_right h8le (by positivity)
        _ = x ^ ((1 : ℝ) / 7 + (11 / 2) * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 7 + 6 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])

    by_cases hR3 : N ≤ (Q₁ * Q₂) ^ 2 / x ^ (1 - 4 * ε₁)
    ·
      have hSwapSum :
          (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) M N α β‖) =
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ‖bilinearDisc a (q₂ * q₁) M N α β‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
      rw [hSwapSum]
      have hCondA : N ^ 6 * Q₂ ^ 7 * Q₁ ^ 8 < x ^ (4 - 13 * ε₁) := by
        have hN6 : N ^ 6 ≤ ((Q₁ * Q₂) ^ 2 / x ^ (1 - 4 * ε₁)) ^ 6 :=
          pow_le_pow_left₀ (by linarith) hR3 6
        have hEq : ((Q₁ * Q₂) ^ 2 / x ^ (1 - 4 * ε₁)) ^ 6 * Q₂ ^ 7 * Q₁ ^ 8 =
            (Q₁ ^ 20 * Q₂ ^ 19) / x ^ (6 - 24 * ε₁) := by
          rw [div_pow, ← Real.rpow_natCast (x ^ (1 - 4 * ε₁)) 6, ← Real.rpow_mul hxPos.le]
          have : (1 - 4 * ε₁) * (6 : ℕ) = 6 - 24 * ε₁ := by push_cast; ring
          rw [this]; ring
        calc
          N ^ 6 * Q₂ ^ 7 * Q₁ ^ 8
              ≤ ((Q₁ * Q₂) ^ 2 / x ^ (1 - 4 * ε₁)) ^ 6 * Q₂ ^ 7 * Q₁ ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN6 (by positivity)) (by positivity)
          _ = (Q₁ ^ 20 * Q₂ ^ 19) / x ^ (6 - 24 * ε₁) := hEq
          _ < x ^ (10 - 100 * ε) / x ^ (6 - 24 * ε₁) :=
            div_lt_div_of_pos_right hCons3 (Real.rpow_pos_of_pos hxPos _)
          _ = x ^ (4 - 100 * ε + 24 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
          _ ≤ x ^ (4 - 13 * ε₁) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
      have hCondB : Q₂ ^ 2 * Q₁ < x ^ (1 - 7 * ε₁) * N := by
        have h1 : (Q₂ ^ 2 * Q₁) ^ 8 * (Q₁ * Q₂) ^ 15 = Q₁ ^ 23 * Q₂ ^ 31 := by ring
        have h8lt : (Q₂ ^ 2 * Q₁) ^ 8 < (x ^ (1 - 7 * ε₁) * (x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))) ^ 8 := by
          have hRhs : (x ^ (1 - 7 * ε₁) * (x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))) ^ 8 =
              x ^ (16 - 256 * ε₁) / (Q₁ * Q₂) ^ 15 := by
            rw [mul_pow, div_pow, ← Real.rpow_natCast (x ^ (1 - 7 * ε₁)) 8,
              ← Real.rpow_natCast (x ^ (1 - 25 * ε₁)) 8,
              ← Real.rpow_natCast ((Q₁ * Q₂) ^ ((15 : ℝ) / 8)) 8,
              ← Real.rpow_mul hxPos.le, ← Real.rpow_mul hxPos.le,
              ← Real.rpow_mul (by positivity)]
            have hE1 : (1 - 7 * ε₁) * ((8 : ℕ) : ℝ) = 8 - 56 * ε₁ := by push_cast; ring
            have hE2 : (1 - 25 * ε₁) * ((8 : ℕ) : ℝ) = 8 - 200 * ε₁ := by push_cast; ring
            have hE3 : ((15 : ℝ) / 8) * ((8 : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by push_cast; ring
            rw [hE1, hE2, hE3, Real.rpow_natCast, mul_div_assoc', ← Real.rpow_add hxPos]
            congr 2; ring
          rw [hRhs, lt_div_iff₀ (by positivity), h1]
          exact hQ23_31.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Le, hε1Pos]))
        have hBaseLt : Q₂ ^ 2 * Q₁ < x ^ (1 - 7 * ε₁) * (x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 8) h8lt
        exact hBaseLt.trans_le (mul_le_mul_of_nonneg_left hNlo (by positivity))
      have hBound := hSD x N M Q₂ Q₁ hx16 (by linarith) (by linarith) hN3 hM1 hNgeE
        (by rw [mul_comm]; exact hQlo) (by rw [mul_comm]; exact hQprod11) hNMlo hNMhi hCondA hCondB α β hDivα hDivβ hRoughα hSWα
      have hC : C_sd ≤ max C_big C_small :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      exact hBound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hxPos.le) (by positivity))
    ·
      have hNgtQ2 : (Q₁ * Q₂) ^ 2 / x ^ (1 - 4 * ε₁) < N := lt_of_not_ge hR3
      have hQltHalf : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * ε₁) * N ^ ((1 : ℝ) / 2) := by
        have h1 : (Q₁ * Q₂) ^ 2 < x ^ (1 - 4 * ε₁) * N :=
          ((div_lt_iff₀ (by positivity)).mp hNgtQ2).trans_eq (mul_comm _ _)
        have h2 := Real.sqrt_lt_sqrt (by positivity) h1
        rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hxPos.le] at h2
        convert h2 using 2; congr 1; ring
      by_cases hR1 : x ^ ε₁ * Q₁ < N
      ·
        have hF_A : N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * ε₁) := by
          have hN6 : N ^ 6 ≤ x ^ ((6 : ℝ) / 7 + 36 * ε₁) := by
            calc N ^ 6 ≤ (x ^ ((1 : ℝ) / 7 + 6 * ε₁)) ^ 6 := pow_le_pow_left₀ (by linarith) hNhi6 6
              _ = x ^ ((6 : ℝ) / 7 + 36 * ε₁) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          calc
            N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 = N ^ 6 * (Q₁ ^ 3 * Q₂ ^ 2) := by ring
            _ < x ^ ((6 : ℝ) / 7 + 36 * ε₁) * x ^ ((19 : ℝ) / 17 - (700 / 17) * ε) :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hN6 hQ3_2 (by positivity) (by positivity)
            _ = x ^ ((6 : ℝ) / 7 + 19 / 17 + 36 * ε₁ - (700 / 17) * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x ^ (2 - 15 * ε₁) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
        have hF_B : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * ε₁) := by
          have hN3' : N ^ 3 ≤ x ^ ((3 : ℝ) / 7 + 18 * ε₁) := by
            calc N ^ 3 ≤ (x ^ ((1 : ℝ) / 7 + 6 * ε₁)) ^ 3 := pow_le_pow_left₀ (by linarith) hNhi6 3
              _ = x ^ ((3 : ℝ) / 7 + 18 * ε₁) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          have hQ3 : (Q₁ * Q₂) ^ 3 < x ^ ((33 : ℝ) / 21 - (600 / 21) * ε) := by
            calc (Q₁ * Q₂) ^ 3 < (x ^ ((11 : ℝ) / 21 - (200 / 21) * ε)) ^ 3 :=
                  pow_lt_pow_left₀ hQprodLt (by positivity) (by norm_num)
              _ = x ^ ((33 : ℝ) / 21 - (600 / 21) * ε) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          calc
            N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 = N ^ 3 * (Q₁ * Q₂) ^ 3 := by ring
            _ < x ^ ((3 : ℝ) / 7 + 18 * ε₁) * x ^ ((33 : ℝ) / 21 - (600 / 21) * ε) :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hN3' hQ3 (by positivity) (by positivity)
            _ = x ^ (2 + 18 * ε₁ - (600 / 21) * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x ^ (2 - 15 * ε₁) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
        have hF_C : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε₁) := by
          have hN3' : N ^ 3 ≤ x ^ ((3 : ℝ) / 7 + 18 * ε₁) := by
            calc N ^ 3 ≤ (x ^ ((1 : ℝ) / 7 + 6 * ε₁)) ^ 3 := pow_le_pow_left₀ (by linarith) hNhi6 3
              _ = x ^ ((3 : ℝ) / 7 + 18 * ε₁) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          calc
            N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 = N ^ 3 * (Q₁ ^ 3 * Q₂ ^ 4) := by ring
            _ < x ^ ((3 : ℝ) / 7 + 18 * ε₁) * x ^ ((35 : ℝ) / 17 - (2900 / 17) * ε) :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hN3' hQ3_4 (by positivity) (by positivity)
            _ = x ^ ((3 : ℝ) / 7 + 35 / 17 + 18 * ε₁ - (2900 / 17) * ε) := by rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x ^ ((5 : ℝ) / 2 - 15 * ε₁) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [h100ε1, hε1Pos])
        have hBound := hF1 x N M Q₁ Q₂ hx16 (by linarith) hQ2 hN3 hM1
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])).trans hQlo)
          hQprod11 hNMlo hNMhi hR1 hF_A hF_B hF_C hQltHalf α β hDivα hDivβ hRoughα hSWα
        have hC : C_f1 ≤ max C_big C_small := (le_max_left _ _).trans (le_max_left _ _)
        exact hBound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hxPos.le) (by positivity))
      ·
        have hBridge := smallTypeII_range2_le (C_SW := C_SW) hε hB0 hx16 hQ1 hQ2 hQlo hQprod11 hQ7_4
          hM1 hNMlo hNMhi hN3 hNgeE (le_of_not_gt hR1) h2le hQltHalf hDivα hDivβ hRoughα hSWα hF2 hDiv
        have hC : 2 * (C_f2 + C_div) ≤ max C_big C_small :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
        exact hBridge.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hxPos.le) (by positivity))
  ·
    have hSmall := smallTypeII_small_x_le (a := a) (ε := ε) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hε hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQprod11 hM1 hNMhi hNlo hDivα hDivβ
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
lemma h5SmallTypeII_bilinear_dyadic_split_smallTypeII
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x N_S N_T Q₁ Q₂ : ℝ} {k_S k_T : ℕ}
    {C_SW : ℝ → ℝ} {f_S f_T : ℕ → ℂ}
    (hx16 : 16 ≤ x)
    (hkS : 1 ≤ k_S) (hkS3 : k_S ≤ 3) (hkT : 1 ≤ k_T) (hkT4 : k_T ≤ 4)
    (hNSpos : 0 ≤ N_S) (hNT1 : 1 ≤ N_T)
    (hNMlo : c₁ * x ≤ N_S * N_T) (hNMhi : N_S * N_T ≤ c₂ * x)
    (hNlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N_S)
    (hNhi : N_S ≤ 2 * z1Param x ε)
    (hSWS : ∀ j ∈ Finset.range k_S, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ j * N_S) f_S)
    (hSmallII : ∀ (N' M' : ℝ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' →
      N' ≤ 8 * z1Param x ε →
      SiegelWalfiszAt B₀ C_SW N' f_S →
      ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' f_S f_T‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
          ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
            f_S r * f_T s * apWeightC a (q₁ * q₂) (r * s)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  have hSplit : ∀ q : ℕ,
      (∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
        ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
          f_S r * f_T s * apWeightC a q (r * s)) =
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        bilinearDisc a q ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T := by
    intro q
    rw [Ioc_pow2_eq_biUnion_dyadicIoc hNSpos k_S,
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 hNSpos k_S)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) k_T]
    have hIn : ∀ r ∈ dyadicIoc ((2 : ℝ) ^ j * N_S),
        (∑ s ∈ (Finset.range k_T).biUnion (fun i => dyadicIoc ((2 : ℝ) ^ i * N_T)),
          f_S r * f_T s * apWeightC a q (r * s)) =
        ∑ i ∈ Finset.range k_T, ∑ s ∈ dyadicIoc ((2 : ℝ) ^ i * N_T),
          f_S r * f_T s * apWeightC a q (r * s) := fun _ _ =>
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) k_T)
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [bilinearDisc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Nat.mul_comm r s]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
        ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
          f_S r * f_T s * apWeightC a (q₁ * q₂) (r * s)‖ ≤
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := fun q₁ q₂ => by
    rw [hSplit]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwap :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
            ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖) =
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := by
    calc
      _ = ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ j ∈ Finset.range k_S, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ∑ i ∈ Finset.range k_T,
                ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range k_S, ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ i ∈ Finset.range k_T, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hEachJI : ∀ j ∈ Finset.range k_S, ∀ i ∈ Finset.range k_T,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖) ≤
      C_st * x / (Real.log x) ^ A := by
    intro j hj i hi
    have hjLt : j < k_S := Finset.mem_range.mp hj
    have hiLt : i < k_T := Finset.mem_range.mp hi
    have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have h2jLe4 : (2 : ℝ) ^ j ≤ 4 := by
      have : j ≤ 2 := by omega
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num)
    have h2iLe8 : (2 : ℝ) ^ i ≤ 8 := by
      have : i ≤ 3 := by omega
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num)
    have hProdGe : c₁ * x ≤ ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) := by
      have h1 : N_S * N_T ≤ ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) := by
        have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ i := by nlinarith only [h2jGe1, h2iGe1]
        have hnn : 0 ≤ N_S * N_T := mul_nonneg hNSpos (by linarith)
        nlinarith only [h21, hnn]
      linarith only [hNMlo, h1]
    have hProdLe : ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) ≤ 32 * c₂ * x := by
      have h232 : (2 : ℝ) ^ j * (2 : ℝ) ^ i ≤ 32 := by nlinarith only [h2jLe4, h2iLe8, h2jGe1, h2iGe1]
      have h1 : ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) ≤ 32 * (N_S * N_T) := by
        have hnn : 0 ≤ N_S * N_T := mul_nonneg hNSpos (by linarith)
        nlinarith only [h232, hnn]
      linarith only [h1, hNMhi]
    have hM'1 : 1 ≤ (2 : ℝ) ^ i * N_T := by nlinarith only [h2iGe1, hNT1]
    have hN'lo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ (2 : ℝ) ^ j * N_S :=
      hNlo.trans (by nlinarith only [h2jGe1, hNSpos])
    have hN'hi : (2 : ℝ) ^ j * N_S ≤ 8 * z1Param x ε := by
      have h1 : (2 : ℝ) ^ j * N_S ≤ 4 * (2 * z1Param x ε) :=
        mul_le_mul h2jLe4 hNhi hNSpos (by norm_num)
      linarith only [h1]
    exact hSmallII ((2 : ℝ) ^ j * N_S) ((2 : ℝ) ^ i * N_T) hM'1 hProdGe hProdLe hN'lo hN'hi (hSWS j hj)
  have hCnn : 0 ≤ C_st * x / (Real.log x) ^ A := by
    by_cases hC0 : 0 ≤ C_st
    · exact div_nonneg (mul_nonneg hC0 (by linarith)) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A)
    · have h0 := hEachJI 0 (Finset.mem_range.mpr (by omega)) 0 (Finset.mem_range.mpr (by omega))
      exact le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) h0
  calc
    _ ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ :=
      Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂
    _ = ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := hSwap
    _ ≤ ∑ _j ∈ Finset.range k_S, ∑ _i ∈ Finset.range k_T, (C_st * x / (Real.log x) ^ A) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => hEachJI j hj i hi
    _ = (k_S : ℝ) * (k_T : ℝ) * (C_st * x / (Real.log x) ^ A) := by simp [mul_assoc]
    _ ≤ 12 * (C_st * x / (Real.log x) ^ A) := by
      have hk12 : (k_S : ℝ) * (k_T : ℝ) ≤ 12 := by
        have h1 : (k_S : ℝ) ≤ 3 := by exact_mod_cast hkS3
        have h2 : (k_T : ℝ) ≤ 4 := by exact_mod_cast hkT4
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) k_S, Nat.cast_nonneg (α := ℝ) k_T]
      exact mul_le_mul_of_nonneg_right hk12 hCnn
    _ = 12 * C_st * x / (Real.log x) ^ A := by ring

private lemma card_five_tuple_fiber_le {I_D I_E I_P I_M I_N : Finset ℕ} {r : ℕ} (hr1 : 1 ≤ r) :
    ((((I_D ×ˢ I_E) ×ˢ I_P) ×ˢ (I_M ×ˢ I_N)).filter
      (fun t => t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2 = r)).card ≤
      r.divisors.card ^ 4 := by
  let S := (((I_D ×ˢ I_E) ×ˢ I_P) ×ˢ (I_M ×ˢ I_N)).filter
    (fun t => t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2 = r)
  let φ : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ((ℕ × ℕ) × ℕ) × ℕ := fun t => (((t.1.1.1, t.1.1.2), t.1.2), t.2.1)
  have hInj : Set.InjOn φ (S : Set _) := by
    rintro ⟨⟨⟨d₁, e₁⟩, p₁⟩, ⟨m₁, n₁⟩⟩ h1 ⟨⟨⟨d₂, e₂⟩, p₂⟩, ⟨m₂, n₂⟩⟩ h2 heq
    dsimp only [φ] at heq
    have hd : d₁ = d₂ := congrArg (fun z => z.1.1.1) heq
    have he : e₁ = e₂ := congrArg (fun z => z.1.1.2) heq
    have hp : p₁ = p₂ := congrArg (fun z => z.1.2) heq
    have hm : m₁ = m₂ := congrArg (fun z => z.2) heq
    subst hd; subst he; subst hp; subst hm
    have hprod1 : d₁ * e₁ * p₁ * m₁ * n₁ = r := (Finset.mem_filter.mp h1).2
    have hprod2 : d₁ * e₁ * p₁ * m₁ * n₂ = r := (Finset.mem_filter.mp h2).2
    have hpos : 0 < d₁ * e₁ * p₁ * m₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hprod1; omega
    have hn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hpos (hprod1.trans hprod2.symm)
    subst hn; rfl
  have hSub : S.image φ ⊆ ((r.divisors ×ˢ r.divisors) ×ˢ r.divisors) ×ˢ r.divisors := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hprod : t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2 = r := (Finset.mem_filter.mp ht).2
    have hr0 : r ≠ 0 := by omega
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨⟨t.1.1.2 * t.1.2 * t.2.1 * t.2.2, by rw [← hprod]; ring⟩, hr0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨t.1.1.1 * t.1.2 * t.2.1 * t.2.2, by rw [← hprod]; ring⟩, hr0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨t.1.1.1 * t.1.1.2 * t.2.1 * t.2.2, by rw [← hprod]; ring⟩, hr0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨t.1.1.1 * t.1.1.2 * t.1.2 * t.2.2, by rw [← hprod]; ring⟩, hr0⟩
  calc
    S.card = (S.image φ).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (((r.divisors ×ˢ r.divisors) ×ˢ r.divisors) ×ˢ r.divisors).card := Finset.card_le_card hSub
    _ = r.divisors.card ^ 4 := by simp [Finset.card_product]; ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_bad_set_card_le
    {x D E P M N c₂ : ℝ} {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N E_J : ℕ} {strictD : Bool}
    (hx16 : 16 ≤ x) (hEJ1 : 1 ≤ E_J) (hc2 : 0 < c₂)
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hProdLe : D * E * P * M * N ≤ c₂ * x)
    (hPbig : (2 : ℝ) * (Real.log x) ^ E_J ≤ P)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊) :
    let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
    let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
    let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
    let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
    let Bad_all :=
      ((((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
          (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N))).filter (fun t =>
        let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
        (RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) ∧
        ¬ (condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2))
    (Bad_all.card : ℝ) ≤ 1000 * c₂ * x / (Real.log x) ^ E_J := by
  intro J step P_j condD Bad_all
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hJge1 : 1 ≤ J := Nat.le_floor (one_le_pow₀ (by linarith))
  have hJgeHalf : (1 / 2) * (Real.log x) ^ E_J ≤ (J : ℝ) := by
    have h1 : (Real.log x) ^ E_J < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Real.log x) ^ E_J :=
      hlogGe2.trans (by simpa using pow_le_pow_right₀ (by linarith) hEJ1)
    linarith only [h1, h2]
  have hJlePow : (J : ℝ) ≤ (Real.log x) ^ E_J := Nat.floor_le (by positivity)
  have hStepPos : 0 < step := Nat.succ_pos _
  have hStepLe : (step : ℝ) ≤ 3 * P / (J : ℝ) := by
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJge1
    have h2 : (((⌊2 * P⌋₊ - ⌊P⌋₊) / J : ℕ) : ℝ) ≤ 2 * P / (J : ℝ) := by
      rw [le_div_iff₀ hJpos]
      have h3 : ((⌊2 * P⌋₊ - ⌊P⌋₊) / J) * J ≤ ⌊2 * P⌋₊ := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      exact (by exact_mod_cast h3 : (((⌊2 * P⌋₊ - ⌊P⌋₊) / J : ℕ) : ℝ) * (J : ℝ) ≤ (⌊2 * P⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have h1lePJ : (1 : ℝ) ≤ P / (J : ℝ) := by
      rw [le_div_iff₀ hJpos, one_mul]
      linarith only [hJlePow, hPbig]
    have hEq : (step : ℝ) = (((⌊2 * P⌋₊ - ⌊P⌋₊) / J : ℕ) : ℝ) + 1 := by dsimp [step]; push_cast; rfl
    linarith only [hEq, h2, h1lePJ, show 2 * P / (J : ℝ) + P / (J : ℝ) = 3 * P / (J : ℝ) by ring]
  let F_j : ℕ → Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) := fun j =>
    let B_j := Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step)
    let D_j := (Finset.Icc L_D U_D).filter (fun d => ∃ r ∈ B_j, r ∣ d)
    let N_j := (Finset.Icc L_N U_N).filter (fun n => ∃ r ∈ B_j, r ∣ n)
    (((D_j ×ˢ Finset.Icc L_E U_E) ×ˢ B_j) ×ˢ (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)) ∪
    (((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ B_j) ×ˢ (Finset.Icc L_M U_M ×ˢ N_j))
  have hSliceSub : Bad_all ⊆ (Finset.range J).biUnion F_j := by
    intro t ht
    obtain ⟨htAll, ⟨hGeD, hGeN⟩, hNot⟩ := Finset.mem_filter.mp ht
    obtain ⟨hdep, hmn⟩ := Finset.mem_product.mp htAll
    obtain ⟨hde, hp⟩ := Finset.mem_product.mp hdep
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
    have hpLo : ⌊P⌋₊ + 1 ≤ t.1.2 := by have := (Finset.mem_Icc.mp hp).1; omega
    have hpHi : t.1.2 ≤ ⌊2 * P⌋₊ := (Finset.mem_Icc.mp hp).2.trans hUP
    let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
    have hjLt : j < J := by
      rw [Nat.div_lt_iff_lt_mul hStepPos]
      have hJstep : ⌊2 * P⌋₊ - ⌊P⌋₊ < J * step := by
        dsimp [step]
        have hdm := Nat.div_add_mod (⌊2 * P⌋₊ - ⌊P⌋₊) J
        have hmod : (⌊2 * P⌋₊ - ⌊P⌋₊) % J < J := Nat.mod_lt _ (by omega)
        nlinarith only [hdm, hmod, hJge1]
      omega
    have hpInBj : t.1.2 ∈ Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step) := by
      have hdm := Nat.div_add_mod (t.1.2 - (⌊P⌋₊ + 1)) step
      rw [Nat.mul_comm step] at hdm
      have hmod : (t.1.2 - (⌊P⌋₊ + 1)) % step < step := Nat.mod_lt _ hStepPos
      have hSub : t.1.2 - (⌊P⌋₊ + 1) + (⌊P⌋₊ + 1) = t.1.2 := by omega
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · dsimp [j]; omega
      · dsimp [j]; rw [Nat.add_mul, one_mul]; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjLt, ?_⟩
    dsimp only [F_j]
    by_cases hDbad : ¬ condD t.1.2 t.1.1.1
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, he⟩, hpInBj⟩, Finset.mem_product.mpr ⟨hm, hn⟩⟩)
      refine Finset.mem_filter.mpr ⟨hd, ?_⟩
      have hEx : ∃ r : ℕ, r.Prime ∧ r ∣ t.1.1.1 ∧ r ≤ t.1.2 := by
        dsimp [condD] at hDbad
        cases strictD
        · simp only [Bool.false_eq_true, ↓reduceIte, RoughWindows.IsRoughGe] at hDbad
          push Not at hDbad
          obtain ⟨r, hrPr, hrDvd, hrLt⟩ := hDbad
          exact ⟨r, hrPr, hrDvd, by exact_mod_cast hrLt.le⟩
        · simp only [↓reduceIte, IsRoughGt] at hDbad
          push Not at hDbad
          obtain ⟨r, hrPr, hrDvd, hrLe⟩ := hDbad
          exact ⟨r, hrPr, hrDvd, by exact_mod_cast hrLe⟩
      obtain ⟨r, hrPr, hrDvd, hrLeP⟩ := hEx
      have hrGePj : ⌊P⌋₊ + j * step + 1 ≤ r := by
        have := hGeD r hrPr hrDvd
        dsimp [P_j] at this
        exact_mod_cast this
      exact ⟨r, Finset.mem_Icc.mpr ⟨hrGePj, hrLeP.trans (Finset.mem_Icc.mp hpInBj).2⟩, hrDvd⟩
    · push Not at hDbad
      have hNbad : ¬ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2 := fun h => hNot ⟨hDbad, h⟩
      simp only [RoughWindows.IsRoughGe] at hNbad; push Not at hNbad
      obtain ⟨r, hrPr, hrDvd, hrLt⟩ := hNbad
      have hrGePj : ⌊P⌋₊ + j * step + 1 ≤ r := by
        have := hGeN r hrPr hrDvd
        dsimp [P_j] at this
        exact_mod_cast this
      have hrLeP : r ≤ t.1.2 := by exact_mod_cast hrLt.le
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, he⟩, hpInBj⟩, Finset.mem_product.mpr ⟨hm, ?_⟩⟩)
      exact Finset.mem_filter.mpr ⟨hn, ⟨r, Finset.mem_Icc.mpr ⟨hrGePj, hrLeP.trans (Finset.mem_Icc.mp hpInBj).2⟩, hrDvd⟩⟩
  have hDivSlice : ∀ {A_sc : ℝ} {L U : ℕ} (j : ℕ), (1 : ℝ) / 2 ≤ A_sc → 1 ≤ L → U ≤ ⌊2 * A_sc⌋₊ →
      (((Finset.Icc L U).filter (fun u => ∃ r ∈ Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step), r ∣ u)).card : ℝ) ≤
      6 * A_sc / (J : ℝ) := by
    intro A_sc L U j hAsc hL1 hUle
    let B_j := Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step)
    have hSub : (Finset.Icc L U).filter (fun u => ∃ r ∈ B_j, r ∣ u) ⊆
        B_j.biUnion (fun r => (Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)) := by
      intro u hu
      obtain ⟨huI, r, hrBj, hrDvd⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp huI
      exact Finset.mem_biUnion.mpr ⟨r, hrBj, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL1.trans hu1, hu2.trans hUle⟩, hrDvd⟩⟩
    have hEachR : ∀ r ∈ B_j, (((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)).card : ℝ) ≤ 2 * A_sc / P := by
      intro r hr
      have hrGtP : P < (r : ℝ) := by
        have h1 : ⌊P⌋₊ + 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have h2 : (⌊P⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one P]
      have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hCardR : ((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)).card ≤ ⌊2 * A_sc⌋₊ / r := by
        have hMap : ((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)).image (fun u => u / r) ⊆
            Finset.Icc 1 (⌊2 * A_sc⌋₊ / r) := by
          intro m hm
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨huI, hrDvd⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp huI
          refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := Nat.mul_div_cancel' hrDvd; rw [h0, mul_zero] at this; omega, Nat.div_le_div_right hu2⟩
        have hInj : Set.InjOn (fun u => u / r) (((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)) : Set ℕ) := by
          intro u₁ h1 u₂ h2 heq; dsimp only at heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
        calc _ = (((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)).image (fun u => u / r)).card :=
              (Finset.card_image_of_injOn hInj).symm
          _ ≤ (Finset.Icc 1 (⌊2 * A_sc⌋₊ / r)).card := Finset.card_le_card hMap
          _ = ⌊2 * A_sc⌋₊ / r := by simp [Nat.card_Icc]
      have hDivLe : ((⌊2 * A_sc⌋₊ / r : ℕ) : ℝ) ≤ 2 * A_sc / (r : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hr1)]
        exact (by exact_mod_cast Nat.div_mul_le_self ⌊2 * A_sc⌋₊ r : ((⌊2 * A_sc⌋₊ / r : ℕ) : ℝ) * (r : ℝ) ≤ (⌊2 * A_sc⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      exact (Nat.cast_le.mpr hCardR).trans (hDivLe.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) hrGtP.le))
    have hBjCard : (B_j.card : ℝ) ≤ (step : ℝ) := by
      have hc : B_j.card = step := by dsimp [B_j]; simp [Nat.card_Icc]; rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast hc.le
    have hEqF :
        (Finset.Icc L U).filter (fun u => ∃ r ∈ Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step), r ∣ u) =
        (Finset.Icc L U).filter (fun u => ∃ r ∈ B_j, r ∣ u) := by ext u; simp only [Finset.mem_filter, B_j]
    rw [hEqF]
    calc
      (((Finset.Icc L U).filter (fun u => ∃ r ∈ B_j, r ∣ u)).card : ℝ)
          ≤ ((B_j.biUnion (fun r => (Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hSub)
      _ ≤ ∑ r ∈ B_j, (((Finset.Icc 1 ⌊2 * A_sc⌋₊).filter (fun u => r ∣ u)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ B_j, (2 * A_sc / P) := Finset.sum_le_sum hEachR
      _ = (B_j.card : ℝ) * (2 * A_sc / P) := by simp
      _ ≤ (3 * P / (J : ℝ)) * (2 * A_sc / P) :=
        mul_le_mul (hBjCard.trans hStepLe) le_rfl (by positivity) (by positivity)
      _ = 6 * A_sc / (J : ℝ) := by field_simp [(show (0 : ℝ) < P by linarith).ne']; ring
  have hIccCard : ∀ {A_sc : ℝ} {L U : ℕ}, 0 ≤ A_sc → 1 ≤ L → U ≤ ⌊2 * A_sc⌋₊ →
      ((Finset.Icc L U).card : ℝ) ≤ 2 * A_sc := fun hA hL1 hU =>
    (Nat.cast_le.mpr ((Finset.card_le_card (Finset.Icc_subset_Icc hL1 hU)).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by linarith))
  have hEachJ : ∀ j ∈ Finset.range J, ((F_j j).card : ℝ) ≤ 288 * (D * E * P * M * N) / (J : ℝ) ^ 2 := by
    intro j _
    let B_j := Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step)
    let D_j := (Finset.Icc L_D U_D).filter (fun d => ∃ r ∈ B_j, r ∣ d)
    let N_j := (Finset.Icc L_N U_N).filter (fun n => ∃ r ∈ B_j, r ∣ n)
    let A₁ := ((D_j ×ˢ Finset.Icc L_E U_E) ×ˢ B_j) ×ˢ (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
    let A₂ := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ B_j) ×ˢ (Finset.Icc L_M U_M ×ˢ N_j)
    have hBj : (B_j.card : ℝ) ≤ 3 * P / (J : ℝ) := by
      have hc : B_j.card = step := by
        dsimp [B_j]; simp [Nat.card_Icc]; rw [Nat.add_mul, one_mul]; omega
      rw [hc]; exact hStepLe
    have hU : ((F_j j).card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
      change ((A₁ ∪ A₂).card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ)
      exact (Nat.cast_le.mpr (Finset.card_union_le A₁ A₂)).trans_eq (Nat.cast_add _ _)
    have hD1 : 1 ≤ L_D := by omega
    have hE1 : 1 ≤ L_E := by omega
    have hM1 : 1 ≤ L_M := by omega
    have hN1 : 1 ≤ L_N := by omega
    have hS1 : (A₁.card : ℝ) ≤ 144 * (D * E * P * M * N) / (J : ℝ) ^ 2 := by
      dsimp only [A₁]
      simp only [Finset.card_product, Nat.cast_mul]
      have hDeq : D_j = (Finset.Icc L_D U_D).filter (fun u => ∃ r ∈ Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step), r ∣ u) := by
        ext u; simp [D_j, B_j]
      have hc1 : (D_j.card : ℝ) ≤ 6 * D / (J : ℝ) := by rw [hDeq]; exact hDivSlice j hDhalf hD1 hUD
      have hc2 := hIccCard (by linarith) hE1 hUE
      have hc4 := hIccCard (by linarith) hM1 hUM
      have hc5 := hIccCard (by linarith) hN1 hUN
      calc
        _ ≤ (((6 * D / (J : ℝ)) * (2 * E)) * (3 * P / (J : ℝ))) * ((2 * M) * (2 * N)) :=
          mul_le_mul (mul_le_mul (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity))
            hBj (Nat.cast_nonneg _) (by positivity))
            (mul_le_mul hc4 hc5 (Nat.cast_nonneg _) (by linarith)) (by positivity) (by positivity)
        _ = 144 * (D * E * P * M * N) / (J : ℝ) ^ 2 := by ring
    have hS2 : (A₂.card : ℝ) ≤ 144 * (D * E * P * M * N) / (J : ℝ) ^ 2 := by
      dsimp only [A₂]
      simp only [Finset.card_product, Nat.cast_mul]
      have hNeq : N_j = (Finset.Icc L_N U_N).filter (fun u => ∃ r ∈ Finset.Icc (⌊P⌋₊ + j * step + 1) (⌊P⌋₊ + (j + 1) * step), r ∣ u) := by
        ext u; simp [N_j, B_j]
      have hc1 := hIccCard (by linarith) hD1 hUD
      have hc2 := hIccCard (by linarith) hE1 hUE
      have hc4 := hIccCard (by linarith) hM1 hUM
      have hc5 : (N_j.card : ℝ) ≤ 6 * N / (J : ℝ) := by rw [hNeq]; exact hDivSlice j hNhalf hN1 hUN
      calc
        _ ≤ (((2 * D) * (2 * E)) * (3 * P / (J : ℝ))) * ((2 * M) * (6 * N / (J : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by linarith))
            hBj (Nat.cast_nonneg _) (by positivity))
            (mul_le_mul hc4 hc5 (Nat.cast_nonneg _) (by linarith)) (by positivity) (by positivity)
        _ = 144 * (D * E * P * M * N) / (J : ℝ) ^ 2 := by ring
    exact hU.trans ((add_le_add hS1 hS2).trans_eq (by ring))
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJge1
  have hBiU : (((Finset.range J).biUnion F_j).card : ℝ) ≤ ∑ j ∈ Finset.range J, ((F_j j).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  calc
    (Bad_all.card : ℝ)
        ≤ ∑ j ∈ Finset.range J, (288 * (D * E * P * M * N) / (J : ℝ) ^ 2) :=
      (Nat.cast_le.mpr (Finset.card_le_card hSliceSub)).trans (hBiU.trans (Finset.sum_le_sum hEachJ))
    _ = 288 * (D * E * P * M * N) / (J : ℝ) := by simp; field_simp [hJpos.ne']
    _ ≤ 288 * (c₂ * x) / ((1 / 2) * (Real.log x) ^ E_J) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hProdLe (by norm_num)) (by positivity) hJgeHalf
    _ = 576 * c₂ * x / (Real.log x) ^ E_J := by ring
    _ ≤ 1000 * c₂ * x / (Real.log x) ^ E_J := by
      have hnn : 0 ≤ c₂ * x / (Real.log x) ^ E_J := by positivity
      linarith only [hnn, show 576 * c₂ * x / (Real.log x) ^ E_J = 576 * (c₂ * x / (Real.log x) ^ E_J) by ring,
        show 1000 * c₂ * x / (Real.log x) ^ E_J = 1000 * (c₂ * x / (Real.log x) ^ E_J) by ring]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_bad_set_single_q_le
    (a : ℤ) (k₀ B_s E_J : ℕ) {c₂ A x Q C_phi M_a logFac C_head C_body : ℝ}
    {X : ℕ} {All Bad_all : Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ))}
    {prod5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℕ} {coeff5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ}
    (hc2 : 0 < c₂) (_hA : 0 < A) (hx16 : 16 ≤ x)
    (hQge1 : 1 ≤ Q) (hQ34 : Q ≤ x ^ ((3 : ℝ) / 4))
    (hXge3 : 3 ≤ X) (hXleR : (X : ℝ) ≤ 32 * c₂ * x)
    (hLogPow14 : (Real.log x) ^ (A + 4) ≤ x ^ ((1 : ℝ) / 4))
    (hBs : B_s = 2 ^ (20 * k₀ + 8) + 2 ^ 8 + 10)
    (hEJ : E_J = 2 * (⌈A⌉₊ + B_s + 2))
    (hCphiPos : 0 < C_phi)
    (hPhi : ∀ Q' : ℝ, 1 ≤ Q' →
      (∑ q ∈ dyadicIoc Q', ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
      C_phi * (Real.log (max Q' 3)) ^ (2 ^ 1 + 1))
    (hMa : M_a = max (32 * c₂ + (a.natAbs : ℝ) + 1) 1)
    (hLogFac : logFac = Real.log (2 * M_a) + 3)
    (hChead : C_head = 4 * ((a.natAbs + 1 : ℝ) ^ (5 * k₀ + 4)) * (3 : ℝ) ^ 2)
    (hCbody : C_body =
      2 * Real.sqrt (1000 * c₂) *
        (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
         Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
         C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4)))))
    (hBadSub : Bad_all ⊆ All)
    (hProdMem : ∀ t ∈ All, 1 ≤ prod5 t ∧ prod5 t ≤ X)
    (hCoeffBd : ∀ t ∈ All, ‖coeff5 t‖ ≤ ((prod5 t).divisors.card : ℝ) ^ (5 * k₀))
    (hFiber : ∀ n ∈ Finset.Icc 1 X, (All.filter (fun t => prod5 t = n)).card ≤ n.divisors.card ^ 4)
    (hBadCard : (Bad_all.card : ℝ) ≤ 1000 * c₂ * x / (Real.log x) ^ E_J) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * ‖∑ t ∈ Bad_all, coeff5 t * apWeightC a q (prod5 t)‖) ≤
    ((C_head + C_body) / 2) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hMa1 : 1 ≤ M_a := by rw [hMa]; exact le_max_right _ _
  have hLogFac1 : 1 ≤ logFac := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); rw [hLogFac]; linarith
  have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
  have hSS := smallSets_tuple_apC_le 1 (5 * k₀) 4 a X hXge3 Q All Bad_all hBadSub
    prod5 hProdMem coeff5 hCoeffBd hFiber
  simp only [pow_one] at hSS
  have hHead : (if 1 ≤ a ∧ a.natAbs ≤ X then
        ((a.natAbs.divisors.card : ℝ) ^ (5 * k₀ + 4)) * (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ))
      else 0) ≤ (C_head / 2) * x / (Real.log x) ^ A := by
    split_ifs
    · have hTauA : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs + 1 : ℝ) := by
        by_cases ha0 : a.natAbs = 0
        · simp [ha0]
        · have hSub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
              Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.mem_divisors.mp hd).1⟩
          exact_mod_cast ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])).trans (Nat.le_succ _)
      have hSumQ : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) ≤ 2 * Q * (3 * Real.log x) ^ 2 := by
        have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        have hLog : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by
          have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := (Nat.floor_le (by linarith)).trans (by nlinarith only [hQleX, hx16])
          have h2 : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x :=
            (Real.log_le_log (by exact_mod_cast hFl1) h1).trans_eq (by rw [Real.log_pow]; push_cast; ring)
          linarith only [h2, hlogGe2]
        have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
        calc
          _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 1) := by
            simp only [pow_one]; exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 hFl1
          _ ≤ (2 * Q) * (3 * Real.log x) ^ 2 := by
            simpa using mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hLogNn hLog 2) (by positivity) (by linarith)
      have hQlog : Q * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        have hL2 : (Real.log x) ^ 2 * (Real.log x) ^ A ≤ (Real.log x) ^ (A + 4) := by
          rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogPos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        calc
          Q * (Real.log x) ^ 2 * (Real.log x) ^ A
              = Q * ((Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
          _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 4) := mul_le_mul hQ34 hL2 (by positivity) (by positivity)
          _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLogPow14 (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; norm_num
      calc
        _ ≤ ((a.natAbs + 1 : ℝ) ^ (5 * k₀ + 4)) * (2 * Q * (3 * Real.log x) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauA _) hSumQ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = (2 * ((a.natAbs + 1 : ℝ) ^ (5 * k₀ + 4)) * (3 : ℝ) ^ 2) * (Q * (Real.log x) ^ 2) := by ring
        _ ≤ (C_head / 2) * (x / (Real.log x) ^ A) := by
          have hEq : C_head / 2 = 2 * ((a.natAbs + 1 : ℝ) ^ (5 * k₀ + 4)) * (3 : ℝ) ^ 2 := by rw [hChead]; ring
          rw [hEq]; exact mul_le_mul_of_nonneg_left hQlog (by positivity)
        _ = (C_head / 2) * x / (Real.log x) ^ A := by ring
    · rw [hChead]; positivity
  have hBody :
      Real.sqrt (Bad_all.card : ℝ) *
        (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (5 * k₀) + 2 * 4)))) *
         Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
           ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) +
         (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
           Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (5 * k₀) + 4)))) ≤
      (C_body / 2) * x / (Real.log x) ^ A := by
    let Y : ℕ := X + a.natAbs + 1
    have hY1 : 1 ≤ Y := by dsimp [Y]; omega
    have hYle : (Y : ℝ) ≤ M_a * x := by
      dsimp [Y]; rw [hMa]; push_cast
      have h1 : 32 * c₂ + (a.natAbs : ℝ) + 1 ≤ max (32 * c₂ + (a.natAbs : ℝ) + 1) 1 := le_max_left _ _
      have h2 : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) * x := by
        have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by positivity
        nlinarith only [hnn, hx16]
      nlinarith only [hXleR, h1, h2, hxPos]
    have hLogX : Real.log (X : ℝ) + 1 ≤ logFac * Real.log x := by
      have h32le : 32 * c₂ ≤ M_a := by rw [hMa]; linarith [le_max_left (32 * c₂ + (a.natAbs : ℝ) + 1) 1, Nat.cast_nonneg (α := ℝ) a.natAbs]
      have h1 : (X : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hXleR, h32le, hMa1, hxPos]
      have h2 : Real.log (X : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
        rw [← Real.log_mul (by positivity) hxPos.ne']
        exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) h1
      have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
      rw [hLogFac]; nlinarith only [h2, h3, hlogGe2]
    have hLogXnn : 0 ≤ Real.log (X : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)); linarith
    have hLogY : Real.log (Y : ℝ) + 1 ≤ logFac * Real.log x := by
      have h1 : (Y : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hYle, hMa1, hxPos]
      have h2 : Real.log (Y : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
        rw [← Real.log_mul (by positivity) hxPos.ne']
        exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h1
      have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith)
      rw [hLogFac]; nlinarith only [h2, h3, hlogGe2]
    have hLogYnn : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1); linarith
    have hDivX : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
        (32 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := by
      intro k
      calc
        _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k (by omega)
        _ ≤ (32 * c₂ * x) * (logFac * Real.log x) ^ (2 ^ k) :=
          mul_le_mul hXleR (pow_le_pow_left₀ hLogXnn hLogX _) (by positivity) (by positivity)
        _ = (32 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := by rw [mul_pow]; ring
    have hDivShift8 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1)))) ≤
        (2 * M_a * logFac ^ (2 ^ 8)) * x * (Real.log x) ^ (2 ^ 8) := by
      let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
      let Spos := S.filter (fun n : ℕ => a < (n : ℤ))
      let Sneg := S.filter (fun n : ℕ => ¬ a < (n : ℤ))
      have hSplitS := (Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => a < (n : ℤ))
        (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)).symm
      have hSide : ∀ T : Finset ℕ, T ⊆ S →
          Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
          (∑ n ∈ T, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8) ≤
          ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
        intro T hTsub hInj
        have hImg : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
          intro m hm
          obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hTsub hnT)
          have hnX := (Finset.mem_Icc.mp hnI).2
          exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [Y]; omega⟩
        rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 8))
          (fun u hu v hv h => hInj hu hv h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
      have hP' := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      have hN' := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
      have h2to1 : (∑ n ∈ S, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by linarith only [hSplitS, hP', hN']
      calc
        _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 8)) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 8 hY1) (by norm_num))
        _ ≤ 2 * ((M_a * x) * (logFac * Real.log x) ^ (2 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY _) (by positivity) (by positivity)) (by norm_num)
        _ = (2 * M_a * logFac ^ (2 ^ 8)) * x * (Real.log x) ^ (2 ^ 8) := by rw [mul_pow]; ring
    have hLogPowGe1 : ∀ d : ℕ, (1 : ℝ) ≤ (Real.log x) ^ d := fun d => one_le_pow₀ (by linarith)
    have hRtPow : ∀ d : ℕ, Real.sqrt ((Real.log x) ^ d) ≤ (Real.log x) ^ d := fun d =>
      Real.sqrt_le_iff.mpr ⟨by positivity, by have h := hLogPowGe1 d; nlinarith only [h]⟩
    have hF1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (5 * k₀) + 2 * 4)))) ≤
        Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) * Real.sqrt (Real.sqrt x) *
          (Real.log x) ^ (2 ^ (20 * k₀ + 8)) := by
      rw [show 4 * (5 * k₀) + 2 * 4 = 20 * k₀ + 8 by omega]
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivX (20 * k₀ + 8)))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
    have hF2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
        Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) * Real.sqrt (Real.sqrt x) *
          (Real.log x) ^ (2 ^ 8) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDivShift8)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
    have hF12 :
        Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (5 * k₀) + 2 * 4)))) *
        Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
        (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
         Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) * Real.sqrt x * (Real.log x) ^ B_s := by
      have hRtRt : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
        Real.mul_self_sqrt (Real.sqrt_nonneg x)
      have hPowB : (Real.log x) ^ (2 ^ (20 * k₀ + 8)) * (Real.log x) ^ (2 ^ 8) ≤ (Real.log x) ^ B_s := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
      calc
        _ ≤ (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) * Real.sqrt (Real.sqrt x) *
              (Real.log x) ^ (2 ^ (20 * k₀ + 8))) *
            (Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) * Real.sqrt (Real.sqrt x) *
              (Real.log x) ^ (2 ^ 8)) := mul_le_mul hF1 hF2 (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
             Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) *
            (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
            ((Real.log x) ^ (2 ^ (20 * k₀ + 8)) * (Real.log x) ^ (2 ^ 8)) := by ring
        _ = (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
             Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) * Real.sqrt x *
            ((Real.log x) ^ (2 ^ (20 * k₀ + 8)) * (Real.log x) ^ (2 ^ 8)) := by rw [hRtRt]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
    have hF3 :
        (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (5 * k₀) + 4))) ≤
        (C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4)))) * Real.sqrt x * (Real.log x) ^ B_s := by
      have hPhiQ : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤
          C_phi * 2 ^ 3 * (Real.log x) ^ 3 := by
        have h1 := hPhi Q hQge1
        simp only [pow_one] at h1
        have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
          have h1 : Real.log (max Q 3) ≤ Real.log x := Real.log_le_log (by positivity) (max_le hQleX (by linarith))
          linarith
        have hPow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q (3 : ℝ)])) hLogMax 3
        rw [mul_pow] at hPow
        exact h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hPow hCphiPos.le)
      have hRt3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (5 * k₀) + 4))) ≤
          Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4))) * Real.sqrt x * (Real.log x) ^ (2 ^ (10 * k₀ + 4)) := by
        rw [show 2 * (5 * k₀) + 4 = 10 * k₀ + 4 by omega]
        have h1 := Real.sqrt_le_sqrt (hDivX (10 * k₀ + 4))
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hRtPow _) (by positivity))
      have hPowB : (Real.log x) ^ 3 * (Real.log x) ^ (2 ^ (10 * k₀ + 4)) ≤ (Real.log x) ^ B_s := by
        rw [← pow_add]
        refine pow_le_pow_right₀ (by linarith) ?_
        have hlt : 2 ^ (10 * k₀ + 4) ≤ 2 ^ (20 * k₀ + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc
        _ ≤ (C_phi * 2 ^ 3 * (Real.log x) ^ 3) *
            (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4))) * Real.sqrt x * (Real.log x) ^ (2 ^ (10 * k₀ + 4))) :=
          mul_le_mul hPhiQ hRt3 (Real.sqrt_nonneg _) (by positivity)
        _ = (C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4)))) * Real.sqrt x *
            ((Real.log x) ^ 3 * (Real.log x) ^ (2 ^ (10 * k₀ + 4))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
    have hRtBad : Real.sqrt (Bad_all.card : ℝ) ≤
        Real.sqrt (1000 * c₂) * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + B_s + 2) := by
      have h1 := Real.sqrt_le_sqrt hBadCard
      have hEq : Real.sqrt (1000 * c₂ * x / (Real.log x) ^ E_J) =
          Real.sqrt (1000 * c₂) * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + B_s + 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
        have hE : (Real.log x) ^ E_J = ((Real.log x) ^ (⌈A⌉₊ + B_s + 2)) ^ 2 := by
          rw [hEJ, ← pow_mul, mul_comm]
        rw [hE, Real.sqrt_sq (by positivity)]
      rwa [hEq] at h1
    have hLogRat : (Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + B_s + 2) ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
        ← Real.rpow_natCast (Real.log x) B_s, ← Real.rpow_natCast (Real.log x) (⌈A⌉₊ + B_s + 2),
        ← Real.rpow_add hlogPos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast; linarith [Nat.le_ceil A]
    have hSumF := (add_le_add hF12 hF3).trans_eq (by
      have hRtPos : 0 < Real.sqrt (1000 * c₂) := Real.sqrt_pos.mpr (by linarith)
      have hEq : C_body / (2 * Real.sqrt (1000 * c₂)) =
          Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
            Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
          C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4))) := by
        rw [hCbody, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hRtPos.ne')]
      rw [hEq]; ring :
        Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
          Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) * Real.sqrt x * (Real.log x) ^ B_s +
        C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4))) * Real.sqrt x * (Real.log x) ^ B_s =
        (C_body / (2 * Real.sqrt (1000 * c₂))) * Real.sqrt x * (Real.log x) ^ B_s)
    have hCbodyNn : 0 ≤ C_body := by
      rw [hCbody]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (mul_nonneg hCphiPos.le (by norm_num)) (Real.sqrt_nonneg _)))
    have hFnn : 0 ≤
        Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * (5 * k₀) + 2 * 4)))) *
        Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) +
        (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * (5 * k₀) + 4))) := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

        (mul_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _))
    have hRtBadNn : 0 ≤ Real.sqrt (1000 * c₂) * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + B_s + 2) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hlogPos.le _)
    have hRt1000ne : Real.sqrt (1000 * c₂) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc
      _ ≤ (Real.sqrt (1000 * c₂) * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + B_s + 2)) *
          ((C_body / (2 * Real.sqrt (1000 * c₂))) * Real.sqrt x * (Real.log x) ^ B_s) :=
        mul_le_mul hRtBad hSumF hFnn hRtBadNn
      _ = (C_body / 2) * (Real.sqrt x * Real.sqrt x) * ((Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + B_s + 2)) := by
        field_simp [hRt1000ne]
      _ = (C_body / 2) * x * ((Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + B_s + 2)) := by
        rw [Real.mul_self_sqrt hxPos.le]
      _ ≤ (C_body / 2) * x * (1 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hLogRat (mul_nonneg (div_nonneg hCbodyNn zero_le_two) hxPos.le)
      _ = (C_body / 2) * x / (Real.log x) ^ A := by ring
  linarith only [hSS, hHead, hBody, show
    (C_head / 2) * x / (Real.log x) ^ A + (C_body / 2) * x / (Real.log x) ^ A =
    ((C_head + C_body) / 2) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
private lemma vBounds_bad_set_small_x_le
    {a : ℤ} {c₂ A X₀ x D E P M N Q₁ Q₂ : ℝ}
    {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N k₀ : ℕ}
    {Bad_all : Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ))}
    {prod5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℕ} {coeff5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ}
    (hc2 : 0 < c₂) (hA : 0 < A) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (h2Q34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hProdLe : D * E * P * M * N ≤ c₂ * x)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hProdDef : ∀ t, prod5 t = t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)
    (hBadSub : Bad_all ⊆ ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N))
    (hProdPos : ∀ t ∈ ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N), 1 ≤ prod5 t)
    (hCoeffBd : ∀ t ∈ ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N),
      ‖coeff5 t‖ ≤ ((prod5 t).divisors.card : ℝ) ^ (5 * k₀)) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ t ∈ Bad_all, coeff5 t * apWeightC a (q₁ * q₂) (prod5 t)‖ ≤
      (256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
    (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have h34 : x ^ ((3 : ℝ) / 4) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ 2 * Q₁ * Q₂).trans (h2Q34.trans h34)
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ 2 * Q₁ * Q₂).trans (h2Q34.trans h34)
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
    intro Q hQ hQle
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hAllCard : (All.card : ℝ) ≤ 32 * c₂ * x := by
    have hIcc : ∀ {A_sc : ℝ} {L U : ℕ}, 0 ≤ A_sc → 1 ≤ L → U ≤ ⌊2 * A_sc⌋₊ → ((Finset.Icc L U).card : ℝ) ≤ 2 * A_sc :=
      fun hA' hL1 hU => (Nat.cast_le.mpr ((Finset.card_le_card (Finset.Icc_subset_Icc hL1 hU)).trans_eq (by simp [Nat.card_Icc]))).trans
        (Nat.floor_le (by linarith))
    dsimp [All]; simp only [Finset.card_product, Nat.cast_mul]
    have h1 := hIcc (by linarith) (by omega : 1 ≤ L_D) hUD
    have h2 := hIcc (by linarith) (by omega : 1 ≤ L_E) hUE
    have h3 := hIcc (by linarith) (by omega : 1 ≤ L_P) hUP
    have h4 := hIcc (by linarith) (by omega : 1 ≤ L_M) hUM
    have h5 := hIcc (by linarith) (by omega : 1 ≤ L_N) hUN
    calc
      _ ≤ (((2 * D) * (2 * E)) * (2 * P)) * ((2 * M) * (2 * N)) :=
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)) h3 (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul h4 h5 (Nat.cast_nonneg _) (by linarith)) (by positivity) (by positivity)
      _ = 32 * (D * E * P * M * N) := by ring
      _ ≤ 32 * (c₂ * x) := mul_le_mul_of_nonneg_left hProdLe (by norm_num)
      _ = 32 * c₂ * x := by ring
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ t ∈ Bad_all, coeff5 t * apWeightC a (q₁ * q₂) (prod5 t)‖ ≤
        64 * c₂ * x * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ t ∈ Bad_all, ‖coeff5 t * apWeightC a (q₁ * q₂) (prod5 t)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Bad_all, (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htAll : t ∈ All := hBadSub ht
        have hpr := hProdPos t htAll
        have hTauLe : ((prod5 t).divisors.card : ℝ) ≤ 32 * c₂ * X₀ + 1 := by
          have hSub : (prod5 t).divisors ⊆ Finset.Icc 1 (prod5 t) := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
              Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
          have hc : ((prod5 t).divisors.card : ℝ) ≤ (prod5 t : ℝ) := by
            exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
          have hDirect : (prod5 t : ℝ) ≤ 32 * c₂ * x := by
            obtain ⟨hdep, hmn⟩ := Finset.mem_product.mp htAll
            obtain ⟨hde, hp⟩ := Finset.mem_product.mp hdep
            obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
            obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
            have hdLe : (t.1.1.1 : ℝ) ≤ 2 * D := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hUD)).trans (Nat.floor_le (by linarith))
            have heLe : (t.1.1.2 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr ((Finset.mem_Icc.mp he).2.trans hUE)).trans (Nat.floor_le (by linarith))
            have hpLe : (t.1.2 : ℝ) ≤ 2 * P := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))
            have hmLe : (t.2.1 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hm).2.trans hUM)).trans (Nat.floor_le (by linarith))
            have hnLe : (t.2.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hUN)).trans (Nat.floor_le (by linarith))
            rw [hProdDef t]; push_cast
            have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hdLe heLe (Nat.cast_nonneg _) (by linarith))
              hpLe (Nat.cast_nonneg _) (by positivity)) hmLe (Nat.cast_nonneg _) (by positivity))
              hnLe (Nat.cast_nonneg _) (by positivity)
            linarith only [hmul, hProdLe, show (2 * D) * (2 * E) * (2 * P) * (2 * M) * (2 * N) = 32 * (D * E * P * M * N) by ring]
          exact hc.trans (by nlinarith only [hDirect, hc2, hxLt])
        rw [norm_mul]
        calc
          ‖coeff5 t‖ * ‖apWeightC a (q₁ * q₂) (prod5 t)‖
              ≤ ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * 2 :=
            mul_le_mul ((hCoeffBd t htAll).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauLe _))
              (hAp2 _) (norm_nonneg _) (by positivity)
          _ = 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := mul_comm _ _
      _ = (Bad_all.card : ℝ) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by simp
      _ ≤ (32 * c₂ * x) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hBadSub)).trans hAllCard) (by positivity)
      _ = 64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by ring
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc
    (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log x) ^ A
        = 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log x) ^ A := by ring
    _ ≤ 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4600 in
lemma h5SmallTypeII_vBounds_bad_set_apC_le
    (a : ℤ) (B_s E_J : ℕ) {B₀ c₂ A : ℝ} (_hB0 : 1 ≤ B₀) (hc2 : 0 < c₂) (hA : 0 < A)
    (hBs : B_s = 2 ^ (20 * ⌈B₀⌉₊ + 8) + 2 ^ 8 + 10)
    (hEJ : E_J = 2 * (⌈A⌉₊ + B_s + 2)) :
    ∃ C_bad : ℝ, 0 < C_bad ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
        16 ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
        D * E * P * M * N ≤ c₂ * x →
        (2 : ℝ) * (Real.log x) ^ E_J ≤ P →
        ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ →
        ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
        ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ →
        ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
        ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
        DivisorBounded B₀ γ → DivisorBounded B₀ ν →
        let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
        let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
        let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
        let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else RoughWindows.IsRoughGe (p : ℝ) d
        let Bad_all :=
          ((((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
              (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N))).filter (fun t =>
            let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
            (RoughWindows.IsRoughGe (P_j j) t.1.1.1 ∧ RoughWindows.IsRoughGe (P_j j) t.2.2) ∧
            ¬ (condD t.1.2 t.1.1.1 ∧ RoughWindows.IsRoughGe (t.1.2 : ℝ) t.2.2))
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ t ∈ Bad_all,
              α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
                apWeightC a (q₁ * q₂) (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)‖ ≤
          C_bad * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨C_phi, hCphiPos, hPhi⟩ := sum_dyadicIoc_tau_pow_div_totient_le 1
  let M_a : ℝ := max (32 * c₂ + (a.natAbs : ℝ) + 1) 1
  let logFac : ℝ := Real.log (2 * M_a) + 3
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hLogFac1 : 1 ≤ logFac := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * M_a by linarith); dsimp [logFac]; linarith

  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 4) ≤ x ^ ((1 : ℝ) / 4) ∧ 3 ≤ 32 * c₂ * x := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (max 16 (3 / (32 * c₂) + 1))] with x hx hxB
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hxB
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    refine ⟨by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx, ?_⟩
    have h2 : 3 / (32 * c₂) + 1 ≤ x := (le_max_right _ _).trans hxB
    have h3 : 3 ≤ 32 * c₂ * (3 / (32 * c₂)) := by field_simp [hc2.ne']; norm_num
    nlinarith only [h2, h3, hc2]
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let C_head : ℝ := 4 * ((a.natAbs + 1 : ℝ) ^ (5 * k₀ + 4)) * (3 : ℝ) ^ 2
  let C_body : ℝ :=
    2 * Real.sqrt (1000 * c₂) *
      (Real.sqrt (Real.sqrt (32 * c₂ * logFac ^ (2 ^ (20 * k₀ + 8)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
       C_phi * 2 ^ 3 * Real.sqrt (32 * c₂ * logFac ^ (2 ^ (10 * k₀ + 4))))
  let C_big : ℝ := C_head + C_body + 1
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big, C_head, C_body]; positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N α β π_p γ ν strictD
    hx16 hQ1 hQ2 h2Q34 hDhalf hEhalf hP1 hMhalf hNhalf hProdLe hPbig
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivα hDivβ hDivπ hDivγ hDivν
    J step P_j condD Bad_all
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
    (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
  let prod5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℕ := fun t => t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2
  let coeff5 : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ := fun t => α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2
  let X : ℕ := max 3 ⌊32 * c₂ * x⌋₊
  have hProdMem : ∀ t ∈ All, 1 ≤ prod5 t ∧ prod5 t ≤ X := by
    intro t ht
    obtain ⟨hdep, hmn⟩ := Finset.mem_product.mp ht
    obtain ⟨hde, hp⟩ := Finset.mem_product.mp hdep
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
    have hd1 : 1 ≤ t.1.1.1 := by have := (Finset.mem_Icc.mp hd).1; omega
    have he1 : 1 ≤ t.1.1.2 := by have := (Finset.mem_Icc.mp he).1; omega
    have hp1 : 1 ≤ t.1.2 := by have := (Finset.mem_Icc.mp hp).1; omega
    have hm1 : 1 ≤ t.2.1 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : 1 ≤ t.2.2 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hdLe : (t.1.1.1 : ℝ) ≤ 2 * D := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hUD)).trans (Nat.floor_le (by linarith))
    have heLe : (t.1.1.2 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr ((Finset.mem_Icc.mp he).2.trans hUE)).trans (Nat.floor_le (by linarith))
    have hpLe : (t.1.2 : ℝ) ≤ 2 * P := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))
    have hmLe : (t.2.1 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hm).2.trans hUM)).trans (Nat.floor_le (by linarith))
    have hnLe : (t.2.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hUN)).trans (Nat.floor_le (by linarith))
    refine ⟨by dsimp [prod5]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 he1) hp1) hm1) hn1,
      le_trans ?_ (le_max_right 3 _)⟩
    apply Nat.le_floor
    dsimp [prod5]; push_cast
    have h1 : (t.1.1.1 : ℝ) * t.1.1.2 * t.1.2 * t.2.1 * t.2.2 ≤ (2 * D) * (2 * E) * (2 * P) * (2 * M) * (2 * N) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hdLe heLe (Nat.cast_nonneg _) (by linarith))
        hpLe (Nat.cast_nonneg _) (by positivity)) hmLe (Nat.cast_nonneg _) (by positivity))
        hnLe (Nat.cast_nonneg _) (by positivity)
    linarith only [h1, hProdLe, show (2 * D) * (2 * E) * (2 * P) * (2 * M) * (2 * N) = 32 * (D * E * P * M * N) by ring]
  have hCoeffBd : ∀ t ∈ All, ‖coeff5 t‖ ≤ ((prod5 t).divisors.card : ℝ) ^ (5 * k₀) := by
    intro t ht
    have hpr1 : 1 ≤ prod5 t := (hProdMem t ht).1
    have hpr0 : prod5 t ≠ 0 := by omega
    have hFac : ∀ {u : ℕ} {f : ℕ → ℂ}, u ∣ prod5 t → 1 ≤ u → DivisorBounded B₀ f →
        ‖f u‖ ≤ ((prod5 t).divisors.card : ℝ) ^ k₀ := by
      intro u f hud hu1 hf
      have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
      have hsub : (u.divisors.card : ℝ) ≤ ((prod5 t).divisors.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hpr0 hud))
      calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
        _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ ((prod5 t).divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hsub k₀
    obtain ⟨hdep, hmn⟩ := Finset.mem_product.mp ht
    obtain ⟨hde, hp⟩ := Finset.mem_product.mp hdep
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
    have hd1 : 1 ≤ t.1.1.1 := by have := (Finset.mem_Icc.mp hd).1; omega
    have he1 : 1 ≤ t.1.1.2 := by have := (Finset.mem_Icc.mp he).1; omega
    have hp1 : 1 ≤ t.1.2 := by have := (Finset.mem_Icc.mp hp).1; omega
    have hm1 : 1 ≤ t.2.1 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : 1 ≤ t.2.2 := by have := (Finset.mem_Icc.mp hn).1; omega
    dsimp [coeff5]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 := hFac (⟨t.1.1.2 * t.1.2 * t.2.1 * t.2.2, by dsimp [prod5]; ring⟩) hd1 hDivα
    have h2 := hFac (⟨t.1.1.1 * t.1.2 * t.2.1 * t.2.2, by dsimp [prod5]; ring⟩) he1 hDivβ
    have h3 := hFac (⟨t.1.1.1 * t.1.1.2 * t.2.1 * t.2.2, by dsimp [prod5]; ring⟩) hp1 hDivπ
    have h4 := hFac (⟨t.1.1.1 * t.1.1.2 * t.1.2 * t.2.2, by dsimp [prod5]; ring⟩) hm1 hDivγ
    have h5 := hFac (⟨t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1, by dsimp [prod5]; ring⟩) hn1 hDivν
    calc
      ‖α t.1.1.1‖ * ‖β t.1.1.2‖ * ‖π_p t.1.2‖ * ‖γ t.2.1‖ * ‖ν t.2.2‖
          ≤ ((prod5 t).divisors.card : ℝ) ^ k₀ * ((prod5 t).divisors.card : ℝ) ^ k₀ *
            ((prod5 t).divisors.card : ℝ) ^ k₀ * ((prod5 t).divisors.card : ℝ) ^ k₀ *
            ((prod5 t).divisors.card : ℝ) ^ k₀ :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity))
          h5 (norm_nonneg _) (by positivity)
      _ = ((prod5 t).divisors.card : ℝ) ^ (5 * k₀) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hBadCard : (Bad_all.card : ℝ) ≤ 1000 * c₂ * x / (Real.log x) ^ E_J :=
    vBounds_bad_set_card_le hx16 (by omega) hc2 hDhalf hEhalf hP1 hMhalf hNhalf hProdLe hPbig
      hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hLogPow14, h32cx3⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hXeq : X = ⌊32 * c₂ * x⌋₊ := max_eq_right (Nat.le_floor h32cx3)
    have hXleR : (X : ℝ) ≤ 32 * c₂ * x := by rw [hXeq]; exact Nat.floor_le (by positivity)
    have hXge3 : 3 ≤ X := le_max_left 3 _

    have hMerge := q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2
      (fun q => ‖∑ t ∈ Bad_all, coeff5 t * apWeightC a q (prod5 t)‖) (fun _ => norm_nonneg _)

    have hQ12_34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := (by nlinarith only [hQ1, hQ2] : Q₁ * Q₂ ≤ 2 * Q₁ * Q₂).trans h2Q34
    have h1 := vBounds_bad_set_single_q_le a k₀ B_s E_J (c₂ := c₂) (A := A)
      (Q := Q₁ * Q₂) (C_phi := C_phi) (M_a := M_a) (logFac := logFac) (C_head := C_head) (C_body := C_body)
      hc2 hA hx16 (by nlinarith only [hQ1, hQ2]) hQ12_34 hXge3 hXleR hLogPow14 hBs hEJ hCphiPos hPhi
      rfl rfl rfl rfl (Finset.filter_subset _ _) hProdMem hCoeffBd
      (fun n hn => card_five_tuple_fiber_le (Finset.mem_Icc.mp hn).1) hBadCard
    have h2 := vBounds_bad_set_single_q_le a k₀ B_s E_J (c₂ := c₂) (A := A)
      (Q := 2 * Q₁ * Q₂) (C_phi := C_phi) (M_a := M_a) (logFac := logFac) (C_head := C_head) (C_body := C_body)
      hc2 hA hx16 (by nlinarith only [hQ1, hQ2]) h2Q34 hXge3 hXleR hLogPow14 hBs hEJ hCphiPos hPhi
      rfl rfl rfl rfl (Finset.filter_subset _ _) hProdMem hCoeffBd
      (fun n hn => card_five_tuple_fiber_le (Finset.mem_Icc.mp hn).1) hBadCard
    have hC : C_head + C_body ≤ max C_big C_small :=
      le_trans (by dsimp [C_big]; linarith) (le_max_left _ _)
    exact (hMerge.trans (add_le_add h1 h2)).trans (by
      have hEq : ((C_head + C_body) / 2) * x / (Real.log x) ^ A + ((C_head + C_body) / 2) * x / (Real.log x) ^ A =
          (C_head + C_body) * x / (Real.log x) ^ A := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hxPos.le) (by positivity))
  ·
    have hSmall := vBounds_bad_set_small_x_le (a := a) (c₂ := c₂) (A := A) (X₀ := X₀)
      (k₀ := k₀) (Bad_all := Bad_all) (prod5 := prod5) (coeff5 := coeff5)
      hc2 hA hx16 (lt_of_not_ge hxBig) hQ1 hQ2 h2Q34 hDhalf hEhalf hP1 hMhalf hNhalf hProdLe
      hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN (fun _ => rfl) (Finset.filter_subset _ _)
      (fun t ht => (hProdMem t ht).1) hCoeffBd
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

end
end MaynardReduction.TypePrep
