import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleVariance

/-
Section 18. From the smoothed square to the trilinear estimate, with no
input of an E1, E2 or BDH estimate. The finite square bookkeeping adapts
TripleRoughDispersion of Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a
by Meredith2328 and the final statement uses the same ranges as Interface.
For the parameter choice use the power endpoint of the gap and the exact
hard band from the private square. There is one common limiting comparison
for the off-diagonal power loss, the gap, and the weighted BDH level.
-/
namespace MaynardReduction.TripleDispersion
open Finset Filter
open TripleBDH (SiegelWalfiszAt)
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

section Square
open Complex
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma triple_dispersion_small_x
    (a : ℤ) {A B₀ c₂ X₀ x Q K L M : ℝ}
    (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hc₂ : 0 < c₂) (hx : 16 ≤ x) (hx_small : x < X₀)
    (hKLM_hi : K * L * M ≤ c₂ * x) (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hM1 : 1 ≤ M)
    (hQ1 : 1 ≤ Q) (hQx : Q ≤ x)
    {η lam β : ℕ → ℂ} (hη : DivisorBounded B₀ η) (hlam : DivisorBounded B₀ lam) (hβ : DivisorBounded B₀ β) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs), ‖trilinearDisc a q K L M η lam β‖) ≤
      (64 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) *
        (x / (Real.log x) ^ A) := by
  let kB : ℕ := ⌈B₀⌉₊
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hKL1 : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK1 hL1
  have hc2x : c₂ * x ≤ c₂ * X₀ := mul_le_mul_of_nonneg_left hx_small.le hc₂.le
  have hK_le : 2 * K ≤ 2 * c₂ * X₀ + 2 := by
    have hLM1 : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le hL1 hM1
    have : K ≤ c₂ * x := (le_mul_of_one_le_right (by linarith) hLM1).trans (by linarith [show K * (L * M) = K * L * M by ring])
    linarith
  have hL_le : 2 * L ≤ 2 * c₂ * X₀ + 2 := by
    have hKM1 : 1 ≤ K * M := one_le_mul_of_one_le_of_one_le hK1 hM1
    have : L ≤ c₂ * x := (le_mul_of_one_le_right (by linarith) hKM1).trans (by linarith [show L * (K * M) = K * L * M by ring])
    linarith
  have hM_le : 2 * M ≤ 2 * c₂ * X₀ + 2 := by
    have : M ≤ c₂ * x := (le_mul_of_one_le_right (by linarith) hKL1).trans (by linarith [show M * (K * L) = K * L * M by ring])
    linarith
  have hsum_f : ∀ (N : ℝ) (f : ℕ → ℂ), 1 ≤ N → 2 * N ≤ 2 * c₂ * X₀ + 2 → DivisorBounded B₀ f →
      (∑ n ∈ dyadicIoc N, ‖f n‖) ≤ 2 * N * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (2 ^ kB) := by
    intro N f hN1 hNle hf
    have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hsub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
      have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_cast)
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    have hlogN : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ Real.log (2 * c₂ * X₀ + 2) + 1 := add_le_add (Real.log_le_log (by exact_mod_cast h2N1) ((Nat.floor_le (by linarith)).trans hNle)) le_rfl

    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (n.divisors.card : ℝ) ^ kB :=
          (Finset.sum_le_sum fun n hn => (hf n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsub hn)).1 (by linarith))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := sum_divisors_pow_le_log kB h2N1
      _ ≤ 2 * N * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by linarith))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2N1 : (1 : ℝ) ≤ ⌊2 * N⌋₊); linarith) hlogN _)
            (pow_nonneg (by have := Real.log_nonneg (by exact_mod_cast h2N1 : (1 : ℝ) ≤ ⌊2 * N⌋₊); linarith) _)
            (by linarith)
  have hlogX0_nn : 0 ≤ Real.log (2 * c₂ * X₀ + 2) + 1 := by
    have h1 : (1 : ℝ) ≤ 2 * c₂ * X₀ + 2 := by
      have : 0 ≤ 2 * c₂ * X₀ := mul_nonneg (mul_nonneg zero_le_two hc₂.le) (by linarith)
      linarith
    linarith [Real.log_nonneg h1]
  set Qset := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have htriv_q : ∀ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖ ≤
      16 * c₂ * x * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) := by
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; have : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast); omega
    unfold trilinearDisc
    have hap2 : ∀ n : ℕ, ‖apWeightC a q n‖ ≤ 2 := by
      intro n; unfold apWeightC apWeightR; rw [Complex.norm_real, Real.norm_eq_abs]
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h1 : 0 ≤ (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h1' : (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) := by split_ifs <;> positivity
      have h2' : (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0) ≤ 1 := by
        split_ifs; · exact div_le_one_of_le₀ hphi1 (by positivity)
        · norm_num
      have habs := abs_sub (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0)
        (if Nat.Coprime n q then (1 : ℝ) / (q.totient : ℝ) else 0)
      rw [abs_of_nonneg h1, abs_of_nonneg h2] at habs; linarith
    calc _ ≤ ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M, ‖η k‖ * ‖lam ℓ‖ * ‖β m‖ * 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hap2 _) (by positivity))))
      _ = 2 * (∑ k ∈ dyadicIoc K, ‖η k‖) * (∑ ℓ ∈ dyadicIoc L, ‖lam ℓ‖) * (∑ m ∈ dyadicIoc M, ‖β m‖) := by
          calc ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M, ‖η k‖ * ‖lam ℓ‖ * ‖β m‖ * 2
              = ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
                  (2 * ‖η k‖ * ‖lam ℓ‖) * ∑ m ∈ dyadicIoc M, ‖β m‖ := by
                apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro ℓ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            _ = ∑ k ∈ dyadicIoc K,
                  (2 * ‖η k‖ * (∑ ℓ ∈ dyadicIoc L, ‖lam ℓ‖)) * (∑ m ∈ dyadicIoc M, ‖β m‖) := by
                apply Finset.sum_congr rfl; intro k _
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = _ := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (2 * K * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (2 ^ kB)) *
            (2 * L * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (2 ^ kB)) *
            (2 * M * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (2 ^ kB)) := by
          have h1 := mul_le_mul_of_nonneg_left (hsum_f K η hK1 hK_le hη) (by norm_num : (0 : ℝ) ≤ 2)
          have h2 := mul_le_mul h1 (hsum_f L lam hL1 hL_le hlam) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact mul_le_mul h2 (hsum_f M β hM1 hM_le hβ) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 16 * (K * L * M) * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) := by
          rw [show 3 * 2 ^ kB = 2 ^ kB + 2 ^ kB + 2 ^ kB by ring, pow_add, pow_add]; ring
      _ ≤ 16 * (c₂ * x) * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKLM_hi (by norm_num)) (by positivity)
      _ = _ := by ring
  have hcardQ : (Qset.card : ℝ) ≤ 2 * X₀ := by
    have h1 : Qset.card ≤ ⌊2 * Q⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by linarith)).trans (by linarith))
  have hX0_pos : 0 < X₀ := by linarith
  have hlogX0_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  have hlog_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow (by linarith) (Real.log_le_log hxpos hx_small.le) hA.le
  calc ∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖
      ≤ (Qset.card : ℝ) * (16 * c₂ * x * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB)) :=
        (Finset.sum_le_sum htriv_q).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (2 * X₀) * (16 * c₂ * x * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB)) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ ≤ (32 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB)) * x * ((Real.log X₀) ^ A / (Real.log x) ^ A) := by
        have h1 : 1 ≤ (Real.log X₀) ^ A / (Real.log x) ^ A := (one_le_div (Real.rpow_pos_of_pos (by linarith) A)).mpr hlog_le
        have hnn_l : 0 ≤ (32 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB)) * x :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hX0_pos.le) (pow_nonneg hlogX0_nn _)) hxpos.le
        exact (le_mul_of_one_le_right hnn_l h1).trans_eq' (by ring)
    _ ≤ (64 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A) * (x / (Real.log x) ^ A) := by
        have hnn : 0 ≤ c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A * (x / (Real.log x) ^ A) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc₂.le hX0_pos.le) (pow_nonneg hlogX0_nn _))
            (Real.rpow_nonneg hlogX0_pos.le A)) (div_nonneg hxpos.le (Real.rpow_nonneg (by linarith) A))
        linarith [show (32 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB)) * x * ((Real.log X₀) ^ A / (Real.log x) ^ A) =
            32 * (c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A * (x / (Real.log x) ^ A)) by ring,
          show (64 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A) * (x / (Real.log x) ^ A) =
            64 * (c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A * (x / (Real.log x) ^ A)) by ring]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma triple_dispersion_Smain_sq
    (a : ℤ) {B₀ x Q E K L M : ℝ}
    (hB₀ : 1 ≤ B₀) (hx : 16 ≤ x) (hM1 : 1 ≤ M) (hMx : M ≤ 2 * x)
    (hQ1 : 1 ≤ Q) (hE1 : 1 ≤ E)
    {α β : ℕ → ℂ} (hβ : DivisorBounded B₀ β) :
    ((1 / ((sqfreeDyadic E).card : ℝ)) *
      ∑ e ∈ sqfreeDyadic E, ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)‖) ^ 2 ≤
      (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊))) *
        (∑ e ∈ sqfreeDyadic E,
          ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            bumpFun ((q : ℝ) / Q) *
              ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
                bumpFun ((m : ℝ) / M) *
                  let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
                  ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
                    ‖∑ n ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n => Nat.Coprime n e),
                        α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                          (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2) := by
  let kB : ℕ := ⌈B₀⌉₊
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set Qset := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hcardE_ge : E / 200 ≤ ((sqfreeDyadic E).card : ℝ) := sqfreeDyadic_card_ge hE1
  have hcardE_pos : 0 < ((sqfreeDyadic E).card : ℝ) := by linarith
  let S_main : ℝ := (1 / ((sqfreeDyadic E).card : ℝ)) *
    ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
      ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)‖
  let S' : ℝ := ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      bumpFun ((q : ℝ) / Q) *
        ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
          bumpFun ((m : ℝ) / M) *
            let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
            ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
              ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
                  α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                    (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2
  change S_main ^ 2 ≤ (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) * S'
  have hterm_eq : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset,
      ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)‖ ≤
      ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
        let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
        ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
          ‖β m‖ * ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
            α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
              (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ := by
    intro e he q hq
    have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1; omega
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; have : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast); omega
    have hqa : Nat.Coprime q a.natAbs := (Finset.mem_filter.mp hq).2
    have hrew : (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)) =
        ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
          let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
          ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
            β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0)) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro m _
      by_cases hmq : Nat.Coprime m q
      · simp only [eq_true hmq, ↓reduceIte]
        have h1 : ∀ n ∈ I.filter (fun n => Nat.Coprime n e),
            α n * apWeightC a q (m * n) =
              let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
              ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
                α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                  (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0)) := by
          intro n hn
          rw [apWeightC_eq_sum_lifts hq1 he1 hqa (Finset.mem_filter.mp hn).2]
          simp only [eq_true hmq, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      · simp only [eq_false hmq, ↓reduceIte]
        have h0 : ∀ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n) = 0 := by
          intro n hn
          rw [apWeightC_eq_sum_lifts hq1 he1 hqa (Finset.mem_filter.mp hn).2]
          simp only [eq_false hmq, ↓reduceIte, mul_zero]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, mul_zero]
    rw [hrew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [norm_mul]
  let Wsq (e q : ℕ) : ℝ := ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
    let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
    ∑ _b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)), ‖β m‖ ^ 2
  let Vsq (e q : ℕ) : ℝ := ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
    let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
    ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
      ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
        α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
          (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2
  have hcs_eq : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset,
      (∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
        let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
        ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
          ‖β m‖ * ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
            α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
              (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖) ≤
      Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q) := by
    intro e _ q _
    have h1 : (∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q),
          let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
          ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
            ‖β m‖ * ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖) ^ 2 ≤
        Wsq e q * Vsq e q := by
      let Bm (m : ℕ) : Finset ℕ := (Finset.range (q * e)).filter
        (fun b => b % q = ((a * ((m : ZMod q)⁻¹ : ZMod q)).val) % q ∧ Nat.Coprime b (q * e))
      let S_mb := ((dyadicIoc M).filter (fun m => Nat.Coprime m q)).sigma Bm
      have hL : (∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q), ∑ b ∈ Bm m,
            ‖β m‖ * ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
              α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖) =
          ∑ p ∈ S_mb, ‖β p.1‖ * ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
            α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (p.2 : ℤ)) then (1 : ℂ) else 0) -
              (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ := by
        symm; exact Finset.sum_sigma _ _ _
      have hW : Wsq e q = ∑ p ∈ S_mb, ‖β p.1‖ ^ 2 := by
        symm; exact Finset.sum_sigma _ _ _
      have hV : Vsq e q = ∑ p ∈ S_mb, ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
          α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (p.2 : ℤ)) then (1 : ℂ) else 0) -
            (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2 := by
        symm; exact Finset.sum_sigma _ _ _
      rw [hL, hW, hV]
      exact Finset.sum_mul_sq_le_sq_mul_sq S_mb _ _
    have hWnn : 0 ≤ Wsq e q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hVnn : 0 ≤ Vsq e q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_sq : (Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q)) ^ 2 = Wsq e q * Vsq e q := by
      rw [mul_pow, Real.sq_sqrt hWnn, Real.sq_sqrt hVnn]
    rw [← hrhs_sq] at h1
    exact (sq_le_sq₀
      (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg (β m)) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp h1
  have hcs_outer : (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q)) ^ 2 ≤
      (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Wsq e q) * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Vsq e q) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (sqfreeDyadic E ×ˢ Qset)
      (fun p => Real.sqrt (Wsq p.1 p.2)) (fun p => Real.sqrt (Vsq p.1 p.2))
    have hr1 : (∑ p ∈ sqfreeDyadic E ×ˢ Qset, Real.sqrt (Wsq p.1 p.2) ^ 2) =
        ∑ p ∈ sqfreeDyadic E ×ˢ Qset, Wsq p.1 p.2 :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hr2 : (∑ p ∈ sqfreeDyadic E ×ˢ Qset, Real.sqrt (Vsq p.1 p.2) ^ 2) =
        ∑ p ∈ sqfreeDyadic E ×ˢ Qset, Vsq p.1 p.2 :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rwa [hr1, hr2] at h1
  have hV_le_S' : (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Vsq e q) ≤ S' := by
    apply Finset.sum_le_sum; intro e _
    have hQsub : Qset ⊆ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs) := by
      intro q hq
      obtain ⟨hqI, hqa⟩ := Finset.mem_filter.mp hq
      have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
      have h23 : ⌊2 * Q⌋₊ ≤ ⌊3 * Q⌋₊ := Nat.floor_mono (by linarith)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hqI).1; omega, (Finset.mem_Ioc.mp hqI).2.trans h23⟩, hqa⟩
    refine (Finset.sum_le_sum fun q hq => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => mul_nonneg (bumpFun_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (bumpFun_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
    have hqI := (Finset.mem_filter.mp hq).1
    have hq_lo : 1 ≤ (q : ℝ) / Q := (one_le_div hQpos).mpr (lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast (Finset.mem_Ioc.mp hqI).1)).le
    have hq_hi : (q : ℝ) / Q ≤ 2 := (div_le_iff₀ hQpos).mpr ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hqI).2).trans (Nat.floor_le (by linarith)))
    rw [bumpFun_eq_one hq_lo hq_hi, one_mul]
    have hMsub : (dyadicIoc M).filter (fun m => Nat.Coprime m q) ⊆ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q) := by
      intro m hm
      obtain ⟨hmI, hmq⟩ := Finset.mem_filter.mp hm
      have hfl1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_cast)
      have h24 : ⌊2 * M⌋₊ ≤ ⌊4 * M⌋₊ := Nat.floor_mono (by linarith)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hmI).1; omega, (Finset.mem_Ioc.mp hmI).2.trans h24⟩, hmq⟩
    refine (Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => mul_nonneg (bumpFun_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hmI := (Finset.mem_filter.mp hm).1
    have hm_lo : 1 ≤ (m : ℝ) / M := (one_le_div hMpos).mpr (lt_of_lt_of_le (Nat.lt_floor_add_one M) (by exact_mod_cast (Finset.mem_Ioc.mp hmI).1)).le
    have hm_hi : (m : ℝ) / M ≤ 2 := (div_le_iff₀ hMpos).mpr ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hmI).2).trans (Nat.floor_le (by linarith)))
    rw [bumpFun_eq_one hm_lo hm_hi, one_mul]
  have hW_bd : (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Wsq e q) ≤
      1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by
    have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hlog2M : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ 5 * Real.log x := by
      have h2Mx : (⌊2 * M⌋₊ : ℝ) ≤ 8 * x := (Nat.floor_le (by linarith)).trans (by linarith)
      have hlog8 : Real.log 8 ≤ 3 * Real.log x := by
        have h8x : (8 : ℝ) ≤ x ^ (3 : ℕ) :=
          (by norm_num : (8 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
        have := Real.log_le_log (by norm_num) h8x; rw [Real.log_pow] at this; push_cast at this; linarith
      have h1 := Real.log_le_log (by exact_mod_cast h2M1) h2Mx
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1; linarith
    have hβ2 : (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) ≤ 2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by
      have hsubM : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
        have hfl1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_cast)
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
      calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (m.divisors.card : ℝ) ^ (2 * kB) :=
            (Finset.sum_le_sum fun m hm => by
              have h1 := (hβ m (Finset.mem_Icc.mp (hsubM hm)).1).trans
                (divisors_rpow_le_pow_ceil (Finset.mem_Icc.mp (hsubM hm)).1 (by linarith))
              calc ‖β m‖ ^ 2 ≤ ((m.divisors.card : ℝ) ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
                _ = _ := by rw [← pow_mul, mul_comm kB 2]).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _))
        _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ (2 * kB)) := sum_divisors_pow_le_log (2 * kB) h2M1
        _ ≤ 2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)) :=
            mul_le_mul (Nat.floor_le (by linarith))
              (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h2M1 : (1 : ℝ) ≤ ⌊2 * M⌋₊); linarith) hlog2M _)
              (pow_nonneg (by have := Real.log_nonneg (by exact_mod_cast h2M1 : (1 : ℝ) ≤ ⌊2 * M⌋₊); linarith) _)
              (by linarith)
    have hW_eq : ∀ e ∈ sqfreeDyadic E, ∀ q ∈ Qset, Wsq e q ≤ (2 * E) * (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB))) := by
      intro e he q hq
      have he2 : (e : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2).trans (Nat.floor_le (by linarith))
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; have : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast); omega
      dsimp [Wsq]
      have hcardB : ∀ m : ℕ, (((Finset.range (q * e)).filter (fun b => b % q = ((a * ((m : ZMod q)⁻¹ : ZMod q)).val) % q ∧ Nat.Coprime b (q * e))).card : ℝ) ≤ 2 * E := by
        intro m
        set r : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val) % q
        have hsubB : (Finset.range (q * e)).filter (fun b => b % q = r ∧ Nat.Coprime b (q * e)) ⊆
            (Finset.range e).image (fun k => r + k * q) := by
          intro b hb
          obtain ⟨hbR, hbmod, _⟩ := Finset.mem_filter.mp hb
          have hblt := Finset.mem_range.mp hbR
          refine Finset.mem_image.mpr ⟨b / q, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq1).mpr (by rw [mul_comm]; exact hblt)), ?_⟩
          have hdiv := Nat.div_add_mod b q; rw [hbmod] at hdiv; linarith
        have hc : ((Finset.range (q * e)).filter (fun b => b % q = r ∧ Nat.Coprime b (q * e))).card ≤ e :=
          (Finset.card_le_card hsubB).trans (Finset.card_image_le.trans (by simp))
        exact (Nat.cast_le.mpr hc).trans he2
      calc _ ≤ ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q), (2 * E) * ‖β m‖ ^ 2 :=
            Finset.sum_le_sum fun m _ => by
              rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcardB m) (sq_nonneg _)
        _ = (2 * E) * ∑ m ∈ (dyadicIoc M).filter (fun m => Nat.Coprime m q), ‖β m‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (2 * E) * ∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left hβ2 (by linarith)
    have hcardQ : (Qset.card : ℝ) ≤ 2 * Q := by
      have h1 : Qset.card ≤ ⌊2 * Q⌋₊ := (Finset.card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    have hE_ratio : E / ((sqfreeDyadic E).card : ℝ) ≤ 200 := by rw [div_le_iff₀ hcardE_pos]; linarith
    calc (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Wsq e q)
        ≤ (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * (((sqfreeDyadic E).card : ℝ) * (2 * Q) * ((2 * E) * (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc _ ≤ ∑ _e ∈ sqfreeDyadic E, ∑ _q ∈ Qset, (2 * E) * (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB))) :=
                Finset.sum_le_sum fun e he => Finset.sum_le_sum fun q hq => hW_eq e he q hq
            _ = ((sqfreeDyadic E).card : ℝ) * (Qset.card : ℝ) * ((2 * E) * (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)))) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardQ (Nat.cast_nonneg _)) (by positivity)
      _ = 8 * (E / ((sqfreeDyadic E).card : ℝ)) * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by
          have hce : ((sqfreeDyadic E).card : ℝ) ≠ 0 := hcardE_pos.ne'
          have h1 : (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * ((sqfreeDyadic E).card : ℝ) = 1 / ((sqfreeDyadic E).card : ℝ) := by
            field_simp [hce]
          calc (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 *
                  (((sqfreeDyadic E).card : ℝ) * (2 * Q) * ((2 * E) * (2 * M * (5 * Real.log x) ^ (2 ^ (2 * kB)))))
              = ((1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * ((sqfreeDyadic E).card : ℝ)) *
                  (8 * E * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) := by ring
            _ = (1 / ((sqfreeDyadic E).card : ℝ)) * (8 * E * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) := by rw [h1]
            _ = 8 * (E / ((sqfreeDyadic E).card : ℝ)) * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by ring
      _ ≤ 8 * 200 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by
          have h1 := mul_le_mul_of_nonneg_left hE_ratio (by norm_num : (0 : ℝ) ≤ 8)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hMpos.le) hQpos.le)
            (pow_nonneg (by linarith) _)
      _ = 1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) := by ring
  have hSmain_le : S_main ≤ (1 / ((sqfreeDyadic E).card : ℝ)) * ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => Finset.sum_le_sum fun q hq =>
      (hterm_eq e he q hq).trans (hcs_eq e he q hq)) (div_nonneg zero_le_one hcardE_pos.le)
  calc S_main ^ 2
      ≤ ((1 / ((sqfreeDyadic E).card : ℝ)) * ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg zero_le_one hcardE_pos.le)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) hSmain_le 2
    _ = (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Real.sqrt (Wsq e q) * Real.sqrt (Vsq e q)) ^ 2 := mul_pow _ _ _
    _ ≤ (1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * ((∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Wsq e q) * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Vsq e q)) :=
        mul_le_mul_of_nonneg_left hcs_outer (sq_nonneg _)
    _ = ((1 / ((sqfreeDyadic E).card : ℝ)) ^ 2 * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Wsq e q)) * (∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset, Vsq e q) := by ring
    _ ≤ (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) * S' :=
        mul_le_mul hW_bd hV_le_S' (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hQpos.le) (pow_nonneg (by linarith) _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem triple_dispersion_E
    (a : ℤ) (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C C_log C_Δ : ℝ, 0 < C ∧ 0 < C_log ∧ 0 < C_Δ ∧
      ∀ (x Q E K L M Δ : ℝ) (H₁ H₂ : ℕ),
        16 ≤ x →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        1 ≤ Q → Q ≤ x →
        1 ≤ E → E ≤ x →
        6 * Q * E ≤ K * L / (Real.log x) ^ C_log →
        0 ≤ Δ → Δ ≤ K * L / (Real.log x) ^ C_Δ →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₁ : ℝ) →
        (Q / M) * x ^ (ε / 100) - 1 ≤ (H₂ : ℝ) →
        ∀ (η lam β : ℕ → ℂ),
          DivisorBounded B₀ η → DivisorBounded B₀ lam → DivisorBounded B₀ β →
          RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
          SiegelWalfiszAt B₀ C_SW K η →
          ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖trilinearDisc a q K L M η lam β‖ ≤
            C * (x / (Real.log x) ^ A +
              (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
                M * Real.sqrt (Q *
                  (‖tripleE1 a Q E M K L H₁ (convSeq K L η lam)‖ +
                   ‖tripleE2 a Q E M K L Δ H₂ (convSeq K L η lam)‖))) := by
  let kB : ℕ := ⌈B₀⌉₊
  let A' : ℝ := 2 * A + (2 ^ (2 * kB) : ℝ) + 4
  have hA' : 0 < A' := by dsimp [A']; positivity
  obtain ⟨C_drop, hCdrop, hdrop⟩ := dispersion_drop_coprime_e a A B₀ hA hB₀
  obtain ⟨C_1, hC1, hS1⟩ := dispersion_S1_sub_SMT a ε A' B₀ hε hA' hB₀
  obtain ⟨C_2, hC2, hS2⟩ := dispersion_S2_sub_SMT a ε A' B₀ hε hA' hB₀
  obtain ⟨C_3, C_log, C_Δ, hC3, hClog, hCΔ, hS3⟩ := dispersion_S3_sub_SMT a ε A' B₀ C_SW hε hA' hB₀
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let X₀ : ℝ := max (max 16 ((max 1 c₂ + 2) ^ (1 / ε) + 1)) ((2 * (a.natAbs : ℝ) + 16) / c₁ + 1)
  have hX0_ge16 : 16 ≤ X₀ := (le_max_left 16 _).trans (le_max_left _ _)
  let C_small : ℝ := 64 * c₂ * X₀ * (Real.log (2 * c₂ * X₀ + 2) + 1) ^ (3 * 2 ^ kB) * (Real.log X₀) ^ A
  let C_err : ℝ := C_drop * c₂ + Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂
  let C_exp : ℝ := Real.sqrt (3200 * (5 : ℝ) ^ (2 ^ (2 * kB)))
  let C_main : ℝ := max 1 (C_small + C_err + C_exp)
  have hX0_log : 0 < Real.log X₀ := Real.log_pos (by linarith)
  have hCsmall_pos : 0 < C_small := by
    have hlog2 : 0 ≤ Real.log (2 * c₂ * X₀ + 2) := Real.log_nonneg (by nlinarith)
    dsimp [C_small]; positivity
  refine ⟨C_main, C_log, C_Δ, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), hClog, hCΔ, ?_⟩
  intro x Q E K L M Δ H₁ H₂ hx hKLM_lo hKLM_hi hK hL hM hQ1 hQx hE1 hEx hQE hΔ0 hΔ_le hH1 hH2 η lam β hη hlam hβ hηr hlamr hsw
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1.le hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1.le hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1.le hε.le).trans hM
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  set Qset := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  by_cases hx_small : x < X₀
  ·
    have hCsm_le : C_small ≤ C_main :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ C_err + C_exp)).trans_eq (by ring) |>.trans (le_max_right 1 _)
    calc ∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖
        ≤ C_small * (x / (Real.log x) ^ A) :=
          triple_dispersion_small_x a hA hB₀ hc₂ hx hx_small hKLM_hi hK1 hL1 hM1 hQ1 hQx hη hlam hβ
      _ ≤ C_main * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hCsm_le (by positivity)
      _ ≤ C_main * (x / (Real.log x) ^ A + _) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  ·
    push Not at hx_small
    have haKLM : 2 * (a.natAbs : ℝ) + 16 ≤ K * L * M := by
      have h1 : (2 * (a.natAbs : ℝ) + 16) / c₁ ≤ x := (le_trans (by linarith) (le_max_right _ _)).trans hx_small
      have h2 : 2 * (a.natAbs : ℝ) + 16 ≤ c₁ * x := ((div_le_iff₀ hc₁).mp h1).trans_eq (mul_comm x c₁)
      linarith
    have hx_eps_gt : max 1 c₂ + 2 ≤ x ^ ε := by
      have h1 : (max 1 c₂ + 2) ^ (1 / ε) ≤ x :=
        ((le_trans (by linarith) (le_max_right 16 _)).trans (le_max_left _ _)).trans hx_small
      calc max 1 c₂ + 2 = ((max 1 c₂ + 2) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ x ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
    have hc2_le_xeps : c₂ ≤ x ^ ε := ((le_max_right 1 c₂).trans (by linarith)).trans hx_eps_gt
    have hc2x_le : c₂ * x ≤ x * x ^ ε := (mul_le_mul_of_nonneg_right hc2_le_xeps hxpos.le).trans_eq (mul_comm _ _)
    have hKLx : K * L ≤ 2 * x := by
      have h1 : K * L ≤ c₂ * x / M := (le_div_iff₀ hMpos).mpr hKLM_hi
      have h2 : c₂ * x / M ≤ c₂ * x / x ^ ε := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hxpos ε) hM
      have h3 : c₂ * x / x ^ ε ≤ x := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr hc2x_le
      linarith
    have hMx : M ≤ 2 * x := by
      have h1 : M ≤ c₂ * x / (K * L) := (le_div_iff₀ (by positivity)).mpr (by linarith [show M * (K * L) = K * L * M by ring])
      have hKL_ge : x ^ ε ≤ K * L := hK.trans (le_mul_of_one_le_right (by positivity) hL1)
      have h2 : c₂ * x / (K * L) ≤ c₂ * x / x ^ ε := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hxpos ε) hKL_ge
      have h3 : c₂ * x / x ^ ε ≤ x := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr hc2x_le
      linarith
    set α : ℕ → ℂ := convSeq K L η lam
    have hα : DivisorBounded (2 * B₀ + 1) α := convSeq_divisorBounded hK1 hL1 (by linarith) hη hlam
    have hrough : RoughSupported (z0Param x) α := convSeq_roughSupported hηr hlamr
    set I := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
    have hcardE_ge : E / 200 ≤ ((sqfreeDyadic E).card : ℝ) := sqfreeDyadic_card_ge hE1
    have hcardE_pos : 0 < ((sqfreeDyadic E).card : ℝ) := by linarith

    let S_main : ℝ := (1 / ((sqfreeDyadic E).card : ℝ)) *
      ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
        ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)‖
    let S_drop : ℝ := (1 / ((sqfreeDyadic E).card : ℝ)) *
      ∑ e ∈ sqfreeDyadic E, ∑ q ∈ Qset,
        ‖∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)‖
    have hsplit_e : (∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖) ≤ S_main + S_drop := by
      have havg : (∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖) =
          (1 / ((sqfreeDyadic E).card : ℝ)) * ∑ _e ∈ sqfreeDyadic E, ∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcardE_pos.ne']
      rw [havg]; dsimp [S_main, S_drop]; rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro q _
      rw [trilinearDisc_eq_convSeq hK1 hL1 η lam β]
      have hsp : (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I, α n * apWeightC a q (m * n)) =
          (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => Nat.Coprime n e), α n * apWeightC a q (m * n)) +
          (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ I.filter (fun n => ¬ Nat.Coprime n e), α n * apWeightC a q (m * n)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
        rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
      rw [hsp]; exact norm_add_le _ _
    have hdrop_bd : S_drop ≤ C_drop * c₂ * x / (Real.log x) ^ A :=
      (hdrop x Q E K L M α β hx (by linarith) hK1 hL1 hM1 hKLx hMx hQ1 hQx hE1 hEx hα hβ hrough).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKLM_hi hCdrop.le) (by positivity)) |>.trans_eq (by ring)

    let S' : ℝ := ∑ e ∈ sqfreeDyadic E,
      ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        bumpFun ((q : ℝ) / Q) *
          ∑ m ∈ (Finset.Icc 1 ⌊4 * M⌋₊).filter (fun m => Nat.Coprime m q),
            bumpFun ((m : ℝ) / M) *
              let c : ℕ := ((a * ((m : ZMod q)⁻¹ : ZMod q)).val)
              ∑ b ∈ (Finset.range (q * e)).filter (fun b => b % q = c % q ∧ Nat.Coprime b (q * e)),
                ‖∑ n ∈ I.filter (fun n => Nat.Coprime n e),
                    α n * ((if ((q * e : ℕ) : ℤ) ∣ ((n : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) -
                      (if Nat.Coprime n (q * e) then ((1 / ((q * e).totient : ℝ) : ℝ) : ℂ) else 0))‖ ^ 2
    have hSmain_sq : S_main ^ 2 ≤ (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) * S' :=
      triple_dispersion_Smain_sq a hB₀ hx hM1 hMx hQ1 hE1 hβ

    have hS'_bd : S' ≤ (C_1 + 2 * C_2 + C_3) * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A') +
        2 * M * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖) := by
      have hre : S' = (tripleS1 a Q E M K L α - 2 * tripleS2 a Q E M K L α + tripleS3 a Q E M K L α).re :=
        smoothed_dispersion_eq_re a Q E M K L α
      rw [hre]
      have hid : tripleS1 a Q E M K L α - 2 * tripleS2 a Q E M K L α + tripleS3 a Q E M K L α =
          (tripleS1 a Q E M K L α - tripleSMT a Q E M K L α) -
          2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
          (tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) -
          2 * (((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
          (((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) := by ring
      rw [hid]
      have hle_norm : ∀ z : ℂ, z.re ≤ ‖z‖ := fun z => Complex.re_le_norm z
      have hb1 := hS1 x Q E K L M α hx hK hL hM hKLx hQ1 hQx hE1 hEx hα
      have hb2 := hS2 x Q E K L M H₁ α hx hK hL hM hKLx hQ1 hQx hE1 hEx hH1 hα
      have hb3 := hS3 x Q E K L M Δ H₂ η lam hx haKLM hK hL hM hKLx hMx hQ1 hQx hE1 hEx hQE hΔ0 hΔ_le hH2 hη hlam hηr hlamr hsw
      have htri : ‖(tripleS1 a Q E M K L α - tripleSMT a Q E M K L α) -
            2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
            (tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) -
            2 * (((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
            (((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α)‖ ≤
          ‖tripleS1 a Q E M K L α - tripleSMT a Q E M K L α‖ +
          2 * ‖tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α‖ +
          ‖tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α‖ +
          2 * M * ‖tripleE1 a Q E M K L H₁ α‖ + M * ‖tripleE2 a Q E M K L Δ H₂ α‖ := by
        have ht1 := norm_add_le ((tripleS1 a Q E M K L α - tripleSMT a Q E M K L α) -
            2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
            (tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α) -
            2 * (((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α)) (((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α)
        have ht2 := norm_sub_le ((tripleS1 a Q E M K L α - tripleSMT a Q E M K L α) -
            2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α) +
            (tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α))
            (2 * (((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α))
        have ht3 := norm_add_le ((tripleS1 a Q E M K L α - tripleSMT a Q E M K L α) -
            2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α))
            (tripleS3 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α)
        have ht4 := norm_sub_le (tripleS1 a Q E M K L α - tripleSMT a Q E M K L α)
            (2 * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α))
        have hn2 : ‖(2 : ℂ) * (tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α)‖ =
            2 * ‖tripleS2 a Q E M K L α - tripleSMT a Q E M K L α - ((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α‖ := by
          rw [norm_mul, Complex.norm_ofNat]
        have hnE1 : ‖(2 : ℂ) * (((M : ℝ) : ℂ) * tripleE1 a Q E M K L H₁ α)‖ = 2 * M * ‖tripleE1 a Q E M K L H₁ α‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hMpos.le, mul_assoc]
        have hnE2 : ‖((M : ℝ) : ℂ) * tripleE2 a Q E M K L Δ H₂ α‖ = M * ‖tripleE2 a Q E M K L Δ H₂ α‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        linarith
      have hE2nn : 0 ≤ M * ‖tripleE2 a Q E M K L Δ H₂ α‖ := mul_nonneg hMpos.le (norm_nonneg _)
      calc _ ≤ _ := (hle_norm _).trans htri
        _ ≤ (C_1 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A') +
              2 * (C_2 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A')) +
              C_3 * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A')) +
            (2 * M * ‖tripleE1 a Q E M K L H₁ α‖ + 2 * M * ‖tripleE2 a Q E M K L Δ H₂ α‖) := by linarith
        _ = _ := by ring

    have hSmain_bd : S_main ≤
        Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂ * (x / (Real.log x) ^ A) +
        C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
          Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) := by
      set U : ℝ := (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) *
        ((C_1 + 2 * C_2 + C_3) * M * (K * L) ^ 2 / (Q * (Real.log x) ^ A'))
      set V : ℝ := (1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB))) *
        (2 * M * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))
      have hUnn : 0 ≤ U :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hQpos.le) (pow_nonneg (by linarith) _))
          (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hMpos.le) (sq_nonneg _))
            (mul_nonneg hQpos.le (Real.rpow_nonneg (by linarith) A')))
      have hVnn : 0 ≤ V :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hQpos.le) (pow_nonneg (by linarith) _))
          (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hSmain_nn : 0 ≤ S_main :=
        mul_nonneg (div_nonneg zero_le_one hcardE_pos.le)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have hsq_uv : S_main ^ 2 ≤ U + V := by
        refine hSmain_sq.trans ?_
        have hfac_nn : 0 ≤ 1600 * M * Q * (5 * Real.log x) ^ (2 ^ (2 * kB)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) hQpos.le) (pow_nonneg (by linarith) _)
        exact (mul_le_mul_of_nonneg_left hS'_bd hfac_nn).trans_eq (mul_add _ _ _)
      have hsqrt_le : S_main ≤ Real.sqrt U + Real.sqrt V := by
        have h1 : S_main ^ 2 ≤ (Real.sqrt U + Real.sqrt V) ^ 2 := by
          have hexp : (Real.sqrt U + Real.sqrt V) ^ 2 = U + V + 2 * Real.sqrt U * Real.sqrt V := by
            rw [add_sq, Real.sq_sqrt hUnn, Real.sq_sqrt hVnn]; ring
          have h2uv : 0 ≤ 2 * Real.sqrt U * Real.sqrt V :=
            mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg U)) (Real.sqrt_nonneg V)
          linarith
        exact (sq_le_sq₀ hSmain_nn (add_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg V))).mp h1
      have hC123_nn : 0 ≤ 1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (by linarith)
      have hU_le : Real.sqrt U ≤ Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂ * (x / (Real.log x) ^ A) := by
        have hlog_save : (Real.log x) ^ (2 ^ (2 * kB)) / (Real.log x) ^ A' ≤ 1 / ((Real.log x) ^ A) ^ 2 := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) A') (sq_pos_of_pos (Real.rpow_pos_of_pos (by linarith) A)),
            one_mul, ← Real.rpow_natCast (Real.log x), ← Real.rpow_natCast ((Real.log x) ^ A) 2,
            ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [A']; push_cast; linarith)
        have hU_sq : U ≤ (Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂ * (x / (Real.log x) ^ A)) ^ 2 := by
          calc U = (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * (K * L * M) ^ 2 *
                  ((Real.log x) ^ (2 ^ (2 * kB)) / (Real.log x) ^ A') := by
                dsimp only [U]; rw [mul_pow]; field_simp [hQpos.ne']
            _ ≤ (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * (c₂ * x) ^ 2 * (1 / ((Real.log x) ^ A) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by linarith) hMpos.le) hKLM_hi 2) hC123_nn)
                  hlog_save (div_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) A'))
                  (mul_nonneg hC123_nn (sq_nonneg _))
            _ = (Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂ * (x / (Real.log x) ^ A)) ^ 2 := by
                conv_rhs => rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hC123_nn]
                ring
        have hrhs_nn : 0 ≤ Real.sqrt (1600 * (5 : ℝ) ^ (2 ^ (2 * kB)) * (C_1 + 2 * C_2 + C_3)) * c₂ * (x / (Real.log x) ^ A) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc₂.le) (div_nonneg hxpos.le (Real.rpow_nonneg (by linarith) A))
        exact (Real.sqrt_le_sqrt hU_sq).trans_eq (Real.sqrt_sq hrhs_nn)
      have hV_le : Real.sqrt V ≤ C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
          Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) := by
        have hlog_ge1 : (1 : ℝ) ≤ (Real.log x) ^ (2 ^ (2 * kB)) := one_le_pow₀ hlogx_gt1.le
        have h3200_nn : 0 ≤ 3200 * (5 : ℝ) ^ (2 ^ (2 * kB)) := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
        have hQE_nn : 0 ≤ Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖) :=
          mul_nonneg hQpos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
        have hV_sq : V ≤ (C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
            Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖)))) ^ 2 := by
          have hpow : (Real.log x) ^ (2 ^ (2 * kB)) ≤ ((Real.log x) ^ (2 ^ (2 * kB))) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hlog_ge1
          calc V = (3200 * (5 : ℝ) ^ (2 ^ (2 * kB))) * (Real.log x) ^ (2 ^ (2 * kB)) *
                  (M ^ 2 * (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) := by
                dsimp only [V]; rw [mul_pow]; ring
            _ ≤ (3200 * (5 : ℝ) ^ (2 ^ (2 * kB))) * ((Real.log x) ^ (2 ^ (2 * kB))) ^ 2 *
                  (M ^ 2 * (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h3200_nn) (mul_nonneg (sq_nonneg _) hQE_nn)
            _ = (C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
                  Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖)))) ^ 2 := by
                dsimp only [C_exp]
                conv_rhs => rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h3200_nn, Real.sq_sqrt hQE_nn]
                ring
        have hrhs_nn : 0 ≤ C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
            Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) :=
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hMpos.le) (Real.sqrt_nonneg _))
        exact (Real.sqrt_le_sqrt hV_sq).trans_eq (Real.sqrt_sq hrhs_nn)
      linarith
    have hCerr_nn : 0 ≤ C_err := add_nonneg (mul_nonneg hCdrop.le hc₂.le) (mul_nonneg (Real.sqrt_nonneg _) hc₂.le)
    have hCexp_nn : 0 ≤ C_exp := Real.sqrt_nonneg _
    have hCerr_le : C_err ≤ C_main := (by linarith : C_err ≤ C_small + C_err + C_exp).trans (le_max_right 1 _)
    have hCexp_le : C_exp ≤ C_main := (by linarith : C_exp ≤ C_small + C_err + C_exp).trans (le_max_right 1 _)
    calc ∑ q ∈ Qset, ‖trilinearDisc a q K L M η lam β‖
        ≤ S_main + S_drop := hsplit_e
      _ ≤ C_err * (x / (Real.log x) ^ A) +
            C_exp * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
              Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) := by
          dsimp only [C_err]; linarith [show C_drop * c₂ * x / (Real.log x) ^ A = (C_drop * c₂) * (x / (Real.log x) ^ A) by ring]
      _ ≤ C_main * (x / (Real.log x) ^ A) +
            C_main * ((Real.log x) ^ (2 ^ (2 * kB)) * M *
              Real.sqrt (Q * (‖tripleE1 a Q E M K L H₁ α‖ + ‖tripleE2 a Q E M K L Δ H₂ α‖))) := add_le_add (mul_le_mul_of_nonneg_right hCerr_le (div_nonneg hxpos.le (Real.rpow_nonneg (by linarith) A)))

            (mul_le_mul_of_nonneg_right hCexp_le (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hMpos.le) (Real.sqrt_nonneg _)))
      _ = _ := by rw [← mul_add]

end Square

open Real in
theorem log_overhead {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ b ≤ x ^ t := by
  have h := (isLittleO_log_rpow_rpow_atTop b ht).bound (inv_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with x hx h₁
  simp only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (Real.log_pos h₁) _),
    abs_of_pos (rpow_pos_of_pos (zero_lt_one.trans h₁) _)] at hx
  exact (mul_le_mul_of_nonneg_left hx hc.le).trans_eq (by rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul])

theorem switched_level_bound {x Q E K L ε : ℝ} (hx : 1 ≤ x)
    (hk : 0 < K) (hl : 0 < L) (hε : ε ≤ 1 / 1000)
    (hQ : Q ≤ x ^ ((11 : ℝ) / 21)) (hK : K ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hprod : Q * x ^ ε ≤ K * L) (he : E = max 1 (K ^ 2 * L / x ^ (1 - ε / 2))) :
    Q * E * x ^ ε ≤ K * L := by
  have hx' := zero_lt_one.trans_le hx
  have hroom : Q * K * x ^ ε ≤ x ^ (1 - ε / 2) := by
    calc
      _ ≤ x ^ ((11 : ℝ) / 21) * x ^ ((3 : ℝ) / 7 + ε) * x ^ ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul hQ hK hk.le (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hx', ← Real.rpow_add hx']
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hε])
  rw [he]
  rcases le_total 1 (K ^ 2 * L / x ^ (1 - ε / 2)) with h | h
  · rw [max_eq_right h]
    calc
      _ = (Q * K * x ^ ε / x ^ (1 - ε / 2)) * (K * L) := by ring
      _ ≤ 1 * (K * L) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hroom (by positivity)) (by positivity)
      _ = K * L := one_mul _
  · rw [max_eq_left h, mul_one]
    exact hprod

theorem absorb_square {x Q U M A ε C₁ C₂ c₂ P₁ P₂ : ℝ} {m : ℕ}
    (hx : 1 < x) (hQ : 0 < Q) (hu : 0 < U) (hm : 0 < M)
    (hε : 0 < ε) (ha : 0 < C₁) (hb : 0 < C₂)
    (hprod : U * M ≤ c₂ * x) (hlog : (Real.log x) ^ (A + m) ≤ x ^ (ε / 20))
    (h₁ : P₁ ≤ C₁ * U ^ 2 / (Q * x ^ (ε / 4)))
    (h₂ : P₂ ≤ C₂ * U ^ 2 / (Q * x ^ (ε / 10))) :
    (Real.log x) ^ m * M * Real.sqrt (Q * (P₁ + P₂)) ≤
      Real.sqrt (C₁ + C₂) * c₂ * (x / (Real.log x) ^ A) := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have h₁' : P₁ ≤ C₁ * U ^ 2 / (Q * x ^ (ε / 10)) := by
    refine h₁.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hε])) hQ.le
  have hr : Q * (P₁ + P₂) ≤ (C₁ + C₂) * (U / x ^ (ε / 20)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁' h₂) hQ.le).trans_eq ?_
    rw [show ε / 10 = ε / 20 + ε / 20 by ring, Real.rpow_add hx']
    field_simp
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_mul (by positivity : 0 ≤ C₁ + C₂), Real.sqrt_sq (by positivity)] at hs
  have hratio : (Real.log x) ^ m / x ^ (ε / 20) ≤ 1 / (Real.log x) ^ A := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    rwa [Real.rpow_add hl, Real.rpow_natCast] at hlog
  calc
    _ ≤ (Real.log x) ^ m * M * (Real.sqrt (C₁ + C₂) * (U / x ^ (ε / 20))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = Real.sqrt (C₁ + C₂) * ((Real.log x) ^ m / x ^ (ε / 20)) * (U * M) := by ring
    _ ≤ Real.sqrt (C₁ + C₂) * (1 / (Real.log x) ^ A) * (c₂ * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hprod (by positivity) (by positivity)
    _ = _ := by ring

def LemmaTripleCombinedHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 1 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q K L M : ℝ), 16 ≤ x →
          c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
          x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q → Q ≤ x ^ ((11 : ℝ) / 21) →
          Q * x ^ ε ≤ K * L →
          L ≤ K →
          ((K * L ≤ x ^ ((4 : ℝ) / 7 - ε) ∧ K ≤ (K * L) ^ ((3 : ℝ) / 4)) ∨
           (x ^ ((1 : ℝ) / 7) ≤ L ∧ K ≤ x ^ ((3 : ℝ) / 7 + ε) ∧
            K * L ≤ x ^ ((3 : ℝ) / 5 + ε) ∧ K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 2 * ε))) →
          ∀ (η lam β : ℕ → ℂ),
            DivisorBounded B₀ η → DivisorBounded B₀ lam → DivisorBounded B₀ β →
            RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
            SiegelWalfiszAt B₀ C_SW K η →
            ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖trilinearDisc a q K L M η lam β‖ ≤
            C * x / (Real.log x) ^ A

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem lemmaTripleCombined : LemmaTripleCombinedHyp := by
  intro a ha ε A B c₁ c₂ Csw hε hε' hA hb hc₁ hc
  obtain ⟨D, s, t, hd, _, _, hdisp⟩ := triple_dispersion_E
    a ε A B c₁ c₂ Csw hε hA hb hc₁ hc
  obtain ⟨P₁, hp₁, hone⟩ := triple_bfi_simple a ha ε (2 * B + 1) c₁ c₂
    hε hε' (by linarith only [hb]) hc₁ hc
  obtain ⟨X, P₂, _, hp₂, htwo⟩ := triple_bfi_e2 a ha ε B c₁ c₂ hε hε' hb hc₁ hc
  let m : ℕ := 2 ^ (2 * ⌈B⌉₊)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((log_overhead hε (by norm_num : (0 : ℝ) < 6) s).and
      ((log_overhead (by positivity : 0 < ε / 100) zero_lt_one t).and
        ((log_overhead (by positivity : 0 < ε / 20) zero_lt_one (A + m)).and
          ((tendsto_rpow_atTop (by positivity : 0 < ε / 100)).eventually
            (eventually_ge_atTop (2 : ℝ))))))
  let Z := max X Y
  let Csmall := 64 * c₂ * Z * (Real.log (2 * c₂ * Z + 2) + 1) ^ (3 * 2 ^ ⌈B⌉₊) * (Real.log Z) ^ A
  let Clarge := D * (1 + Real.sqrt (P₁ + P₂) * c₂)
  have hc₂ := hc₁.trans_le hc
  have hlarge : 0 < Clarge := by unfold Clarge; positivity
  refine ⟨max Clarge Csmall, hlarge.trans_le (le_max_left _ _), ?_⟩
  intro x Q K L M hx hlo hhi hK hL hM hq hQ hprod horder hregion
    η lam β hη hlam hβ hηr hlamr hsw
  have hx' : 1 < x := by linarith only [hx]
  have hxp := zero_lt_one.trans hx'
  have hlog := Real.log_pos hx'
  have hk := (Real.one_le_rpow hx'.le hε.le).trans hK
  have hl := (Real.one_le_rpow hx'.le hε.le).trans hL
  have hm := (Real.one_le_rpow hx'.le hε.le).trans hM
  have hk' := zero_lt_one.trans_le hk
  have hl' := zero_lt_one.trans_le hl
  have hm' := zero_lt_one.trans_le hm
  have hq' : 1 ≤ Q :=
    (Real.one_le_rpow hx'.le (by linarith only [hε'] : 0 ≤ 1 / 2 - ε / 2)).trans hq
  have hqp := zero_lt_one.trans_le hq'
  have hqx : Q ≤ x :=
    hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num)).trans_eq (Real.rpow_one x))
  by_cases hz : x < Z
  · have hbound := triple_dispersion_small_x a hA hb hc₂ hx hz hhi hk hl hm hq' hqx hη hlam hβ
    refine hbound.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right Clarge Csmall) (by positivity)
  have hz' := not_lt.mp hz
  obtain ⟨hs, ht, hmLog, h₂⟩ := hY x ((le_max_right _ _).trans hz')
  rw [one_mul] at ht hmLog
  let E := max 1 (K ^ 2 * L / x ^ (1 - ε / 2))
  let Δ := K * L / x ^ (ε / 100)
  let H := ⌊(Q / M) * x ^ (ε / 100)⌋₊
  have he : 1 ≤ E := le_max_left _ _
  have he' := zero_lt_one.trans_le he
  have hkl : K * L ≤ x ^ ((3 : ℝ) / 5 + ε) := by
    rcases hregion with ⟨h,_⟩ | ⟨_,_,h,_⟩
    · exact h.trans (Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith only [hε]))
    · exact h
  have hk37 : K ≤ x ^ ((3 : ℝ) / 7 + ε) := by
    rcases hregion with ⟨h,h'⟩ | ⟨_,h,_,_⟩
    · have h₁ := Real.rpow_le_rpow (mul_pos hk' hl').le h (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_mul hxp.le] at h₁
      exact (h'.trans h₁).trans (Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith only [hε]))
    · exact h
  have hroom := switched_level_bound (E := E) hx'.le hk' hl' hε' hQ hk37 hprod rfl
  have hex : E ≤ x := by
    calc
      _ ≤ Q * E := le_mul_of_one_le_left he'.le hq'
      _ ≤ Q * E * x ^ ε :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx'.le hε.le)
      _ ≤ K * L := hroom
      _ ≤ x := hkl.trans
        ((Real.rpow_le_rpow_of_exponent_le hx'.le (by linarith only [hε'] : 3 / 5 + ε ≤ 1)).trans_eq
          (Real.rpow_one _))
  have hlevel : 6 * Q * E ≤ K * L / (Real.log x) ^ s := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = Q * E * (6 * (Real.log x) ^ s) := by ring
      _ ≤ Q * E * x ^ ε := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := hroom
  have hgap : Δ ≤ K * L / (Real.log x) ^ t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ht
  have hhalf : Δ ≤ K * L / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hh : (Q / M) * x ^ (ε / 100) - 1 ≤ (H : ℝ) := (Nat.sub_one_lt_floor _).le
  have hh' : (H : ℝ) ≤ (Q / M) * x ^ (ε / 100) := Nat.floor_le (by positivity)
  have hbound := hdisp x Q E K L M Δ H H hx hlo hhi hK hL hM hq' hqx he hex
    hlevel hΔ hgap hh hh η lam β hη hlam hβ hηr hlamr hsw
  have h₁ := hone x Q E K L M H hx hlo hhi hK hL hM hq' hQ hprod hkl he hex hh'
    (convSeq K L η lam) (convSeq_divisorBounded hk hl (by linarith only [hb]) hη hlam)
  have h₂' := htwo x Q E K L M Δ H η lam ((le_max_left _ _).trans hz')
    hlo hhi hK hL hM hq hQ hprod horder hregion rfl le_rfl hhalf hh hh' hη hlam
  have hsq := absorb_square (m := m) hx' hqp (mul_pos hk' hl') hm' hε hp₁ hp₂ hhi hmLog h₁ h₂'
  refine hbound.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hd.le).trans ?_)
  calc
    _ = Clarge * (x / (Real.log x) ^ A) := by unfold Clarge; ring
    _ ≤ max Clarge Csmall * (x / (Real.log x) ^ A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := by rw [mul_div_assoc]

end
end MaynardReduction.TripleDispersion
