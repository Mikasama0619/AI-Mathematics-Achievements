import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ColorCost

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

/-- The primewise argument follows AlpogeAquilaCutoffGap with a finite exceptional range. -/
theorem local_divisor {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      (e : ℝ)+1 ≤ (if p < T then B else 1) * (((p : ℝ)^e)^δ) := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (2:ℝ)))
  let r := (2:ℝ)^δ-1
  have hr : 0 < r := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
  let B := max 1 r⁻¹
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨⌈t⌉₊,B,hb,?_⟩
  intro p hp e
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have he : ((p : ℝ)^e)^δ = ((p : ℝ)^δ)^e := by
    rw [← Real.rpow_natCast_mul hp0.le,← Real.rpow_mul_natCast hp0.le,mul_comm]
  rw [he]
  split
  · have h1 : 1+r ≤ (p : ℝ)^δ := by
      simpa [r] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hp' hd.le
    have h2 := (one_add_mul_le_pow (show (-2:ℝ) ≤ r by linarith) e).trans
      (pow_le_pow_left₀ (by positivity) h1 e)
    have h3 : 1 ≤ B*r := (inv_le_iff_one_le_mul₀ hr).mp (le_max_right 1 r⁻¹)
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B))
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) e)]
  · next h =>
    rw [one_mul]
    have h1 : t ≤ (p : ℝ) := Nat.ceil_le.mp (not_lt.mp h)
    have h2 : (e : ℝ)+1 ≤ 2^e := by exact_mod_cast (Nat.lt_two_pow_self (n := e))
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (ht _ h1) _)

theorem factor_rpow {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    (∏ p ∈ n.primeFactors, (((p : ℝ)^n.factorization p)^δ)) = (n : ℝ)^δ := by
  have hprod (S : Finset ℕ) : (∏ p ∈ S, (((p : ℝ)^n.factorization p)^δ)) =
      (∏ p ∈ S, (p : ℝ)^n.factorization p)^δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp,prod_insert hp,ih,Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod]
  have he : ∏ p ∈ n.primeFactors, p^n.factorization p = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
  have hf := congrArg (fun y : ℕ => (y : ℝ)) he
  simp only [Nat.cast_prod,Nat.cast_pow] at hf
  rw [hf]

theorem divisor_bound : DivisorInput := by
  intro δ hd
  obtain ⟨T,B,hb,h⟩ := local_divisor hd
  refine ⟨B^T,by positivity,?_⟩
  intro n hn
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  apply (Finset.prod_le_prod₀ (s := n.primeFactors) (f := fun p => (n.factorization p : ℝ)+1) (fun _ _ => by positivity)
    (fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (n.factorization p))).trans
  rw [prod_mul_distrib,factor_rpow hn.ne',← prod_filter,prod_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hb
  have hs : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  simpa using card_le_card hs

end FactorRow
end MaynardReduction
