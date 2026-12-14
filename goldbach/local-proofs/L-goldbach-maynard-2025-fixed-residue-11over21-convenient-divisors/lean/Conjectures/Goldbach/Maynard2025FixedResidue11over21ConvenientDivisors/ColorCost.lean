import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Separate
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem divisor_lower {n : ℕ} (hn : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have h : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hp
  omega

theorem factor_limit {X D : ℕ} (hd : ∀ n ≤ X^4, n.divisors.card ≤ D)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ X^4) (hb' : b ≤ X^4) :
    a.primeFactors.card+b.primeFactors.card ≤ Nat.log 2 (D^2) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add,sq]
  exact Nat.mul_le_mul ((divisor_lower ha).trans (hd a ha'))
    ((divisor_lower hb).trans (hd b hb'))

theorem colors_subpower (hdiv : DivisorInput) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ X : ℕ, 2 ≤ X → (X : ℝ) ≤ x →
      ∃ k : ℕ, (colorCount k (X^4) : ℝ) ≤ C*x^t ∧
        ∀ a b : ℕ, 0 < a → 0 < b → a ≤ X^4 → b ≤ X^4 →
          a.primeFactors.card+b.primeFactors.card ≤ k := by
  have hh : 0 < t/2 := by positivity
  obtain ⟨C,hC,h⟩ := uniform_divisors hdiv hh
  refine ⟨C,hC,?_⟩
  filter_upwards [tile_slack hh,eventually_gt_atTop (1 : ℝ)] with x hlog hx
  intro X hX hXx
  obtain ⟨D,hD,hdiv',hd⟩ := h X hX
  refine ⟨Nat.log 2 (D^2),?_,fun _ _ ha hb ha' hb' => factor_limit hdiv' ha hb ha' hb'⟩
  have hx' : 0 < x := by linarith
  have hp : 2^Nat.log 2 (D^2) ≤ D^5 :=
    (Nat.pow_log_le_self _ (by positivity : D^2 ≠ 0)).trans
      (Nat.pow_le_pow_right hD (by decide))
  have h₁ : ((2^Nat.log 2 (D^2) : ℕ) : ℝ) ≤ C*x^(t/2) :=
    (Nat.cast_le.mpr hp).trans (by
      rw [Nat.cast_pow]
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hXx hh.le) hC.le))
  have hsq : ((X^2 : ℕ) : ℝ) ≤ x^6 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) hXx 2).trans (pow_le_pow_right₀ hx.le (by decide))
  have h₂ : (((Nat.log 2 (X^4)+1 : ℕ) : ℝ)) ≤ x^(t/2) := by
    have he := hlog (X^2) (Nat.one_le_pow _ _ (by omega)) hsq
    rw [← pow_mul,show 2*2 = 4 by decide] at he
    rw [Nat.cast_add,Nat.cast_one]
    have h0 : (1:ℝ) ≤ (Nat.log 2 (X^4) : ℝ)+1 := by simp
    have hle := pow_le_pow_right₀ h0 (show 1 ≤ 3 by decide)
    rw [pow_one] at hle
    linarith only [he,hle,h0]
  unfold colorCount
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  rw [mul_assoc,← Real.rpow_add hx',add_halves]

structure RawFamily (T : Family) (V U K : Finset ℤ) (X : ℕ) : Prop where
  modulus : ∀ q ∈ V, 0 < q
  members : ∀ q ∈ V, ∀ p ∈ T q, p.1 ∈ U ∧ p.2 ∈ K ∧ 0 < p.1 ∧ p.2 ≠ 0 ∧
    0 < shifted q p ∧ p.1.natAbs ≤ X ∧ p.2.natAbs ≤ X ∧ (shifted q p).natAbs ≤ X
  cop : ∀ q ∈ V, ∀ p ∈ T q, IsCoprime (shifted q p) p.1

variable {T : Family} {V U K : Finset ℤ} {X : ℕ}

theorem RawFamily.size (h : RawFamily T V U K X) {q : ℤ} (hq : q ∈ V) :
    (T q).card ≤ X^2 := by
  have he : ((Icc 1 X) ×ˢ (Icc 1 X)).card = X^2 := by simp [sq]
  rw [← he]
  apply card_le_card_of_injOn fun p => (p.1.natAbs,(shifted q p).natAbs)
  · intro p hp
    obtain ⟨_,_,hn,_,hu,hx,_,hy⟩ := h.members q hq p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn.ne',hx⟩,mem_Icc.mpr ⟨Int.natAbs_pos.mpr hu.ne',hy⟩⟩
  intro p hp z hz heq
  obtain ⟨_,_,hn,_,hu,_,_,_⟩ := h.members q hq p hp
  obtain ⟨_,_,hm,_,hv,_,_,_⟩ := h.members q hq z hz
  have h₁ : p.1 = z.1 := by have := (Prod.mk.inj heq).1; omega
  have h₂ : shifted q p = shifted q z := by have := (Prod.mk.inj heq).2; omega
  rw [shifted,shifted,h₁] at h₂
  exact Prod.ext h₁ (mul_right_cancel₀ (h.modulus q hq).ne' (add_left_cancel h₂))

theorem RawFamily.candidates (h : RawFamily T V U K X) (hx : 2 ≤ X) {k : ℕ}
    (hk : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ X^4 → b ≤ X^4 →
      a.primeFactors.card+b.primeFactors.card ≤ k) :
    Candidates T V U K X k (X^4) := by
  have hp : 0 < X := by omega
  have he : X ≤ X^4 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 4 by decide)
  refine ⟨h.modulus,fun _ hq => (h.size hq).trans (Nat.pow_le_pow_right hp (by decide)),
    h.members,h.cop,?_⟩
  intro q hq p hp'
  obtain ⟨_,_,hn,_,hu,hx',_,hy⟩ := h.members q hq p hp'
  exact hk _ _ (by omega) (by omega) (hy.trans he) (hx'.trans he)

end FactorRow
end MaynardReduction
