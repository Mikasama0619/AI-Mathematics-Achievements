import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleTrap
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSingle

/-
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328,
PrepLemmas, TripleDivisorSieve and TripleSmoothPrepPart1.lean, Apache-2.0. The harmonic
input to Brun is proved directly below by a finite squarefree Rankin shift,
rather than importing the Mertens chain. All dyadic and divisor estimates
use our trilinear interface.
-/
namespace MaynardReduction.TripleDispersion

open Finset Filter
open scoped BigOperators Classical

noncomputable section

lemma div_totient_le_two_mul_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log (q : ℝ)) :=
  (SwitchSqrt.div_totient_le_two_log_add_one q hq).trans (by linarith)

def y0Param (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / Real.log (Real.log x))

def IsRoughGe (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)

def tripleSmoothDisc (a : ℤ) (q : ℕ) (x K M : ℝ) (L₁ L₂ : ℕ) (η β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
    ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)),
      η k * β m * apWeightC a q (k * m * ℓ)

-- The strict cutoff and the closed cutoff only differ when the threshold
-- is itself prime. Select the exact initial segment before forming Brun.
def roughEdge (strict : Bool) (z : ℝ) : ℕ → Prop :=
  if strict then IsRoughGt z else IsRoughGe z

def edgeDisc (strict : Bool) (a : ℤ) (q : ℕ) (x K M : ℝ) (L₁ L₂ : ℕ) (η β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
    ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (roughEdge strict (z0Param x)),
      η k * β m * apWeightC a q (k * m * ℓ)

lemma edgeDisc_closed (a : ℤ) (q : ℕ) (x K M : ℝ) (L₁ L₂ : ℕ) (η β : ℕ → ℂ) :
    edgeDisc false a q x K M L₁ L₂ η β = tripleSmoothDisc a q x K M L₁ L₂ η β := rfl

set_option maxHeartbeats 700000 in
lemma sum_alternating_choose (r K : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) =
      (-1 : ℝ) ^ K * (Nat.choose (r - 1) K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hr1 : r = (r - 1) + 1 := by omega
    have hPascal : Nat.choose r (k + 1) = Nat.choose (r - 1) k + Nat.choose (r - 1) (k + 1) := by
      conv_lhs => rw [hr1]
      exact Nat.choose_succ_succ (r - 1) k
    rw [hPascal, Nat.cast_add, pow_succ]
    ring

def brunWeight (z : ℝ) (K : ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ K then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma sum_divisors_brunWeight (z : ℝ) (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, brunWeight z K d) =
      let S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
      if S.card = 0 then (1 : ℝ)
      else (-1 : ℝ) ^ K * (Nat.choose (S.card - 1) K : ℝ) := by
  dsimp only
  set S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  have hn0 : n ≠ 0 := by omega

  let GoodD := n.divisors.filter (fun d => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ K)
  have hFilter : (∑ d ∈ n.divisors, brunWeight z K d) =
      ∑ d ∈ GoodD, (ArithmeticFunction.moebius d : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => rfl
  rw [hFilter]
  let PowK := S.powerset.filter (fun E => E.card ≤ K)
  have hBij : GoodD = PowK.image (fun E => ∏ p ∈ E, p) := by
    ext d
    simp only [GoodD, PowK, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hdDiv, hsq, hsm, hcard⟩
      refine ⟨d.primeFactors, ⟨?_, hcard⟩, ?_⟩
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.mem_divisors.mp hdDiv).1
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn0⟩, hsm p hp⟩
      · exact Nat.prod_primeFactors_of_squarefree hsq
    · rintro ⟨E, ⟨hES, hcard⟩, rfl⟩
      have hEpr : ∀ p ∈ E, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1
      have hSq : Squarefree (∏ p ∈ E, p) := by
        have hAux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert q t hqt ih =>
            intro hT
            rw [Finset.prod_insert hqt]
            have hqPr := hT q (Finset.mem_insert_self _ _)
            have htPr : ∀ p ∈ t, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
            exact (Nat.squarefree_mul hcop).mpr ⟨hqPr.squarefree, ih htPr⟩
        exact hAux E hEpr
      have hpf : (∏ p ∈ E, p).primeFactors = E := Nat.primeFactors_prod hEpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_, hn0⟩, hSq, ?_, by rw [hpf]; exact hcard⟩
      · have hProdDvd : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ∣ n) → (∏ p ∈ T, p) ∣ n := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert q t hqt ih =>
            intro hT
            rw [Finset.prod_insert hqt]
            have hq := hT q (Finset.mem_insert_self _ _)
            have ht := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hq.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => hqt (h ▸ hp))
            exact hcop.mul_dvd_of_dvd_of_dvd hq.2 ht
        exact hProdDvd E fun p hp => ⟨hEpr p hp, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1⟩
      · intro p hp; rw [hpf] at hp; exact (Finset.mem_filter.mp (hES hp)).2
  rw [hBij, Finset.sum_image]
  · have hMob : ∀ E ∈ PowK, (ArithmeticFunction.moebius (∏ p ∈ E, p) : ℝ) = (-1 : ℝ) ^ E.card := by
      intro E hE
      have hES : E ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hEpr : ∀ p ∈ E, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1
      induction E using Finset.induction_on with
      | empty => simp
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt, Finset.card_insert_of_notMem hqt]
        have hqPr := hEpr q (Finset.mem_insert_self _ _)
        have htPr : ∀ p ∈ t, p.Prime := fun p hp => hEpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
        have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [hmul, Int.cast_mul, ArithmeticFunction.moebius_apply_prime hqPr]
        have htMem : t ∈ PowK := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.subset_insert q t).trans hES),
           (Finset.card_le_card (Finset.subset_insert q t)).trans (Finset.mem_filter.mp hE).2⟩
        rw [ih htMem (Finset.subset_insert q t |>.trans hES) htPr, pow_succ]
        push_cast; ring
    rw [Finset.sum_congr rfl hMob]

    have hGroup : (∑ E ∈ PowK, (-1 : ℝ) ^ E.card) =
        ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
      have hFib := (Finset.sum_fiberwise_of_maps_to (s := PowK) (t := Finset.range (K + 1))
        (g := Finset.card) (f := fun E => (-1 : ℝ) ^ E.card)
        (fun E hE => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hE).2))).symm
      rw [hFib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLe : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hFiltEq : PowK.filter (fun E => E.card = j) = S.powersetCard j := by
        ext E; simp only [PowK, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hjLe⟩, h2⟩
      rw [hFiltEq]
      have hConst : ∀ E ∈ S.powersetCard j, (-1 : ℝ) ^ E.card = (-1 : ℝ) ^ j := fun E hE => by
        rw [(Finset.mem_powersetCard.mp hE).2]
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hGroup]
    by_cases h0 : S.card = 0
    · simp only [h0, ite_true]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
        simp [this]
      · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h0'
    · simp only [h0, ite_false]
      exact sum_alternating_choose S.card K (Nat.pos_of_ne_zero h0)
  · intro E₁ h1 E₂ h2 heq
    have hE1pr : ∀ p ∈ E₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hp)).1
    have hE2pr : ∀ p ∈ E₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hp)).1
    have hpf1 : (∏ p ∈ E₁, p).primeFactors = E₁ := Nat.primeFactors_prod hE1pr
    have hpf2 : (∏ p ∈ E₂, p).primeFactors = E₂ := Nat.primeFactors_prod hE2pr
    dsimp only at heq
    rw [← hpf1, ← hpf2, heq]

set_option maxHeartbeats 700000 in
lemma brunWeight_sieve_bounds (z : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (IsRoughGt z n → (∑ d ∈ n.divisors, brunWeight z (2 * m) d) = 1 ∧
                     (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) = 1) ∧
    (¬ IsRoughGt z n → (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) ≤ 0 ∧
                       0 ≤ (∑ d ∈ n.divisors, brunWeight z (2 * m) d)) := by
  have hEv := sum_divisors_brunWeight z (2 * m) hn
  have hOd := sum_divisors_brunWeight z (2 * m + 1) hn
  let S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  have hRoughIff : IsRoughGt z n ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hr p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      exact not_lt.mpr hle (hr p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf))
    · intro hempty p hpr hdvd
      by_contra! hle
      exact hempty p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hle⟩)
  constructor
  · intro hr
    have h0 : S.card = 0 := hRoughIff.mp hr
    exact ⟨by simpa [S, h0] using hEv, by simpa [S, h0] using hOd⟩
  · intro hnr
    have hne : S.card ≠ 0 := fun h => hnr (hRoughIff.mpr h)
    have hOd' : (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) =
        -((Nat.choose (S.card - 1) (2 * m + 1) : ℝ)) := by
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simpa [S, hne, h1] using hOd
    have hEv' : (∑ d ∈ n.divisors, brunWeight z (2 * m) d) =
        (Nat.choose (S.card - 1) (2 * m) : ℝ) := by
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      simpa [S, hne, h1] using hEv
    rw [hOd', hEv']
    exact ⟨by linarith [show (0 : ℝ) ≤ (Nat.choose (S.card - 1) (2 * m + 1) : ℝ) by positivity], by positivity⟩

end
end MaynardReduction.TripleDispersion

namespace MaynardReduction.TripleDivisor

open Finset Filter MaynardReduction.TripleDispersion
open scoped BigOperators Classical

noncomputable section

-- A finite Rankin shift suffices. This does not require a lower prime
-- density theorem, an Euler product over all primes or a Mertens package.
set_option maxHeartbeats 700000 in
private lemma dirichlet_price {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 - t⁻¹) ≤ 1 + t := by
  let r : ℝ := -1 - t⁻¹
  have hr : r < -1 := sub_lt_self _ (inv_pos.mpr ht)
  have hs : ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ r) =
      1 + ∑ d ∈ Finset.Ico 1 n, (((d+1 : ℕ) : ℝ) ^ r) := by
    intro n
    induction n with
    | zero => omega
    | succ m ih =>
      intro _
      by_cases hm : m = 0
      · subst m
        simp
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hm1,
          ih hm1, add_assoc]
  change (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ r) ≤ _
  rw [hs N hN]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hf : AntitoneOn (fun y : ℝ => y ^ r) (Set.Icc ((1 : ℕ) : ℝ) N) := by
    intro u hu v _ huv
    exact Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by norm_num) hu.1) huv (by linarith only [hr])
  refine add_le_add le_rfl ((AntitoneOn.sum_le_integral_Ico hN hf).trans ?_)
  rw [Nat.cast_one, integral_rpow (Or.inr ⟨hr.ne, ?_⟩), Real.one_rpow]
  · rw [show r + 1 = -t⁻¹ by dsimp only [r]; ring, div_neg, div_inv_eq_mul]
    linarith only [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (-t⁻¹)) ht.le]
  · rw [Set.uIcc_of_le hN']
    exact fun h => (by norm_num : ¬ (1 : ℝ) ≤ 0) h.1

set_option maxHeartbeats 1300000 in
private lemma squarefree_price {t : ℝ} (ht : 0 < t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 + (p : ℝ) ^ (-1 - t⁻¹)) ≤ 1 + t := by
  let r : ℝ := -1 - t⁻¹
  let m (E : Finset ℕ) := ∏ p ∈ E, p
  let N := m P
  have hpr (E : Finset ℕ) (hE : E ∈ P.powerset) : ∀ p ∈ E, p.Prime :=
    fun p hp => hP p (mem_powerset.mp hE hp)
  have hN : 1 ≤ N := Nat.succ_le_of_lt
    (Finset.prod_pos fun p hp => (hP p hp).pos)
  have hinj : Set.InjOn m (P.powerset : Set (Finset ℕ)) := by
    intro E hE F hF h
    have a : (m E).primeFactors = E := Nat.primeFactors_prod (hpr E hE)
    have b : (m F).primeFactors = F := Nat.primeFactors_prod (hpr F hF)
    exact a.symm.trans ((congrArg Nat.primeFactors h).trans b)
  have hsub : P.powerset.image m ⊆ Finset.Icc 1 N := by
    intro d hd
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hd
    have hpos : 0 < m E := Finset.prod_pos fun p hp => (hpr E hE p hp).pos
    have hdvd : m E ∣ N := Finset.prod_dvd_prod_of_subset E P (fun n => n) (mem_powerset.mp hE)
    exact mem_Icc.mpr ⟨hpos, Nat.le_of_dvd hN hdvd⟩
  have hprod (E : Finset ℕ) : ∏ p ∈ E, (p : ℝ) ^ r = (m E : ℝ) ^ r := by
    dsimp only [m]
    induction E using Finset.induction_on with
    | empty => simp
    | insert p E hn ih =>
      rw [prod_insert hn, prod_insert hn, Nat.cast_mul, Real.mul_rpow
        (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
  rw [Finset.prod_one_add]
  calc
    _ = ∑ E ∈ P.powerset, (m E : ℝ) ^ r := sum_congr rfl fun E _ => hprod E
    _ = ∑ d ∈ P.powerset.image m, (d : ℝ) ^ r := (Finset.sum_image (f := fun d : ℕ => (d : ℝ) ^ r) hinj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ r :=
      sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ 1 + t := dirichlet_price ht hN

set_option maxHeartbeats 1300000 in
theorem prime_sum_budget {x : ℝ} (hlog : 2 ≤ Real.log x) (hll : 1 ≤ Real.log (Real.log x))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 12 * Real.log (Real.log x) := by
  let t := Real.log x
  have ht : 0 < t := by dsimp only [t]; linarith only [hlog]
  let f (p : ℕ) := (p : ℝ) ^ (-1 - t⁻¹)
  have hf (p : ℕ) : 0 ≤ f p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos (p : ℕ) : 0 < 1 + f p := add_pos_of_pos_of_nonneg zero_lt_one (hf p)
  have hsingle (p : ℕ) (hp : p ∈ P) : (1 : ℝ) / p ≤ 6 * Real.log (1 + f p) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.pos
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
    have hu : f p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1
      (by linarith only [inv_pos.mpr ht])
    have hv : (p : ℝ) ^ t⁻¹ ≤ 3 := by
      rw [Real.rpow_def_of_pos hp0]
      have hlogp : Real.log (p : ℝ) ≤ t := Real.log_le_log hp0 (hP p hp).2
      have hpl := mul_le_mul_of_nonneg_right hlogp (inv_pos.mpr ht).le
      rw [mul_inv_cancel₀ ht.ne'] at hpl
      exact (Real.exp_le_exp.mpr hpl).trans (by linarith only [Real.exp_one_lt_d9])
    have hsmall : (1 : ℝ) / p ≤ 3 * f p := by
      calc
        _ = (p : ℝ) ^ t⁻¹ * f p := by
          dsimp only [f]
          rw [← Real.rpow_add hp0, show t⁻¹ + (-1 - t⁻¹) = -1 by ring, Real.rpow_neg_one, one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right hv (hf p)
    have hv' : f p / 2 ≤ 1 - (1 + f p)⁻¹ := by
      rw [← one_div, one_sub_div (hpos p).ne', add_sub_cancel_left]
      exact div_le_div_of_nonneg_left (hf p) (hpos p) (by linarith only [hu])
    linarith only [hsmall, hv'.trans (Real.one_sub_inv_le_log_of_pos (hpos p))]
  calc
    _ ≤ ∑ p ∈ P, 6 * Real.log (1 + f p) := sum_le_sum hsingle
    _ = 6 * Real.log (∏ p ∈ P, (1 + f p)) := by
      rw [← Finset.mul_sum, Real.log_prod (fun p _ => (hpos p).ne')]
    _ ≤ 6 * Real.log (1 + t) := mul_le_mul_of_nonneg_left (Real.log_le_log
      (prod_pos fun p _ => hpos p) (squarefree_price ht P fun p hp => (hP p hp).1)) (by norm_num)
    _ ≤ 12 * Real.log (Real.log x) := by
      have h' : 1 + t ≤ 2 * t := by dsimp only [t]; linarith only [hlog]
      have hstep := Real.log_le_log (show 0 < 1 + t by positivity) h'
      rw [Real.log_mul (by norm_num) ht.ne'] at hstep
      dsimp only [t] at hstep
      linarith only [hstep, hll, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

set_option maxHeartbeats 400000 in
lemma isRoughGe_iff_isRoughGt_pred {z : ℝ} (hz : 0 < z) (n : ℕ) :
    IsRoughGe z n ↔ IsRoughGt ((Nat.ceil z - 1 : ℕ) : ℝ) n := by
  have hceil_pos : 1 ≤ Nat.ceil z := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz).ne'
  constructor
  · intro h p hp hdvd
    have hpz : z ≤ (p : ℝ) := h p hp hdvd
    have hcp : Nat.ceil z ≤ p := Nat.ceil_le.mpr hpz
    have hlt : Nat.ceil z - 1 < p := by omega
    exact_mod_cast hlt
  · intro h p hp hdvd
    have hlt : ((Nat.ceil z - 1 : ℕ) : ℝ) < (p : ℝ) := h p hp hdvd
    have hlt_n : Nat.ceil z - 1 < p := by exact_mod_cast hlt
    have hcp : Nat.ceil z ≤ p := by omega
    exact (Nat.le_ceil z).trans (by exact_mod_cast hcp)

set_option maxHeartbeats 2100000 in
lemma factorial_mul_sum_powersetCard_prod_le (P : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (K : ℕ) :
    (K.factorial : ℝ) * (∑ E ∈ P.powersetCard K, ∏ p ∈ E, f p) ≤ (∑ p ∈ P, f p) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p) ≤
        (∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q) := by

      have hlhs :
          ((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p) =
          ∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q := by
        rw [mul_sum]
        refine sum_congr rfl fun F hF => ?_
        have hcard : F.card = k + 1 := (mem_powersetCard.mp hF).2
        have hterm : ∀ p ∈ F, f p * ∏ q ∈ F.erase p, f q = ∏ q ∈ F, f q :=
          fun p hp => mul_prod_erase F f hp
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hcard]

      have hrhs_ge :
          ∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q ≤
          (∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q) := by
        rw [sum_mul]
        calc
          (∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q)
            ≤ ∑ E ∈ P.powersetCard k, ∑ p ∈ P, f p * ∏ q ∈ E, f q := by
              refine sum_le_sum fun E hE => ?_
              refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ => ?_
              have hEP : E ⊆ P := (mem_powersetCard.mp hE).1
              exact mul_nonneg (hf p hp) (prod_nonneg fun q hq => hf q (hEP hq))
          _ = ∑ p ∈ P, ∑ E ∈ P.powersetCard k, f p * ∏ q ∈ E, f q := sum_comm
          _ = ∑ p ∈ P, f p * ∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q := by
              refine sum_congr rfl fun p _ => (mul_sum _ _ _).symm
      have heq_bij :
          (∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q) =
          ∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q := by
        have h1 : (∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q) =
            ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun F => F), f x.2 * ∏ q ∈ x.1.erase x.2, f q :=
          (Finset.sum_sigma (P.powersetCard (k + 1)) (fun F => F)
            (fun x => f x.2 * ∏ q ∈ x.1.erase x.2, f q)).symm
        have h2 : (∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q) =
            ∑ x ∈ (P.powersetCard k).sigma (fun E => P \ E), f x.2 * ∏ q ∈ x.1, f q :=
          (Finset.sum_sigma (P.powersetCard k) (fun E => P \ E)
            (fun x => f x.2 * ∏ q ∈ x.1, f q)).symm
        rw [h1, h2]
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨F, p⟩ hx
          obtain ⟨hF, hpF⟩ := mem_sigma.mp hx
          obtain ⟨hFP, hFcard⟩ := mem_powersetCard.mp hF
          refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p F).trans hFP, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hpF, hFcard]; omega
          · exact mem_sdiff.mpr ⟨hFP hpF, notMem_erase p F⟩
        · rintro ⟨F₁, p₁⟩ h₁ ⟨F₂, p₂⟩ h₂ heq
          obtain ⟨_, hp₁⟩ := mem_sigma.mp h₁
          obtain ⟨_, hp₂⟩ := mem_sigma.mp h₂
          have hp : p₁ = p₂ := by simpa using congrArg Sigma.snd heq
          subst hp
          have hE : F₁.erase p₁ = F₂.erase p₁ := by simpa using congrArg Sigma.fst heq
          dsimp only at hp₁ hp₂
          have hF : F₁ = F₂ := by
            rw [← insert_erase hp₁, ← insert_erase hp₂, hE]
          subst hF; rfl
        · rintro ⟨E, p⟩ hy
          obtain ⟨hE, hpSE⟩ := mem_sigma.mp hy
          obtain ⟨hEP, hEcard⟩ := mem_powersetCard.mp hE
          obtain ⟨hpP, hpE⟩ := mem_sdiff.mp hpSE
          refine ⟨⟨insert p E, p⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset hpP hEP, by rw [card_insert_of_notMem hpE, hEcard]⟩,
            mem_insert_self p E⟩, ?_⟩
          simp [erase_insert hpE]
        · rintro ⟨F, p⟩ _; rfl
      rw [hlhs, heq_bij]
      exact hrhs_ge
    calc
      ((k + 1).factorial : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p)
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (k.factorial : ℝ) * ((∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) * ((k.factorial : ℝ) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ k :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)
      _ = (∑ p ∈ P, f p) ^ (k + 1) := (pow_succ' _ k).symm

set_option maxHeartbeats 400000 in
private lemma pow_self_div_factorial_le_exp (K : ℕ) :
    (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
  have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1)
  have hmem : K ∈ range (K + 1) := mem_range.mpr (Nat.lt_succ_self K)
  have h2 := Finset.single_le_sum (f := fun i => (K : ℝ) ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) hmem
  exact h2.trans h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem brun_fundamental_lemma_edge (strict : Bool) (A : ℝ) (_hA : 0 < A) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ lamP lamM : ℕ → ℝ,
          (∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          (∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          (∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1) ∧
          (∀ d, 0 ≤ lamP d - lamM d) ∧
          (∀ n, 1 ≤ n → roughEdge strict (z0Param x) n →
            (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1) ∧
          (∀ n, 1 ≤ n → ¬ roughEdge strict (z0Param x) n →
            (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ (∑ d ∈ n.divisors, lamP d)) ∧
          (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
            C / (Real.log x) ^ A := by

  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hZ0Tend : Tendsto z0Param atTop atTop := by

    have hlog_z0 : Tendsto (fun x : ℝ => Real.log x / (Real.log (Real.log x)) ^ 3) atTop atTop := by
      have h1 : Tendsto (fun y : ℝ => y / (Real.log y) ^ 3) atTop atTop := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num)
        have hpos : Tendsto (fun y : ℝ => (Real.log y) ^ 3 / y) atTop (nhds 0) := by
          simpa using h
        have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (f := fun y : ℝ => (Real.log y) ^ 3 / y)
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpos
            (by filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
                exact div_pos (pow_pos (Real.log_pos hy) 3) (by linarith)))
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
        simp [inv_div]
      exact h1.comp Real.tendsto_log_atTop
    have hexp := Real.tendsto_exp_atTop.comp hlog_z0
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_def, z0Param]
    rw [Real.rpow_def_of_pos (by linarith : 0 < x), mul_one_div]
  let B_mert : ℝ := 11
  let thresh : ℝ := max (max 20 (4 * A + 10)) (100 * Real.exp 2 * (1 + B_mert))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (((hLLTend.eventually_ge_atTop thresh).and (hZ0Tend.eventually_ge_atTop (4 : ℝ))).and
      (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max 100 x₀, by linarith [le_max_left (100 : ℝ) x₀], 1, zero_lt_one, ?_⟩
  intro x hx
  obtain ⟨⟨hLLbig, hZ0_4⟩, hx100⟩ := hx₀ x ((le_max_right 100 x₀).trans hx)
  have hxPos : 0 < x := by linarith
  have hLL20 : 20 ≤ Real.log (Real.log x) :=
    ((le_max_left 20 _).trans (le_max_left _ _)).trans hLLbig
  have hLL_A : 4 * A + 10 ≤ Real.log (Real.log x) :=
    ((le_max_right 20 _).trans (le_max_left _ _)).trans hLLbig
  have hLL_mert : 100 * Real.exp 2 * (1 + B_mert) ≤ Real.log (Real.log x) :=
    (le_max_right _ _).trans hLLbig
  have hLLpos : 0 < Real.log (Real.log x) := by linarith
  have hLogX_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLogX_ge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log hLogX_pos] at this
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hZ0_pos : 0 < z0Param x := by linarith
  let z' : ℕ := if strict then ⌊z0Param x⌋₊ else ⌈z0Param x⌉₊ - 1
  have hz'_pos : 0 < z' := by
    unfold z'
    split
    · exact Nat.floor_pos.mpr (by linarith only [hZ0_4])
    · have hs : (1 : ℕ) < ⌈z0Param x⌉₊ := Nat.lt_ceil.mpr
        (by change (1 : ℝ) < z0Param x; linarith only [hZ0_4])
      omega
  have hz'_le_z0 : (z' : ℝ) ≤ z0Param x := by
    unfold z'
    split
    · exact Nat.floor_le hZ0_pos.le
    · have hceil_lt := Nat.ceil_lt_add_one hZ0_pos.le
      rw [Nat.cast_sub (show 1 ≤ ⌈z0Param x⌉₊ from Nat.ceil_pos.mpr hZ0_pos), Nat.cast_one]
      linarith only [hceil_lt]
  have hedge (n : ℕ) : roughEdge strict (z0Param x) n ↔ IsRoughGt (z' : ℝ) n := by
    cases strict with
    | false => exact isRoughGe_iff_isRoughGt_pred hZ0_pos n
    | true =>
      change IsRoughGt (z0Param x) n ↔ IsRoughGt ((⌊z0Param x⌋₊ : ℕ) : ℝ) n
      constructor
      · intro h p hp hd
        exact (Nat.floor_le hZ0_pos.le).trans_lt (h p hp hd)
      · intro h p hp hd
        have hh := h p hp hd
        exact (Nat.floor_lt hZ0_pos.le).mp (by exact_mod_cast hh)
  let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
  let K : ℕ := 2 * m + 1
  let lamP : ℕ → ℝ := brunWeight (z' : ℝ) (2 * m)
  let lamM : ℕ → ℝ := brunWeight (z' : ℝ) K
  have hK_le : (K : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
    have hmLe : (m : ℝ) ≤ (Real.log (Real.log x)) ^ 2 / 4 := Nat.floor_le (by positivity)
    dsimp only [K]; push_cast; nlinarith [hmLe, hLL20]
  have hK_ge : (Real.log (Real.log x)) ^ 2 / 3 ≤ (K : ℝ) := by
    have hmGt : (Real.log (Real.log x)) ^ 2 / 4 - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (Real.log x)) ^ 2 / 4)]
    dsimp only [K]; push_cast; nlinarith [hmGt, hLL20]
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega

  have hsupp_r : ∀ r : ℕ, (r : ℝ) ≤ (Real.log (Real.log x)) ^ 2 →
      ∀ d : ℕ, brunWeight (z' : ℝ) r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x := by
    intro r hr d hd
    dsimp only [brunWeight] at hd
    split_ifs at hd with hcond
    · rcases hcond with ⟨hsq, hsm, hcard⟩
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; simp at hd
      refine ⟨hd1, ?_⟩
      have hdLe_nat : d ≤ z' ^ r := by
        calc
          d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ ≤ ∏ _p ∈ d.primeFactors, z' :=
            Finset.prod_le_prod fun p hp => by exact_mod_cast hsm p hp
          _ = z' ^ d.primeFactors.card := by simp
          _ ≤ z' ^ r := Nat.pow_le_pow_right hz'_pos hcard
      have hdLe : (d : ℝ) ≤ (z' : ℝ) ^ r := by exact_mod_cast hdLe_nat
      calc
        (d : ℝ) ≤ (z' : ℝ) ^ r := hdLe
        _ ≤ (z0Param x) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hz'_le_z0 r
        _ = x ^ ((r : ℝ) / (Real.log (Real.log x)) ^ 3) := by
            unfold z0Param
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
            congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / Real.log (Real.log x)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            rw [div_le_div_iff₀ (pow_pos hLLpos 3) hLLpos]
            nlinarith [hr, pow_two (Real.log (Real.log x)), pow_succ (Real.log (Real.log x)) 2]
    · exact absurd rfl hd

  have habs_r : ∀ r d : ℕ, |brunWeight (z' : ℝ) r d| ≤ 1 := by
    intro r d; dsimp only [brunWeight]
    split_ifs with hcond
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hcond.1]
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · norm_num

  have hdiff_eq (d : ℕ) :
      lamP d - lamM d =
      if Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (z' : ℝ)) ∧ d.primeFactors.card = K then 1 else 0 := by
    dsimp only [lamP, lamM, brunWeight]
    have hite_t : ∀ (P : Prop) [Decidable P] (a b : ℝ), P → (if P then a else b) = a :=
      fun _ _ _ _ h => by split_ifs; rfl
    have hite_f : ∀ (P : Prop) [Decidable P] (a b : ℝ), ¬ P → (if P then a else b) = b :=
      fun _ _ _ _ h => by split_ifs; rfl
    by_cases h1 : Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (z' : ℝ)
    · by_cases h2 : d.primeFactors.card ≤ 2 * m
      · have h3 : d.primeFactors.card ≤ K := by dsimp only [K]; omega
        have h4 : d.primeFactors.card ≠ K := by dsimp only [K]; omega
        rw [hite_t _ _ _ ⟨h1.1, h1.2, h2⟩, hite_t _ _ _ ⟨h1.1, h1.2, h3⟩,
          hite_f _ _ _ (fun h => h4 h.2.2), sub_self]
      · by_cases h3 : d.primeFactors.card = K
        · have h3le : d.primeFactors.card ≤ K := h3.le
          rw [hite_f _ _ _ (fun h => h2 h.2.2), hite_t _ _ _ ⟨h1.1, h1.2, h3le⟩,
            hite_t _ _ _ ⟨h1.1, h1.2, h3⟩, zero_sub,
            ArithmeticFunction.moebius_apply_of_squarefree h1.1]
          have hcard_eq : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
            rw [ArithmeticFunction.cardFactors_apply]
            change d.primeFactorsList.length = d.primeFactorsList.toFinset.card
            exact (List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList h1.1.ne_zero).mp h1.1)).symm
          rw [hcard_eq, h3]; dsimp only [K]
          rw [Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ, pow_mul]; norm_num
        · have h3not : ¬ d.primeFactors.card ≤ K := by dsimp only [K] at *; omega
          rw [hite_f _ _ _ (fun h => h2 h.2.2), hite_f _ _ _ (fun h => h3not h.2.2),
            hite_f _ _ _ (fun h => h3 h.2.2), sub_zero]
    · rw [hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩), hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩),
        hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩), sub_zero]
  refine ⟨lamP, lamM, hsupp_r (2 * m) (by dsimp only [K] at hK_le; push_cast at hK_le ⊢; linarith),
    hsupp_r K hK_le, fun d => ⟨habs_r (2 * m) d, habs_r K d⟩, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hdiff_eq]; split_ifs <;> norm_num
  · intro n hn hge
    exact (brunWeight_sieve_bounds (z' : ℝ) m hn).1 ((hedge n).mp hge)
  · intro n hn hnge
    have hngt : ¬ IsRoughGt (z' : ℝ) n := fun h => hnge ((hedge n).mpr h)
    exact (brunWeight_sieve_bounds (z' : ℝ) m hn).2 hngt
  ·
    let P : Finset ℕ := (Finset.Icc 2 z').filter Nat.Prime
    have hP_sum_le : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
        ∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) := by
      let Good := (Finset.Icc 1 ⌊y0Param x⌋₊).filter
        (fun d : ℕ => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ (z' : ℝ)) ∧ d.primeFactors.card = K)
      have hfilt : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) =
          ∑ d ∈ Good, (1 : ℝ) / (d : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun d _ => ?_
        rw [hdiff_eq]; split_ifs <;> simp
      rw [hfilt]
      have hmaps : ∀ d ∈ Good, d.primeFactors ∈ P.powersetCard K := by
        intro d hd
        obtain ⟨_, hsq, hsm, hcard⟩ := mem_filter.mp hd
        refine mem_powersetCard.mpr ⟨?_, hcard⟩
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle : p ≤ z' := by exact_mod_cast hsm p hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩
      have hinj : Set.InjOn Nat.primeFactors (Good : Set ℕ) := by
        intro d₁ h₁ d₂ h₂ heq
        have hsq1 := (mem_filter.mp h₁).2.1
        have hsq2 := (mem_filter.mp h₂).2.1
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
      have hsub : Good.image Nat.primeFactors ⊆ P.powersetCard K := by
        intro E hE; obtain ⟨d, hd, rfl⟩ := mem_image.mp hE; exact hmaps d hd
      calc
        (∑ d ∈ Good, (1 : ℝ) / (d : ℝ))
          = ∑ d ∈ Good, ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) := by
              refine sum_congr rfl fun d hd => ?_
              have hsq := (mem_filter.mp hd).2.1
              have hprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
                rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
              rw [hprod, one_div, ← Finset.prod_inv_distrib]
              refine prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
        _ = ∑ E ∈ Good.image Nat.primeFactors, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) :=
              (Finset.sum_image (f := fun E : Finset ℕ => ∏ p ∈ E, (1 : ℝ) / (p : ℝ))
                (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => by positivity

    let S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => by positivity
    have hS_le : S ≤ (1 + B_mert) * Real.log (Real.log x) := by
      change S ≤ (1 + 11) * Real.log (Real.log x)
      rw [show (1 + 11 : ℝ) = 12 by norm_num]
      refine prime_sum_budget hLogX_ge2 (by linarith only [hLL20]) P ?_
      intro p hp
      have hz0_le_x : z0Param x ≤ x := by
        unfold z0Param
        have h1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 :=
          (div_le_one (pow_pos hLLpos 3)).mpr (one_le_pow₀ (by linarith only [hLL20]))
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) h1).trans_eq
          (Real.rpow_one x)
      exact ⟨(mem_filter.mp hp).2, (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans
        (hz'_le_z0.trans hz0_le_x)⟩

    have hfac := factorial_mul_sum_powersetCard_prod_le P (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) K
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have hcomb : (∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤
        (Real.exp 1 * S / (K : ℝ)) ^ K := by
      have h1 : (∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤ S ^ K / (K.factorial : ℝ) :=
        (le_div_iff₀ hfact_pos).mpr (by linarith)
      have h2 : S ^ K / (K.factorial : ℝ) = (S / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hKposR.ne', hfact_pos.ne']
      calc
        _ ≤ S ^ K / (K.factorial : ℝ) := h1
        _ = (S / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := h2
        _ ≤ (S / (K : ℝ)) ^ K * Real.exp (K : ℝ) :=
            mul_le_mul_of_nonneg_left (pow_self_div_factorial_le_exp K) (by positivity)
        _ = (S / (K : ℝ)) ^ K * (Real.exp 1) ^ K := by
            rw [← Real.exp_nat_mul, mul_one]
        _ = (Real.exp 1 * S / (K : ℝ)) ^ K := by
            rw [← mul_pow]; congr 1; ring
    have hratio : Real.exp 1 * S / (K : ℝ) ≤ Real.exp (-1) := by
      have hS_small : S ≤ (1 + B_mert) * Real.log (Real.log x) := hS_le
      have hnum : Real.exp 1 * S ≤ Real.exp 1 * (1 + B_mert) * Real.log (Real.log x) := by
        have := mul_le_mul_of_nonneg_left hS_small (Real.exp_pos 1).le
        linarith
      rw [div_le_iff₀ hKposR]
      have h3 : Real.exp 1 * (1 + B_mert) * Real.log (Real.log x) ≤
          Real.exp (-1) * ((Real.log (Real.log x)) ^ 2 / 3) := by
        have hexp_eq : Real.exp 1 / Real.exp (-1) = Real.exp 2 := by
          rw [← Real.exp_sub]; norm_num
        have hstep : 3 * Real.exp 2 * (1 + B_mert) ≤ Real.log (Real.log x) := by
          have : 0 ≤ Real.exp 2 * (1 + B_mert) := by dsimp only [B_mert]; positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hstep hLLpos.le
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-1)).le
        have hsimpl : Real.exp (-1) * (3 * Real.exp 2 * (1 + B_mert) * Real.log (Real.log x)) =
            3 * (Real.exp 1 * (1 + B_mert) * Real.log (Real.log x)) := by
          have he : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          calc
            Real.exp (-1) * (3 * Real.exp 2 * (1 + B_mert) * Real.log (Real.log x))
              = 3 * ((Real.exp (-1) * Real.exp 2) * (1 + B_mert) * Real.log (Real.log x)) := by ring
            _ = 3 * (Real.exp 1 * (1 + B_mert) * Real.log (Real.log x)) := by rw [he]
        nlinarith [hmul2, hsimpl, sq (Real.log (Real.log x))]
      exact hnum.trans (h3.trans (mul_le_mul_of_nonneg_left hK_ge (Real.exp_pos (-1)).le))
    have hK_ge_A : A * Real.log (Real.log x) ≤ (K : ℝ) := by
      have hA_le : A ≤ Real.log (Real.log x) / 3 := by linarith [hLL_A]
      have h1 : A * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 / 3 := by
        calc
          A * Real.log (Real.log x)
            ≤ (Real.log (Real.log x) / 3) * Real.log (Real.log x) :=
              mul_le_mul_of_nonneg_right hA_le hLLpos.le
          _ = (Real.log (Real.log x)) ^ 2 / 3 := by ring
      exact h1.trans hK_ge
    calc
      (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ))
        ≤ (Real.exp 1 * S / (K : ℝ)) ^ K := hP_sum_le.trans hcomb
      _ ≤ (Real.exp (-1)) ^ K := pow_le_pow_left₀ (by positivity) hratio K
      _ = Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(A * Real.log (Real.log x))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (Real.log x) ^ A := by
          rw [Real.rpow_def_of_pos hLogX_pos, one_div, ← Real.exp_neg]
          congr 1; ring

set_option maxHeartbeats 400000 in
lemma norm_apWeightC_le_elem (a : ℤ) (q n : ℕ) :
    ‖apWeightC a q n‖ ≤
      (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ) := by
  unfold apWeightC apWeightR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) := by
    split_ifs <;> positivity
  have h3 : (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) ≤
      (1 : ℝ) / (Nat.totient q : ℝ) := by split_ifs; exact le_rfl; positivity
  constructor <;> linarith

set_option maxHeartbeats 1300000 in
lemma sum_shifted_divisors_pow_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) ≤
      2 * ((X + a.natAbs : ℕ) : ℝ) * (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ k) := by
  let M : ℕ := X + a.natAbs
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
  let S_pos := S.filter (fun n : ℕ => a < (n : ℤ))
  let S_neg := S.filter (fun n : ℕ => (n : ℤ) < a)
  have hunion : S = S_pos ∪ S_neg := by
    ext n; simp only [S, S_pos, S_neg, mem_union, mem_filter]
    have hne_iff : (n : ℤ) ≠ a ↔ a < (n : ℤ) ∨ (n : ℤ) < a := ne_iff_lt_or_gt.trans or_comm
    tauto
  have hdisj : Disjoint S_pos S_neg := by
    rw [disjoint_left]; intro n h₁ h₂
    have a1 := (mem_filter.mp h₁).2; have a2 := (mem_filter.mp h₂).2; omega
  have hbound_half : ∀ T : Finset ℕ, T ⊆ S →
      Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
      (∑ n ∈ T, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) ≤
        (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
    intro T hTS hinj
    have hsub : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M := by
      intro m hm
      obtain ⟨n, hnT, rfl⟩ := mem_image.mp hm
      obtain ⟨hI, hne⟩ := mem_filter.mp (hTS hnT)
      obtain ⟨_, hnX⟩ := mem_Icc.mp hI
      refine mem_Icc.mpr ⟨by omega, ?_⟩
      dsimp only [M]; omega
    calc
      (∑ n ∈ T, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k))
        = ∑ m ∈ T.image (fun n : ℕ => ((n : ℤ) - a).natAbs), ((m.divisors.card : ℝ) ^ k) :=
          (Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ k)
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ k) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) k
      _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k hM1
  have hinj_pos : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S_pos : Set ℕ) := by
    intro x hx y hy h
    dsimp only at h
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; omega
  have hinj_neg : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S_neg : Set ℕ) := by
    intro x hx y hy h
    dsimp only at h
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; omega
  have hsum_split : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) =
      (∑ n ∈ S_pos, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) +
      (∑ n ∈ S_neg, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) := by
    rw [hunion, sum_union hdisj]
  have h1 := hbound_half S_pos (filter_subset _ _) hinj_pos
  have h2 := hbound_half S_neg (filter_subset _ _) hinj_neg
  linarith

end
end MaynardReduction.TripleDivisor

namespace MaynardReduction.TripleSmooth

open Finset Filter MaynardReduction.TripleDispersion
open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 700000 in
lemma trapBump_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    TripleDivisor.trapBump A B Δ (d * t) = TripleDivisor.trapBump (A / d) (B / d) (Δ / d) t := by
  unfold TripleDivisor.trapBump
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun s => SwitchSqrt.bumpFun ((d * t - (s - 3 * Δ / 2)) / Δ))
    (a := A / d - 2 * (Δ / d)) (b := B / d + 2 * (Δ / d)) (c := d) (d := 0) hd.ne'
  simp only [add_zero, smul_eq_mul] at hsub
  have ha : d * (A / d - 2 * (Δ / d)) = A - 2 * Δ := by field_simp [hd.ne']
  have hb : d * (B / d + 2 * (Δ / d)) = B + 2 * Δ := by field_simp [hd.ne']
  have hfn : (fun u : ℝ => SwitchSqrt.bumpFun ((d * t - (d * u - 3 * Δ / 2)) / Δ)) =
      (fun u : ℝ => SwitchSqrt.bumpFun ((t - (u - 3 * (Δ / d) / 2)) / (Δ / d))) := by
    ext u; congr 1; field_simp [hd.ne', hΔ.ne']
  rw [ha, hb, hfn] at hsub
  have h1 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((d * t - (s - 3 * Δ / 2)) / Δ)) =
      d * ∫ u in (A / d - 2 * (Δ / d))..(B / d + 2 * (Δ / d)),
        SwitchSqrt.bumpFun ((t - (u - 3 * (Δ / d) / 2)) / (Δ / d)) := by
    have := congrArg (d * ·) hsub.symm
    simpa only [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] using this
  rw [h1, ← mul_assoc]
  congr 1
  have hbm : TripleDivisor.bumpMass ≠ 0 := TripleDivisor.bumpMass_pos.ne'
  field_simp [hd.ne', hΔ.ne', hbm]

lemma trapBumpC_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    TripleDivisor.trapBumpC A B Δ (d * t) = TripleDivisor.trapBumpC (A / d) (B / d) (Δ / d) t := by
  unfold TripleDivisor.trapBumpC; rw [trapBump_scale hd hΔ]

lemma norm_trapBumpC_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    ‖TripleDivisor.trapBumpC A B Δ t‖ ≤ 1 := by
  unfold TripleDivisor.trapBumpC
  rw [Complex.norm_real, Real.norm_of_nonneg (TripleDivisor.trapBump_nonneg hAB hΔ t)]
  exact TripleDivisor.trapBump_le_one hAB hΔ t

set_option maxHeartbeats 1300000 in
lemma eventually_log_add_one_rpow_le (K : ℝ) (_hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x + 1) ^ K ≤ x ^ η := by
  let m : ℕ := Nat.ceil K + 1
  have hm_ge : K ≤ (m : ℝ) := by
    have : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    dsimp only [m]; push_cast; linarith only [this]
  have hm_pos : 0 < m := by dsimp only [m]; omega
  let α : ℝ := η / (m : ℝ)
  have hα : 0 < α := div_pos hη (by exact_mod_cast hm_pos)
  have htend : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by simpa using h1
    have hcomp := h2.comp (tendsto_rpow_atTop hα)
    have hscale : Tendsto (fun x : ℝ => (1 / α) * (Real.log (x ^ α) / x ^ α)) atTop (nhds 0) := by
      simpa using hcomp.const_mul (1 / α)
    refine hscale.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx]; field_simp [hα.ne']
  have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ α < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop (2 : ℝ)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp ((hev1.and hev2).and (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max 16 x₁, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨⟨hdiv, h2le⟩, hx16⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hx_pos : 0 < x := by linarith only [hx16]
  have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hlog_le : Real.log x ≤ (1 / 2) * x ^ α := by
    have := (div_lt_iff₀ hxa_pos).mp hdiv; linarith only [this]
  have hlog1 : Real.log x + 1 ≤ x ^ α := by linarith only [hlog_le, h2le]
  have hlog1_ge1 : 1 ≤ Real.log x + 1 := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ x by linarith only [hx16])]
  calc
    (Real.log x + 1) ^ K ≤ (Real.log x + 1) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1_ge1 hm_ge
    _ ≤ (x ^ α) ^ (m : ℝ) := Real.rpow_le_rpow (by linarith only [hlog1_ge1]) hlog1 (by exact_mod_cast hm_pos.le)
    _ = x ^ η := by
        rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp only [α]
        field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm_pos.ne']

set_option maxHeartbeats 400000 in
lemma eventually_y0Param_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → y0Param x ≤ x ^ η := by
  have hLL : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp ((hLL.eventually_ge_atTop (1 / η)).and (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max 16 x₁, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hge, hx16⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hLLpos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hge
  have hexp : 1 / Real.log (Real.log x) ≤ η := by
    rw [div_le_iff₀ hLLpos]
    have := (div_le_iff₀ hη).mp hge; linarith only [this]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hexp

lemma eventually_const_le_rpow (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → C ≤ x ^ η := by
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).eventually_ge_atTop C).and (eventually_ge_atTop (16 : ℝ)))
  exact ⟨max 16 x₁, le_max_left _ _, fun x hx => (hx₁ x ((le_max_right 16 x₁).trans hx)).1⟩

def conv3 (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
    if k * m * ℓ = n then η k * β m * w ℓ else 0

set_option maxHeartbeats 700000 in
lemma card_three_factorizations_le {n : ℕ} (hn : 1 ≤ n) (I_K I_M I_L : Finset ℕ) :
    (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) ≤
      (n.divisors.card : ℝ) ^ 2 := by
  let S := (I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)
  have hsum_eq :
      (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) = (S.card : ℝ) := by
    change _ = (((I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)).card : ℝ)
    rw [← mul_one (((I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)).card : ℝ),
      ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
    refine sum_congr rfl fun _ _ => by rw [sum_product]
  rw [hsum_eq]
  let f : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun x => (x.1, x.2.1)
  have hinj : Set.InjOn f (S : Set (ℕ × (ℕ × ℕ))) := by
    rintro ⟨k₁, ⟨m₁, ℓ₁⟩⟩ h₁ ⟨k₂, ⟨m₂, ℓ₂⟩⟩ h₂ heq
    have hk : k₁ = k₂ := congrArg Prod.fst heq
    have hm : m₁ = m₂ := congrArg Prod.snd heq
    subst hk; subst hm
    have e1 := (mem_filter.mp h₁).2
    have e2 := (mem_filter.mp h₂).2
    have hpos : 0 < k₁ * m₁ := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at e1; omega
    have hℓ : ℓ₁ = ℓ₂ := Nat.eq_of_mul_eq_mul_left hpos (e1.trans e2.symm)
    subst hℓ; rfl
  have hsub : S.image f ⊆ n.divisors ×ˢ n.divisors := by
    intro y hy
    obtain ⟨⟨k, ⟨m, ℓ⟩⟩, hx, rfl⟩ := mem_image.mp hy
    have hmul : k * m * ℓ = n := (mem_filter.mp hx).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨m * ℓ, by rw [← hmul]; ring⟩, by omega⟩,
      Nat.mem_divisors.mpr ⟨⟨k * ℓ, by rw [← hmul]; ring⟩, by omega⟩⟩
  have hcard : S.card ≤ n.divisors.card ^ 2 := by
    calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (n.divisors ×ˢ n.divisors).card := card_le_card hsub
      _ = n.divisors.card ^ 2 := by simp only [card_product, sq]
  exact_mod_cast hcard

set_option maxHeartbeats 700000 in
lemma sum_conv3_apWeightC (a : ℤ) (q X : ℕ) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ)
    (hpos : ∀ k ∈ I_K, ∀ m ∈ I_M, ∀ ℓ ∈ I_L, 1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X) :
    (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, η k * β m * w ℓ * apWeightC a q (k * m * ℓ)) =
      ∑ n ∈ Finset.Icc 1 X, conv3 I_K I_M I_L η β w n * apWeightC a q n := by
  unfold conv3
  have h1 :
      (∑ n ∈ Finset.Icc 1 X,
        (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then η k * β m * w ℓ else 0) * apWeightC a q n) =
      ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0 := by
    refine sum_congr rfl fun n _ => ?_
    simp_rw [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hswap :
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0) =
      ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ∑ n ∈ Finset.Icc 1 X,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  refine sum_congr rfl fun k hk => sum_congr rfl fun m hm => sum_congr rfl fun ℓ hℓ => ?_
  have hmem : k * m * ℓ ∈ Finset.Icc 1 X := mem_Icc.mpr (hpos k hk m hm ℓ hℓ)
  rw [Finset.sum_ite_eq (Finset.Icc 1 X) (k * m * ℓ)]
  simp only [hmem, ↓reduceIte]

set_option maxHeartbeats 1300000 in
lemma norm_conv3_le {n : ℕ} (hn : 1 ≤ n) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ)
    {B_K B_M B_L : ℝ} {k_K k_M k_L : ℕ}
    (hBK : 0 ≤ B_K) (hBM : 0 ≤ B_M) (hBL : 0 ≤ B_L)
    (hη : ∀ k ∈ I_K, ‖η k‖ ≤ B_K * (k.divisors.card : ℝ) ^ k_K)
    (hβ : ∀ m ∈ I_M, ‖β m‖ ≤ B_M * (m.divisors.card : ℝ) ^ k_M)
    (hw : ∀ ℓ ∈ I_L, ‖w ℓ‖ ≤ B_L * (ℓ.divisors.card : ℝ) ^ k_L) :
    ‖conv3 I_K I_M I_L η β w n‖ ≤
      (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L + 2) := by
  unfold conv3
  have hdiv_le {d : ℕ} (hd : d ∣ n) : (d.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hd)
  calc
    ‖∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then η k * β m * w ℓ else 0‖
      ≤ ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
          ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) *
            (if k * m * ℓ = n then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk =>
          (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (sum_le_sum fun ℓ hℓ => ?_)))
        by_cases hmul : k * m * ℓ = n
        · simp only [eq_true hmul, ↓reduceIte, mul_one, norm_mul]
          have eK := (hη k hk).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨m * ℓ, by rw [← hmul]; ring⟩) k_K) hBK)
          have eM := (hβ m hm).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨k * ℓ, by rw [← hmul]; ring⟩) k_M) hBM)
          have eL := (hw ℓ hℓ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨k * m, by rw [← hmul]; ring⟩) k_L) hBL)
          calc
            ‖η k‖ * ‖β m‖ * ‖w ℓ‖
              ≤ (B_K * (n.divisors.card : ℝ) ^ k_K) * (B_M * (n.divisors.card : ℝ) ^ k_M) *
                  (B_L * (n.divisors.card : ℝ) ^ k_L) :=
                mul_le_mul (mul_le_mul eK eM (norm_nonneg _) (by positivity)) eL
                  (norm_nonneg _) (by positivity)
            _ = (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L) := by
                simp only [pow_add]; ring
        · simp only [hmul, ↓reduceIte, norm_zero, mul_zero, le_refl]
    _ = ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) *
          (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) := by
        simp only [← mul_sum]
    _ ≤ ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) * ((n.divisors.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (card_three_factorizations_le hn I_K I_M I_L) (by positivity)
    _ = (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L + 2) := by
        rw [mul_assoc, ← pow_add]

set_option maxHeartbeats 700000 in
lemma sum_norm_conv3_le (X : ℕ) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, ‖conv3 I_K I_M I_L η β w n‖) ≤
      (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) * (∑ ℓ ∈ I_L, ‖w ℓ‖) := by
  unfold conv3
  calc
    (∑ n ∈ Finset.Icc 1 X, ‖∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ else 0‖)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
          if k * m * ℓ = n then ‖η k‖ * ‖β m‖ * ‖w ℓ‖ else 0 := by
        refine sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_)))
        split_ifs <;> simp
    _ = ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ∑ n ∈ Finset.Icc 1 X,
          if k * m * ℓ = n then ‖η k‖ * ‖β m‖ * ‖w ℓ‖ else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ‖η k‖ * ‖β m‖ * ‖w ℓ‖ := by
        refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
        rw [Finset.sum_ite_eq]; split_ifs <;> [exact le_rfl; positivity]
    _ = (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) * (∑ ℓ ∈ I_L, ‖w ℓ‖) := by
        have h1 : (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) =
            ∑ k ∈ I_K, ∑ m ∈ I_M, ‖η k‖ * ‖β m‖ := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
        rw [h1, sum_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

set_option maxHeartbeats 2100000 in
private lemma sqrt_sum_divisors_sq_1d (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
  intro M L I_ne
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log (by exact_mod_cast hX) hXM]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne
    (fun n => (n.divisors.card : ℝ) ^ (2 * k))
    (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
  have hA : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2) ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := by
    have heq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2 = (n.divisors.card : ℝ) ^ (4 * k) := fun n => by
      rw [← pow_mul]; congr 1; ring
    simp_rw [heq]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
      linarith only [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]
    calc
      (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (4 * k))
        ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (4 * k) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ (4 * k)) := sum_divisors_pow_le_log (4 * k) hX
      _ ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) :=
          mul_le_mul hXM (pow_le_pow_left₀ hlogX_nn hlogX_le _) (by positivity) (Nat.cast_nonneg _)
  have hB : (∑ n ∈ I_ne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2) ≤ 2 * (M : ℝ) * L ^ (2 ^ 8) := by
    have heq : ∀ n : ℕ, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 =
        (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8 := fun n => by rw [← pow_mul]
    simp_rw [heq]
    exact TripleDivisor.sum_shifted_divisors_pow_le 8 a hX
  let Le : ℝ := L ^ (2 ^ (4 * k) + 2 ^ 8)
  have hLe_nn : 0 ≤ Le := pow_nonneg (by linarith only [hL1]) _
  have hLe_ge1 : 1 ≤ Le := one_le_pow₀ hL1
  have hLpow : Le ≤ Le ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLe_nn hLe_ge1
  have hrew : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) =
      ∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) * (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 :=
    sum_congr rfl fun _ _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hprod_le : (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) *
      (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 ≤ (2 * (M : ℝ) * Le) ^ 2 := by
    have h1 : ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) = 2 * (M : ℝ) ^ 2 * Le := by
      have hr : ∀ u v w : ℝ, (u * v) * (2 * u * w) = 2 * u ^ 2 * (v * w) := fun _ _ _ => by ring
      dsimp only [Le]; rw [hr, ← pow_add]
    have h2 : (2 * (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) ^ 2 * Le ^ 2 :=
      (fun u v : ℝ => (by ring : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2)) (M : ℝ) Le
    have hnn1 : 0 ≤ (M : ℝ) ^ 2 * Le := mul_nonneg (sq_nonneg (M : ℝ)) hLe_nn
    have h4m : 0 ≤ 4 * (M : ℝ) ^ 2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (M : ℝ))
    have hM_L4k_nn : 0 ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by linarith only [hL1]) _)
    calc
      _ ≤ ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) :=
          hcs.trans (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) hM_L4k_nn)
      _ = 2 * (M : ℝ) ^ 2 * Le := h1
      _ ≤ 4 * (M : ℝ) ^ 2 * Le := by linarith only [hnn1]
      _ ≤ 4 * (M : ℝ) ^ 2 * Le ^ 2 := mul_le_mul_of_nonneg_left hLpow h4m
      _ = (2 * (M : ℝ) * Le) ^ 2 := h2.symm
  have h2MLe_nn : 0 ≤ 2 * (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hLe_nn
  have h4M_nn : (0 : ℝ) ≤ 4 * (M : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg M)
  have h2sMLe_nn : 0 ≤ 2 * Real.sqrt (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hLe_nn
  have hsum_le : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      (2 * Real.sqrt (M : ℝ) * Le) ^ 2 := by
    rw [hrew]
    have h1 := (Real.le_sqrt_of_sq_le hprod_le).trans_eq (Real.sqrt_sq h2MLe_nn)
    have h2 : (2 * Real.sqrt (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) * Le ^ 2 := by
      have hr : ∀ u v : ℝ, (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := fun _ _ => by ring
      rw [hr, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hnn2 : 0 ≤ (M : ℝ) * Le := mul_nonneg (Nat.cast_nonneg M) hLe_nn
    rw [h2]
    exact h1.trans ((by linarith only [hnn2] : 2 * (M : ℝ) * Le ≤ 4 * (M : ℝ) * Le).trans
      (mul_le_mul_of_nonneg_left hLpow h4M_nn))
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq h2sMLe_nn)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sum_apWeightC_l1_err_1d_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {Q : ℝ} (hQ : 1 ≤ Q) (f : ℕ → ℂ) {C_f E_1 : ℝ} (hCf : 0 ≤ C_f) (_hE1 : 0 ≤ E_1)
    (hf : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k))
    (hl1 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ E_1) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) +
      2 * (Real.log (2 * Q) + 1) ^ 2 * E_1 := by
  intro M L
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hsplit :
      (∑ q ∈ QF, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      (∑ q ∈ QF, ∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
      (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    have heach (q : ℕ) :
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a q n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient q : ℝ)) * ‖f n‖) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul]
            have hle := mul_le_mul_of_nonneg_left (TripleDivisor.norm_apWeightC_le_elem a q n) (norm_nonneg (f n))
            split_ifs at hle ⊢ <;> linarith only [hle]
        _ = _ := by rw [sum_add_distrib, mul_sum]
    calc (∑ q ∈ QF, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)
        ≤ ∑ q ∈ QF, ((∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
            ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) :=
          sum_le_sum fun q _ => heach q
      _ = _ := by simp only [sum_add_distrib, ← sum_mul]
  have hcong :
      (∑ q ∈ QF, ∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
    rw [sum_comm, ← sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    have hna :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
          ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
        C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) := by
      have hcard_q : (QF.card : ℝ) ≤ 2 * Q := by
        have h1 : QF.card ≤ (dyadicIoc Q).card := card_filter_le _ _
        have h2 : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
        exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
      have hsub_sing : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := fun n hn => by
        rw [mem_singleton]; have := (mem_filter.mp hn).2; omega
      by_cases hmem : a.natAbs ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)
      · have heq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} :=
          Subset.antisymm hsub_sing (singleton_subset_iff.mpr hmem)
        rw [heq, sum_singleton]
        have hfn := hf a.natAbs (mem_filter.mp hmem).1
        calc (∑ q ∈ QF, if ((q : ℤ) ∣ ((a.natAbs : ℤ) - a)) then ‖f a.natAbs‖ else 0)
            ≤ ∑ _q ∈ QF, ‖f a.natAbs‖ := sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]
          _ = (QF.card : ℝ) * ‖f a.natAbs‖ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 * Q) * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k)) :=
              mul_le_mul hcard_q hfn (norm_nonneg _) (by positivity)
          _ = C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) := by ring
      · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro n hn; exact hmem (mem_singleton.mp (hsub_sing hn) ▸ hn)
        rw [hemp, sum_empty]; positivity
    have hne :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
        2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
      let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
      have hterm (n : ℕ) (hn : n ∈ I_ne) :
          (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
          Real.sqrt ‖f n‖ * (Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) := by
        obtain ⟨hnI, hneq⟩ := mem_filter.mp hn
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hqcnt : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) ≤ (m.divisors.card : ℝ) ^ 2 := by
          have hsub : QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆ m.divisors := fun q hq => by
            have hdvd : q ∣ m := Int.natCast_dvd.mp (mem_filter.mp hq).2
            exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
          have h1 : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) =
              ((QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          rw [h1]
          have hcard : (QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card ≤ m.divisors.card := card_le_card hsub
          have hge1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          calc ((QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ)
              ≤ (m.divisors.card : ℝ) := by exact_mod_cast hcard
            _ ≤ (m.divisors.card : ℝ) ^ 2 := by nlinarith only [hge1]
        have hsqrt_fn : Real.sqrt ‖f n‖ ≤ Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k) := by
          have h1 := Real.sqrt_le_sqrt (hf n hnI)
          have h2 : Real.sqrt (C_f * ((n.divisors.card : ℝ) ^ k)) =
              Real.sqrt C_f * Real.sqrt ((n.divisors.card : ℝ) ^ k) := Real.sqrt_mul hCf _
          have h3 : Real.sqrt ((n.divisors.card : ℝ) ^ k) ≤ (n.divisors.card : ℝ) ^ k := by
            have hge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ k :=
              one_le_pow₀ (by exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by have := (mem_Icc.mp hnI).1; omega⟩⟩))
            have hsq : (n.divisors.card : ℝ) ^ k ≤ ((n.divisors.card : ℝ) ^ k) ^ 2 := by nlinarith only [hge1]
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))
        have hsum_eq : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) =
            (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) * ‖f n‖ := by
          rw [sum_mul]; refine sum_congr rfl fun _ _ => by split_ifs <;> ring
        conv_lhs => rw [hsum_eq, ← Real.mul_self_sqrt (norm_nonneg (f n))]
        calc (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) * (Real.sqrt ‖f n‖ * Real.sqrt ‖f n‖)
            = Real.sqrt ‖f n‖ * (Real.sqrt ‖f n‖ * ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) := by ring
          _ ≤ Real.sqrt ‖f n‖ * ((Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k)) * ((m.divisors.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsqrt_fn hqcnt (sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
                (Real.sqrt_nonneg _)
          _ = Real.sqrt ‖f n‖ * (Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k * ((m.divisors.card : ℝ) ^ 2))) := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne (fun n => Real.sqrt ‖f n‖)
        (fun n => (n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))
      have hsum1 : (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) ≤ E_1 := by
        have heq : (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) = ∑ n ∈ I_ne, ‖f n‖ :=
          sum_congr rfl fun n _ => Real.sq_sqrt (norm_nonneg _)
        rw [heq]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans hl1
      have hprod_sqrt :
          (∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) ≤
            Real.sqrt E_1 * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) := by
        have hsq2 := sqrt_sum_divisors_sq_1d k a hX
        have h1 : (∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
            ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) ≤
            Real.sqrt (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) *
            Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) := by
          rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hcs
        exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hsum1) hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc
        (∑ n ∈ I_ne, ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0)
          ≤ ∑ n ∈ I_ne, Real.sqrt C_f * (Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) :=
            sum_le_sum fun n hn => (hterm n hn).trans_eq (by ring)
        _ = Real.sqrt C_f * ∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) := (mul_sum _ _ _).symm
        _ ≤ Real.sqrt C_f * (Real.sqrt E_1 * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8))) :=
            mul_le_mul_of_nonneg_left hprod_sqrt (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) :=
            (fun a b c d : ℝ => (by ring : a * (b * (2 * c * d)) = 2 * b * a * c * d))
              (Real.sqrt C_f) (Real.sqrt E_1) (Real.sqrt (M : ℝ)) (L ^ (2 ^ (4 * k) + 2 ^ 8))
    exact add_le_add hna hne
  have hphi :
      (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      2 * (Real.log (2 * Q) + 1) ^ 2 * E_1 := by
    have hq_le : (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by
      have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hQ])
      have hsub : QF ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        exact mem_Icc.mpr ⟨by omega, hhi⟩
      have hlog_le : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Q) :=
        Real.log_le_log (by exact_mod_cast h2Q1) (Nat.floor_le (by positivity))
      have hlog_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
      calc (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (2 * Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) + 1) * (Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) + 1) :=
            TripleDispersion.sum_inv_totient_Icc_le ⌊2 * Q⌋₊ h2Q1
        _ ≤ (2 * Real.log (2 * Q) + 1) * (Real.log (2 * Q) + 1) :=
            mul_le_mul (by linarith only [hlog_le]) (by linarith only [hlog_le])
              (by linarith only [Real.log_nonneg (by exact_mod_cast h2Q1 : (1 : ℝ) ≤ ((⌊2 * Q⌋₊ : ℕ) : ℝ))])
              (by linarith only [hlog_nn])
        _ ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by nlinarith only [hlog_nn]
    exact mul_le_mul hq_le hl1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hcomb := hsplit.trans (add_le_add hcong hphi)
  linarith only [hcomb]

end
end MaynardReduction.TripleSmooth
