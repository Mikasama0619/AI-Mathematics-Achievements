import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Endpoint
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrimeWindows
import Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

/- Direct input estimates for the private Endpoint. On small moduli the
polymorphic residue version of BV allows each row to choose its worst class.
For large moduli the existing private row budget consumes a quadratic sieve.
The finite Selberg inequalities from log_succ_le_harmonic through
selberg_rough_Icc_card_le are adapted from SelbergRoughCount of Meredith2328,
Goldbach 10ed3398bc0117481174ea2782e043bb1e15d31a. -/
namespace MaynardReduction.WindowInputs
open Finset Filter PrimeWindows
open scoped Classical
noncomputable section

def fare (x : ℝ) (q c : ℕ) :=
  |(AP x q c:ℝ) - (total x:ℝ)/(q.totient:ℝ)|

lemma worst (x : ℝ) (q : ℕ) : ∃ b : ℕ, 0 < q →
    b < q ∧ b.Coprime q ∧ ∀ c < q, c.Coprime q → fare x q c ≤ fare x q b := by
  by_cases hq : 0 < q
  · let D := (range q).filter (fun c => c.Coprime q)
    have hn : D.Nonempty :=
      ⟨residue 1 q,mem_filter.mpr (by
        rw [mem_range]
        exact residue_ok hq (by simp))⟩
    obtain ⟨b,hb,hw⟩ := exists_max_image D (fare x q) hn
    obtain ⟨hbi,hbc⟩ := mem_filter.mp hb
    exact ⟨b,fun _ => ⟨mem_range.mp hbi,hbc,fun c hc hc' =>
      hw c (mem_filter.mpr ⟨mem_range.mpr hc,hc'⟩)⟩⟩
  exact ⟨0,fun h => (hq h).elim⟩

lemma lost_primes {q : ℕ} (hq : 0 < q) (x : ℝ) (a : ℤ) :
    error a x q ≤ |primeDisc a q 1 ⌊x⌋₊| + (q.divisors.card:ℝ) := by
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let F := P.filter (fun p => p.Coprime q)
  let H := P.filter (fun p => ¬p.Coprime q)
  have hsum : (total x:ℝ) = (F.card:ℝ)+H.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=P) (fun p => p.Coprime q)).symm
  have hsub : H ⊆ q.divisors := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    have hd := (mem_filter.mp h).2.coprime_iff_not_dvd (n:=q)
    exact Nat.mem_divisors.mpr ⟨not_not.mp (fun hn => h' (hd.mpr hn)),hq.ne'⟩
  have hc : (H.card:ℝ) ≤ q.divisors.card := Nat.cast_le.mpr (card_le_card hsub)
  have h₁ : primeDisc a q 1 ⌊x⌋₊ = (count a x q:ℝ) - (F.card:ℝ)/(q.totient:ℝ) := by
    unfold primeDisc TripleDispersion.apWeightR
    rw [sum_sub_distrib,←sum_filter,←sum_filter]
    unfold F P count
    simp only [filter_filter,sum_const,nsmul_eq_mul,mul_one,mul_one_div]
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [error,hsum,add_div,←sub_sub,h₁]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (H.card:ℝ)/(q.totient:ℝ))]
  exact add_le_add le_rfl ((div_le_self (by positivity) ht).trans hc)

lemma ap_fare {q c : ℕ} (x : ℝ) (hc : c < q) :
    fare x q c ≤ |primeDisc (c:ℤ) q 1 ⌊x⌋₊| + q := by
  have h := lost_primes (by omega : 0 < q) x c
  have he : residue c q = c := by
    change ((c:ℤ) % (q:ℤ)).natAbs = c
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hc),Int.natAbs_natCast]
  rw [error,count_eq _ _ (by omega),he] at h
  exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.card_divisors_le_self q)))

theorem small_input : SmallInput := by
  choose b hb using worst
  let E (x : ℝ) (q : ℕ) := fare x q (b x q)
  refine ⟨fun x => (total x:ℝ), E,?_,fun _ _ => abs_nonneg _,?_⟩
  · intro x _ q c hc he
    exact (hb x q (by omega)).2.2 c hc he
  intro A ha
  let σ := (999:ℝ)/2000
  obtain ⟨C,hC,h⟩ := uniform_prime_intervals_residues
    (show 0 < σ by unfold σ; norm_num) (by unfold σ; norm_num) ha
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (16:ℝ),
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (show 0 < 1-(σ+σ) by unfold σ; norm_num)]
    with x h₀ hx hs
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  let D := ⌊x^σ⌋₊
  let I := Icc 1 D
  have hw (q : ℕ) (hq : q ∈ I) := hb x q (mem_Icc.mp hq).1
  have hh := h₀ (fun q => (b x q:ℤ)) 1 ⌊x⌋₊ I le_rfl le_rfl (Subset.refl _)
    (fun q hq => by simpa only [Int.natAbs_natCast] using (hw q hq).2.1.symm)
  have he (q : ℕ) (hq : q ∈ I) : E x q ≤ |primeDisc (b x q) q 1 ⌊x⌋₊| + (D:ℝ) :=
    (ap_fare x (hw q hq).1).trans (add_le_add le_rfl (Nat.cast_le.mpr (mem_Icc.mp hq).2))
  have hd : (D:ℝ) ≤ x^σ := Nat.floor_le (by positivity)
  have hd₂ : (D:ℝ)*D ≤ x/(Real.log x)^A := by
    have h₁ := pay_log (d:=σ+σ) (A:=A) hx 0 (by simpa using hs)
    rw [pow_zero,mul_one,Real.rpow_add hx'] at h₁
    exact (mul_le_mul hd hd (by positivity) (by positivity)).trans h₁
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show I.card=D by simp [I]]
  exact (add_le_add hh hd₂).trans_eq (by rw [Real.rpow_neg hl.le]; ring)

lemma log_succ_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hm1.ne']
      have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) by positivity)]
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h2]
    linarith

lemma harmonic_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hratio : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div hmpos.ne' (by positivity)] at hlog
      have halg : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      linarith
    push_cast
    linarith

private lemma geom_sum_inv_prime_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((p : ℝ)⁻¹) ^ k) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : (p : ℝ)⁻¹ ≠ 1 := by
    intro he
    have := congrArg (fun x => (p : ℝ) * x) he
    simp [mul_inv_cancel₀ hp0.ne'] at this
    linarith
  have hshift : (∑ k ∈ Finset.Icc 1 K, ((p : ℝ)⁻¹) ^ k) =
      (p : ℝ)⁻¹ * (∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
  rw [hshift, geom_sum_eq h1]
  have hpow0 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ K := by positivity
  have hneg : (p : ℝ)⁻¹ - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
    field_simp [hp0.ne']; ring
  have hval : (p : ℝ)⁻¹ * ((((p : ℝ)⁻¹) ^ K - 1) / ((p : ℝ)⁻¹ - 1)) =
      (1 - ((p : ℝ)⁻¹) ^ K) / ((p : ℝ) - 1) := by
    rw [hneg]
    field_simp [hp0.ne', hpm1.ne']
    ring
  rw [hval]
  exact div_le_div_of_nonneg_right (by linarith) hpm1.le

private lemma sum_inv_fixed_primeFactors_le (R : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hSub : (Finset.Icc 1 R).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hI
      rw [Finset.mem_singleton]
      by_contra hne
      have hge2 : 2 ≤ n := by omega
      obtain ⟨p, hpPr, hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hpMem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpPr, hpDvd, by omega⟩
      rw [hpf] at hpMem
      exact Finset.notMem_empty p hpMem
    calc
      (∑ n ∈ (Finset.Icc 1 R).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert p T hpT ih =>
    have hpPr : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT]
    let A := (Finset.Icc 1 R).filter (fun n => n.primeFactors = insert p T)
    let B := (Finset.Icc 1 R).filter (fun m => m.primeFactors = T)
    let f : ℕ × ℕ → ℕ := fun km => p ^ km.1 * km.2
    have hCover : A ⊆ ((Finset.Icc 1 R) ×ˢ B).image f := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnR⟩ := Finset.mem_Icc.mp hI
      let k := n.factorization p
      let m := n / p ^ k
      have hpMem : p ∈ n.primeFactors := hpf.symm ▸ Finset.mem_insert_self p T
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (hpPr.factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hpMem))
      have hpkDvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hpkLe : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpkDvd
      have hkR : k ≤ R := (Nat.lt_pow_self hpPr.one_lt).le.trans (hpkLe.trans hnR)
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpkDvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hmul; omega
      have hmR : m ≤ R := (Nat.div_le_self n (p ^ k)).trans hnR
      have hpNotDvdM : ¬ p ∣ m := by
        intro hdvd
        have hsucc : p ^ (k + 1) ∣ n := by
          rw [← hmul, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hdvd
        have hle := (hpPr.pow_dvd_iff_le_factorization (by omega)).mp hsucc
        omega
      have hmpf : m.primeFactors = T := by
        ext q
        constructor
        · intro hq
          have hqPr := Nat.prime_of_mem_primeFactors hq
          have hqDvd := Nat.dvd_of_mem_primeFactors hq
          have hqInN : q ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd.trans ⟨p ^ k, by rw [mul_comm]; exact hmul.symm⟩, by omega⟩
          rw [hpf, Finset.mem_insert] at hqInN
          rcases hqInN with rfl | hqT
          · exact absurd hqDvd hpNotDvdM
          · exact hqT
        · intro hqT
          have hqPr := hT q hqT
          have hqInN : q ∈ n.primeFactors := hpf.symm ▸ Finset.mem_insert_of_mem hqT
          have hqDvdN : q ∣ p ^ k * m := hmul.symm ▸ Nat.dvd_of_mem_primeFactors hqInN
          have hqNeP : q ≠ p := fun h => hpT (h ▸ hqT)
          have hcop : Nat.Coprime q (p ^ k) :=
            ((Nat.coprime_primes hqPr hpPr).mpr hqNeP).pow_right k
          have hqDvdM : q ∣ m := hcop.dvd_of_dvd_mul_left hqDvdN
          exact Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM, by omega⟩
      exact Finset.mem_image.mpr ⟨(k, m),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmR⟩, hmpf⟩⟩, hmul⟩
    have hInj : ∀ x ∈ (Finset.Icc 1 R) ×ˢ B, ∀ y ∈ (Finset.Icc 1 R) ×ˢ B, f x = f y → x = y := by
      rintro ⟨k₁, m₁⟩ h1 ⟨k₂, m₂⟩ h2 heq
      obtain ⟨hk1, hm1⟩ := Finset.mem_product.mp h1
      obtain ⟨hk2, hm2⟩ := Finset.mem_product.mp h2
      obtain ⟨hm1I, hm1pf⟩ := Finset.mem_filter.mp hm1
      obtain ⟨hm2I, hm2pf⟩ := Finset.mem_filter.mp hm2
      have hm1Pos : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm1I).1; omega
      have hm2Pos : m₂ ≠ 0 := by have := (Finset.mem_Icc.mp hm2I).1; omega
      have hnd1 : ¬ p ∣ m₁ := fun h => hpT (hm1pf ▸ Nat.mem_primeFactors.mpr ⟨hpPr, h, hm1Pos⟩)
      have hnd2 : ¬ p ∣ m₂ := fun h => hpT (hm2pf ▸ Nat.mem_primeFactors.mpr ⟨hpPr, h, hm2Pos⟩)
      dsimp only [f] at heq
      have hfk : (p ^ k₁ * m₁).factorization p = (p ^ k₂ * m₂).factorization p :=
        congrArg (fun t => t.factorization p) heq
      rw [Nat.factorization_mul (pow_ne_zero _ hpPr.ne_zero) hm1Pos,
        Nat.factorization_mul (pow_ne_zero _ hpPr.ne_zero) hm2Pos,
        Finsupp.add_apply, Finsupp.add_apply,
        hpPr.factorization_pow, hpPr.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd1,
        Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero, add_zero] at hfk
      subst hfk
      have hmEq : m₁ = m₂ := Nat.mul_left_cancel (pow_pos hpPr.pos k₁) heq
      subst hmEq
      rfl
    calc
      (∑ n ∈ A, (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ((Finset.Icc 1 R) ×ˢ B).image f, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ => by positivity)
      _ = ∑ km ∈ (Finset.Icc 1 R) ×ˢ B, (1 : ℝ) / (f km : ℝ) :=
        Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hInj
      _ = (∑ k ∈ Finset.Icc 1 R, ((p : ℝ)⁻¹) ^ k) * (∑ m ∈ B, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp [f]; push_cast; rw [inv_pow]; ring
      _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * (∏ q ∈ T, (1 : ℝ) / ((q : ℝ) - 1)) := by
        refine mul_le_mul (geom_sum_inv_prime_le hpPr.two_le R) (ih hT)
          (Finset.sum_nonneg fun _ _ => by positivity) ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPr.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity

def smoothPrimeSets (z R : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc 2 z).filter Nat.Prime).powerset).filter (fun d => (∏ p ∈ d, p) ≤ R)

lemma selberg_denom_ge_smooth_reciprocal (z R : ℕ) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z), (1 : ℝ) / (n : ℝ)) ≤
      ∑ d ∈ smoothPrimeSets z R, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
  let A := (Finset.Icc 1 R).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)
  let D := smoothPrimeSets z R
  have hMap : ∀ n ∈ A, n.primeFactors ∈ D := by
    intro n hn
    obtain ⟨hI, hsm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnR⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hsm p hpr hdvd⟩, hpr⟩
    · exact (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)).trans hnR
  have hFiber : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
      ∑ d ∈ D, ∑ n ∈ A.filter (fun n => n.primeFactors = d), (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hMap (fun n => (1 : ℝ) / (n : ℝ))).symm
  rw [hFiber]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdP : ∀ p ∈ d, p.Prime := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)).2
  have hSub : A.filter (fun n => n.primeFactors = d) ⊆
      (Finset.Icc 1 R).filter (fun n => n.primeFactors = d) := by
    intro n hn
    obtain ⟨hnA, hpf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnA).1, hpf⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans
    (sum_inv_fixed_primeFactors_le R d hdP)

lemma smooth_reciprocal_sq_ge (z : ℕ) :
    (∑ n ∈ Finset.Icc 1 (z ^ 2), (1 : ℝ) / (n : ℝ)) -
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
    ∑ n ∈ (Finset.Icc 1 (z ^ 2)).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z), (1 : ℝ) / (n : ℝ) := by
  let U := Finset.Icc 1 (z ^ 2)
  let Sm := U.filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)
  let Big := U.filter (fun n => ∃ p, p.Prime ∧ p ∣ n ∧ z < p)
  have hSplit : (∑ n ∈ U, (1 : ℝ) / (n : ℝ)) =
      (∑ n ∈ Sm, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ Big, (1 : ℝ) / (n : ℝ)) := by
    have hBigEq : Big = U.filter (fun n => ¬ ∀ p, p.Prime → p ∣ n → p ≤ z) := by
      ext n; simp only [Big, Finset.mem_filter, not_forall, not_le]
      exact and_congr_right fun _ => ⟨fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, h3⟩,
        fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, h3⟩⟩
    rw [hBigEq]
    exact (Finset.sum_filter_add_sum_filter_not U _ _).symm
  have hCover : Big ⊆ ((Finset.Ioc z (z ^ 2)).filter Nat.Prime).biUnion
      (fun p => (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k)) := by
    intro n hn
    obtain ⟨hnI, p, hpr, hdvd, hgt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnz2⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨k, rfl⟩ := hdvd
    have hpLe : p ≤ z ^ 2 := (Nat.le_of_dvd (by omega) (dvd_mul_right p k)).trans hnz2
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn1)
    have hkLe : k ≤ z ^ 2 / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by rw [mul_comm]; exact hnz2)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hpLe⟩, hpr⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkLe⟩, rfl⟩⟩
  have hBigLe : (∑ n ∈ Big, (1 : ℝ) / (n : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) := by
    calc
      (∑ n ∈ Big, (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ((Finset.Ioc z (z ^ 2)).filter Nat.Prime).biUnion
              (fun p => (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k)), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
            ∑ n ∈ (Finset.Icc 1 (z ^ 2 / p)).image (fun k => p * k), (1 : ℝ) / (n : ℝ) := by
        have hBiUnion : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
            (∑ n ∈ s.biUnion t, (1 : ℝ) / (n : ℝ)) ≤ ∑ x ∈ s, ∑ n ∈ t x, (1 : ℝ) / (n : ℝ) := by
          intro s t
          induction s using Finset.induction_on with
          | empty => simp
          | insert a u hau ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hau]
            have hU : (∑ n ∈ t a ∪ u.biUnion t, (1 : ℝ) / (n : ℝ)) ≤
                (∑ n ∈ t a, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ u.biUnion t, (1 : ℝ) / (n : ℝ) := by
              have hEq := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t)
                (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
              have hNonneg : (0 : ℝ) ≤ ∑ n ∈ t a ∩ u.biUnion t, (1 : ℝ) / (n : ℝ) :=
                Finset.sum_nonneg fun _ _ => by positivity
              linarith
            linarith
        exact hBiUnion _ _
      _ = ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hpr.pos h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
  linarith

set_option maxHeartbeats 1400000 in
theorem selberg_denom_sq_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop,
      (3 - 2 * Real.log 2 - ε) * Real.log (z : ℝ) ≤
        ∑ d ∈ smoothPrimeSets z (z ^ 2), ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
  obtain ⟨M, γ, C, hCpos, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hLogTend : Tendsto (fun z : ℕ => Real.log (z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hThresh : (0 : ℝ) < (7 * C + 5) / ε := by positivity
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hLogTend.eventually_ge_atTop (max 2 ((7 * C + 5) / ε))] with z hz hLogBig
  have hz2 : 2 ≤ z := by omega
  have hzsq3 : 3 ≤ z ^ 2 := by nlinarith
  have hzPos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hLogZ : 2 ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hLogBig
  have hLogZPos : 0 < Real.log (z : ℝ) := by linarith
  have hLogZSq : Real.log ((z ^ 2 : ℕ) : ℝ) = 2 * Real.log (z : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; ring
  have hHarmLow : 2 * Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (z ^ 2), (1 : ℝ) / (n : ℝ) := by
    have h1 := log_succ_le_harmonic (z ^ 2)
    have h2 : Real.log ((z ^ 2 : ℕ) : ℝ) ≤ Real.log (((z ^ 2 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [hLogZSq]
  have hM1z : |∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (z : ℝ)| ≤ C := by
    convert (hMert z hz).1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM2z : |∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - (Real.log (Real.log (z : ℝ)) + M)| ≤ C / Real.log (z : ℝ) := by
    convert (hMert z hz).2.1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM1z2 : |∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log ((z ^ 2 : ℕ) : ℝ)| ≤ C := by
    convert (hMert (z ^ 2) hzsq3).1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hM2z2 : |∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - (Real.log (Real.log ((z ^ 2 : ℕ) : ℝ)) + M)| ≤ C / Real.log ((z ^ 2 : ℕ) : ℝ) := by
    convert (hMert (z ^ 2) hzsq3).2.1 using 2
    congr 1; exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hSplitSet : ∀ f : ℕ → ℝ,
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, f p) =
        (∑ p ∈ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime, f p) -
        (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, f p) := by
    intro f
    have hSub : (Finset.Icc 2 z).filter Nat.Prime ⊆ (Finset.Icc 2 (z ^ 2)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        (Finset.mem_Icc.mp hI).2.trans (by nlinarith)⟩, hpr⟩
    have hSdiff : ((Finset.Icc 2 (z ^ 2)).filter Nat.Prime) \ ((Finset.Icc 2 z).filter Nat.Prime) =
        (Finset.Ioc z (z ^ 2)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨?_, h2⟩, hpr⟩
        by_contra! hle
        exact hnot ⟨⟨hpr.two_le, hle⟩, hpr⟩
      · rintro ⟨⟨hgt, h2⟩, hpr⟩
        exact ⟨⟨⟨hpr.two_le, h2⟩, hpr⟩, fun h => by omega⟩
    rw [← hSdiff, Finset.sum_sdiff_eq_sub hSub]
  have hSumInvP :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log 2 + 2 * C / Real.log (z : ℝ) := by
    rw [hSplitSet]
    have hloglog : Real.log (Real.log ((z ^ 2 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ)) = Real.log 2 := by
      rw [hLogZSq, Real.log_mul (by norm_num) hLogZPos.ne']; ring
    have hUpper := (abs_sub_le_iff.mp hM2z2).1
    have hLower := (abs_sub_le_iff.mp hM2z).2
    have hC2 : C / Real.log ((z ^ 2 : ℕ) : ℝ) ≤ C / Real.log (z : ℝ) := by
      rw [hLogZSq]
      exact div_le_div_of_nonneg_left hCpos.le hLogZPos (by linarith)
    have h2C : 2 * C / Real.log (z : ℝ) = C / Real.log (z : ℝ) + C / Real.log (z : ℝ) := by ring
    linarith
  have hSumLogP :
      Real.log (z : ℝ) - 2 * C ≤
        ∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [hSplitSet]
    have hLower := (abs_sub_le_iff.mp hM1z2).2
    have hUpper := (abs_sub_le_iff.mp hM1z).1
    linarith [hLogZSq]
  have hTermBound :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
      (2 * Real.log (z : ℝ) + 1) * (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hpLe⟩ := Finset.mem_Ioc.mp hpI
    have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hqGe1 : 1 ≤ z ^ 2 / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hpLe)
    have hHarm := harmonic_le_log_add_one hqGe1
    have hDivLe : ((z ^ 2 / p : ℕ) : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpPos]
      have hmul : (z ^ 2 / p) * p ≤ z ^ 2 := Nat.div_mul_le_self (z ^ 2) p
      exact_mod_cast hmul
    have hLogDiv : Real.log ((z ^ 2 / p : ℕ) : ℝ) ≤ 2 * Real.log (z : ℝ) - Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < z ^ 2 / p by omega)) hDivLe
      rw [Real.log_div (by positivity) hpPos.ne', hLogZSq] at h1
      exact h1
    have hInner : (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ)) ≤
        2 * Real.log (z : ℝ) + 1 - Real.log (p : ℝ) := by linarith
    calc
      ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))
          ≤ ((1 : ℝ) / (p : ℝ)) * (2 * Real.log (z : ℝ) + 1 - Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hInner (by positivity)
      _ = (2 * Real.log (z : ℝ) + 1) * (1 / (p : ℝ)) - Real.log (p : ℝ) / (p : ℝ) := by ring
  have hLog2Le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hProdBound :
      (2 * Real.log (z : ℝ) + 1) * (Real.log 2 + 2 * C / Real.log (z : ℝ)) ≤
        2 * Real.log 2 * Real.log (z : ℝ) + 4 * C + 1 + 2 * C / Real.log (z : ℝ) := by
    have hEq : (2 * Real.log (z : ℝ) + 1) * (Real.log 2 + 2 * C / Real.log (z : ℝ)) =
        2 * Real.log 2 * Real.log (z : ℝ) + Real.log 2 + 4 * C + 2 * C / Real.log (z : ℝ) := by
      field_simp [hLogZPos.ne']; ring
    linarith
  have hCdiv : 2 * C / Real.log (z : ℝ) ≤ C := by
    rw [div_le_iff₀ hLogZPos]; nlinarith
  have hErrEps : 7 * C + 5 ≤ ε * Real.log (z : ℝ) := by
    have hge : (7 * C + 5) / ε ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hLogBig
    have := (div_le_iff₀ hε).mp hge
    linarith
  have hSubBound :
      (∑ p ∈ (Finset.Ioc z (z ^ 2)).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (z ^ 2 / p), (1 : ℝ) / (k : ℝ))) ≤
      (2 * Real.log 2 - 1) * Real.log (z : ℝ) + 7 * C + 5 := by
    have h1 := mul_le_mul_of_nonneg_left hSumInvP (show 0 ≤ 2 * Real.log (z : ℝ) + 1 by linarith)
    have h2 : (2 * Real.log 2 - 1) * Real.log (z : ℝ) =
        2 * Real.log 2 * Real.log (z : ℝ) - Real.log (z : ℝ) := by ring
    linarith
  have hMain := (smooth_reciprocal_sq_ge z).trans
    (selberg_denom_ge_smooth_reciprocal z (z ^ 2))
  linarith

private lemma card_multiples_Icc_abs_sub_le {L U k : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) (hk : 1 ≤ k) :
    |(((Finset.Icc L U).filter (fun m => k ∣ m)).card : ℝ) -
      (((U + 1 - L : ℕ) : ℝ) / (k : ℝ))| ≤ 1 := by
  have hkPos : 0 < k := hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  let qLo : ℕ := (L - 1) / k
  let qHi : ℕ := U / k
  have hqLe : qLo ≤ qHi := Nat.div_le_div_right (by omega)
  have hBij : ((Finset.Icc L U).filter (fun m => k ∣ m)) =
      (Finset.Icc (qLo + 1) qHi).image (fun q => k * q) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hmL, hmU⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, (Nat.le_div_iff_mul_le hkPos).mpr (by rw [mul_comm]; exact hmU)⟩, rfl⟩
      by_contra! hle
      have h1 : k * q ≤ k * qLo := Nat.mul_le_mul_left k (by omega)
      have h2 : k * qLo ≤ L - 1 := Nat.mul_div_le (L - 1) k
      omega
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1 : L - 1 < k * q := by
        have hlt : L - 1 < k * (qLo + 1) := by
          simpa [qLo, mul_comm] using Nat.lt_mul_div_succ (L - 1) hkPos
        exact hlt.trans_le (Nat.mul_le_mul_left k hq1)
      have h2 : k * q ≤ U := (Nat.mul_le_mul_left k hq2).trans (Nat.mul_div_le U k)
      exact ⟨⟨by omega, h2⟩, dvd_mul_right k q⟩
  have hCard : ((Finset.Icc L U).filter (fun m => k ∣ m)).card = qHi - qLo := by
    rw [hBij, Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel hkPos h),
      Nat.card_Icc]
    omega
  rw [hCard]
  have hHi1 : (qHi : ℝ) * (k : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le U k : qHi * k ≤ U)
  have hHi2 : (U : ℝ) < ((qHi : ℝ) + 1) * (k : ℝ) := by
    have : U < (qHi + 1) * k := by simpa [qHi, mul_comm] using Nat.lt_mul_div_succ U hkPos
    exact_mod_cast this
  have hLo1 : (qLo : ℝ) * (k : ℝ) ≤ (L : ℝ) - 1 := by
    have : qLo * k ≤ L - 1 := by simpa [qLo, mul_comm] using Nat.mul_div_le (L - 1) k
    have hcast : ((qLo * k : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one] at hcast
    exact hcast
  have hLo2 : (L : ℝ) - 1 < ((qLo : ℝ) + 1) * (k : ℝ) := by
    have : L - 1 < (qLo + 1) * k := by simpa [qLo, mul_comm] using Nat.lt_mul_div_succ (L - 1) hkPos
    have hcast : ((L - 1 : ℕ) : ℝ) < (((qLo + 1) * k : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub hL, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have hDiffCast : ((qHi - qLo : ℕ) : ℝ) = (qHi : ℝ) - (qLo : ℝ) := Nat.cast_sub hqLe
  have hLenCast : ((U + 1 - L : ℕ) : ℝ) = (U : ℝ) - ((L : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : L ≤ U + 1), Nat.cast_add, Nat.cast_one]; ring
  rw [hDiffCast, hLenCast, abs_le]
  constructor
  · have h1 : ((U : ℝ) - ((L : ℝ) - 1)) / (k : ℝ) ≤ (qHi : ℝ) - (qLo : ℝ) + 1 := by
      rw [div_le_iff₀ hkR]; nlinarith
    linarith
  · have h2 : (qHi : ℝ) - (qLo : ℝ) - 1 ≤ ((U : ℝ) - ((L : ℝ) - 1)) / (k : ℝ) := by
      rw [le_div_iff₀ hkR]; nlinarith
    linarith

private lemma prod_primes_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) P.powerset := by
  intro d₁ hd₁ d₂ hd₂ hprod
  have h1 : (∏ p ∈ d₁, p).primeFactors = d₁ :=
    Nat.primeFactors_prod fun p hp => hP p (Finset.mem_powerset.mp hd₁ hp)
  have h2 : (∏ p ∈ d₂, p).primeFactors = d₂ :=
    Nat.primeFactors_prod fun p hp => hP p (Finset.mem_powerset.mp hd₂ hp)
  dsimp only at hprod
  rw [← h1, ← h2, hprod]

private lemma prod_primes_dvd_iff {d : Finset ℕ} (hd : ∀ p ∈ d, p.Prime) (m : ℕ) :
    (∏ p ∈ d, p) ∣ m ↔ ∀ p ∈ d, p ∣ m := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hqPr : q.Prime := hd q (Finset.mem_insert_self _ _)
    have hsPr : ∀ p ∈ s, p.Prime := fun p hp => hd p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqs]
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpPr := hsPr p hp
      have hne : q ≠ p := fun h => hqs (h ▸ hp)
      exact (Nat.coprime_primes hqPr hpPr).mpr hne
    have hmulIff : (q * ∏ p ∈ s, p) ∣ m ↔ q ∣ m ∧ (∏ p ∈ s, p) ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right q _).trans h, (dvd_mul_left _ q).trans h⟩,
        fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmulIff, ih hsPr]
    simp only [Finset.mem_insert, forall_eq_or_imp]

set_option maxHeartbeats 1400000 in
theorem selberg_rough_Icc_card_le {L U z R : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) (hR : 1 ≤ R) :
    (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) ≤
      (((U + 1 - L : ℕ) : ℝ) /
        (∑ d ∈ smoothPrimeSets z R, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1))) + (R : ℝ) ^ 2 := by
  let P : Finset ℕ := (Finset.Icc 2 z).filter Nat.Prime
  let D : Finset (Finset ℕ) := smoothPrimeSets z R
  let h : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
  have hPpr : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have h0D : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using hR⟩
  have hDP : D ⊆ P.powerset := Finset.filter_subset _ _
  have hdown : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D := by
    intro d hd e hed
    obtain ⟨hdP, hdR⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hed.trans (Finset.mem_powerset.mp hdP)), ?_⟩
    have hpos : ∀ p ∈ d, 1 ≤ p := fun p hp => (hPpr p (Finset.mem_powerset.mp hdP hp)).one_le
    exact (Finset.prod_le_prod_of_subset_of_one_le hed (fun p hp _ => hpos p hp)).trans hdR
  have hh : ∀ p ∈ P, 0 < h p ∧ h p < 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPpr p hp).two_le
    dsimp [h]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hSel := Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare P D h h0D hDP hdown hh
  obtain ⟨_, ha0, hFa, haAbs, _⟩ := hSel
  let g : ℕ → ℝ := fun p => h p / (1 - h p)
  let w : Finset ℕ → ℝ := fun d => ∏ p ∈ d, g p
  let G : ℝ := ∑ d ∈ D, w d
  let a : Finset ℕ → ℝ := fun d =>
    (-1 : ℝ) ^ d.card / G * (∏ p ∈ d, (1 + g p)) *
      (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
  change a ∅ = 1 at ha0
  change (∑ d ∈ D, ∑ e ∈ D, a d * a e * ∏ p ∈ d ∪ e, h p) = 1 / G at hFa
  change ∀ d ∈ D, |a d| ≤ 1 at haAbs
  have hgEq : ∀ p ∈ P, g p = (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPpr p hp).two_le
    dsimp [g, h]
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  have hGeq : G = ∑ d ∈ D, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun d hd => Finset.prod_congr rfl fun p hp => ?_
    exact hgEq p (Finset.mem_powerset.mp (hDP hd) hp)
  have hRoughLeSq :
      (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) ≤
        ∑ m ∈ Finset.Icc L U,
          (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2 := by
    have hLhs : (((Finset.Icc L U).filter (fun m => ∀ p, p.Prime → p ∣ m → z < p)).card : ℝ) =
        ∑ m ∈ Finset.Icc L U, if (∀ p, p.Prime → p ∣ m → z < p) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hLhs]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hr : ∀ p, p.Prime → p ∣ m → z < p
    · rw [ite_eq_left_iff.mpr fun h => absurd hr h]
      have hFiltEq : D.filter (fun d => (∏ p ∈ d, p) ∣ m) = {∅} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdvd⟩
          by_contra hne
          obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hpP : p ∈ P := Finset.mem_powerset.mp (hDP hdD) hp
          have hpPr := hPpr p hpP
          have hpLeZ : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
          have hpDvdM : p ∣ m := (Finset.dvd_prod_of_mem _ hp).trans hdvd
          exact absurd (hr p hpPr hpDvdM) (not_lt.mpr hpLeZ)
        · rintro rfl
          exact ⟨h0D, by simp⟩
      rw [hFiltEq, Finset.sum_singleton, ha0, one_pow]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hr]; positivity
  have hExpand :
      (∑ m ∈ Finset.Icc L U, (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, a d * a e *
          (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ) := by
    have hSq : ∀ m ∈ Finset.Icc L U,
        (∑ d ∈ D.filter (fun d => (∏ p ∈ d, p) ∣ m), a d) ^ 2 =
          ∑ d ∈ D, ∑ e ∈ D, if (∏ p ∈ d ∪ e, p) ∣ m then a d * a e else 0 := by
      intro m _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdPr : ∀ p ∈ d, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.mp (hDP hd) hp)
      have hIff : ∀ e ∈ D, ((∏ p ∈ d, p) ∣ m ∧ (∏ p ∈ e, p) ∣ m) ↔ (∏ p ∈ d ∪ e, p) ∣ m := by
        intro e he
        have hePr : ∀ p ∈ e, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.mp (hDP he) hp)
        have hdePr : ∀ p ∈ d ∪ e, p.Prime := fun p hp => by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact hdPr p h1
          · exact hePr p h2
        rw [prod_primes_dvd_iff hdPr, prod_primes_dvd_iff hePr, prod_primes_dvd_iff hdePr]
        constructor
        · rintro ⟨h1, h2⟩ p hp
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact h1 p hp1
          · exact h2 p hp2
        · intro h1
          exact ⟨fun p hp => h1 p (Finset.mem_union_left _ hp),
            fun p hp => h1 p (Finset.mem_union_right _ hp)⟩
      by_cases h1 : (∏ p ∈ d, p) ∣ m
      · simp only [h1, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases h2 : (∏ p ∈ e, p) ∣ m
        · have h3 : (∏ p ∈ d ∪ e, p) ∣ m := (hIff e he).mp ⟨h1, h2⟩
          simp [h2, h3]
        · have h3 : ¬ (∏ p ∈ d ∪ e, p) ∣ m := fun h => h2 ((hIff e he).mpr h).2
          simp [h2, h3]
      · simp only [h1, ite_false, zero_mul]
        symm
        refine Finset.sum_eq_zero fun e he => ?_
        have h3 : ¬ (∏ p ∈ d ∪ e, p) ∣ m := fun h => h1 ((hIff e he).mpr h).1
        simp [h3]
    rw [Finset.sum_congr rfl hSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hMainErr :
      (∑ d ∈ D, ∑ e ∈ D, a d * a e *
        (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ)) ≤
        (((U + 1 - L : ℕ) : ℝ) / G) + (D.card : ℝ) ^ 2 := by
    let Y : ℝ := ((U + 1 - L : ℕ) : ℝ)
    let err (d e : Finset ℕ) : ℝ :=
      (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ) -
        Y * (∏ p ∈ d ∪ e, h p)
    have hSplit :
        (∑ d ∈ D, ∑ e ∈ D, a d * a e *
          (((Finset.Icc L U).filter (fun m => (∏ p ∈ d ∪ e, p) ∣ m)).card : ℝ)) =
        Y * (∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)) +
          ∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [err]; ring
    rw [hSplit, hFa, mul_one_div]
    have hErrLe : (∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e) ≤ (D.card : ℝ) ^ 2 := by
      calc
        (∑ d ∈ D, ∑ e ∈ D, a d * a e * err d e)
            ≤ ∑ d ∈ D, ∑ e ∈ D, |a d * a e * err d e| :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ _d ∈ D, ∑ _e ∈ D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
          rw [abs_mul, abs_mul]
          have hdePr : ∀ p ∈ d ∪ e, p.Prime := fun p hp => by
            rcases Finset.mem_union.mp hp with h1 | h2
            · exact hPpr p (Finset.mem_powerset.mp (hDP hd) h1)
            · exact hPpr p (Finset.mem_powerset.mp (hDP he) h2)
          have hkPos : 1 ≤ ∏ p ∈ d ∪ e, p := Finset.one_le_prod fun p hp => (hdePr p hp).one_le
          have hProdH : Y * (∏ p ∈ d ∪ e, h p) = Y / ((∏ p ∈ d ∪ e, p : ℕ) : ℝ) := by
            dsimp [h]
            rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]
          have herr1 : |err d e| ≤ 1 := by
            dsimp [err]; rw [hProdH]
            exact card_multiples_Icc_abs_sub_le hL hLU hkPos
          have h1 : |a d| * |a e| ≤ 1 := by
            have := mul_le_mul (haAbs d hd) (haAbs e he) (abs_nonneg _) zero_le_one
            linarith
          have h2 := mul_le_mul h1 herr1 (abs_nonneg _) zero_le_one
          linarith
        _ = (D.card : ℝ) ^ 2 := by simp [sq]
    linarith
  have hDcard : (D.card : ℝ) ≤ (R : ℝ) := by
    have hImg : D.image (fun d => ∏ p ∈ d, p) ⊆ Finset.Icc 1 R := by
      intro n hn
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hdP, hdR⟩ := Finset.mem_filter.mp hd
      have h1 : 1 ≤ ∏ p ∈ d, p :=
        Finset.one_le_prod fun p hp => (hPpr p (Finset.mem_powerset.mp hdP hp)).one_le
      exact Finset.mem_Icc.mpr ⟨h1, hdR⟩
    have hInj : Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) D :=
      (prod_primes_injOn P hPpr).mono hDP
    have hc := Finset.card_le_card hImg
    rw [Finset.card_image_of_injOn hInj, Nat.card_Icc] at hc
    exact_mod_cast (show D.card ≤ R by omega)
  have hDsq : (D.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2
  rw [← hGeq]
  exact hRoughLeSq.trans ((hExpand ▸ hMainErr).trans (by linarith))

def denominator (z : ℕ) : ℝ :=
  ∑ d ∈ smoothPrimeSets z (z^2), ∏ p ∈ d, (1:ℝ) / ((p:ℝ)-1)

lemma rough_row {Q B : ℝ} {m z : ℕ} (hQ : 1 ≤ Q) (hm : 1 ≤ m)
    (hz : 1 ≤ z) (hb : (z:ℝ) ≤ B) (hd : 0 < denominator z) :
    ((row Q B m).card:ℝ) ≤ (Q/(m:ℝ)+2)/denominator z + (z:ℝ)^4 := by
  let L := max 1 ⌊Q/(m:ℝ)⌋₊
  let U := ⌊2*Q/(m:ℝ)⌋₊
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hQ' : 0 < Q := by linarith
  have sub : row Q B m ⊆ (Icc L U).filter (fun r => ∀ p, p.Prime → p ∣ r → z < p) := by
    intro r hr
    obtain ⟨hi,hb₁,hb₂⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb₁
    have hu : (m:ℝ)*r ≤ 2*Q := by
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))
    have hl : Q < (m:ℝ)*r + 1 := by
      rw [← Nat.cast_mul]
      exact (Nat.lt_floor_add_one Q).trans_le (add_le_add (Nat.cast_le.mpr h₁) le_rfl)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨max_le (mem_Icc.mp hi).1 ?_,Nat.le_floor ?_⟩,?_⟩
    · have h₃ : Q/(m:ℝ) < (r:ℝ)+1 :=
        (div_lt_iff₀ hm').mpr (by linarith)
      have h₄ : (⌊Q/(m:ℝ)⌋₊:ℝ) < ((r+1:ℕ):ℝ) := by
        push_cast
        exact (Nat.floor_le (by positivity)).trans_lt h₃
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp h₄)
    · rw [le_div_iff₀ hm',mul_comm]
      exact hu
    intro p hp hpr
    exact Nat.cast_lt.mp (hb.trans_lt (hb₂ p hp hpr))
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  by_cases hlu : L ≤ U
  · have h₁ : Q/(m:ℝ) < (L:ℝ)+1 :=
      (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
    have h₂ : (U:ℝ) ≤ 2*Q/(m:ℝ) := Nat.floor_le (by positivity)
    rw [mul_div_assoc] at h₂
    have hc : ((U+1-L:ℕ):ℝ) ≤ Q/(m:ℝ)+2 := by
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      linarith
    apply (selberg_rough_Icc_card_le (z:=z) (le_max_left _ _) hlu
      (show 1 ≤ z^2 from one_le_pow₀ hz)).trans
    rw [Nat.cast_pow,←pow_mul]
    exact add_le_add (div_le_div_of_nonneg_right hc hd.le) le_rfl
  simp only [Icc_eq_empty_of_lt (lt_of_not_ge hlu),filter_empty,card_empty,Nat.cast_zero]
  positivity

lemma denom_log {x δ : ℝ} {z : ℕ} (hx : 1 < x) (hz : 1 ≤ z)
    (hb : x ^ hi δ < (z:ℝ)+1) (hu : 161 ≤ hi δ * Real.log x)
    (hs : (3-2*Real.log 2-1/1000)*Real.log (z:ℝ) ≤ denominator z) :
    8/5 * hi δ * Real.log x ≤ denominator z := by
  have hx' : 0 < x := by linarith
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) < z := by linarith
  have he := Real.log_le_log (Real.rpow_pos_of_pos hx' (hi δ))
    (by linarith : x^hi δ ≤ 2*(z:ℝ))
  rw [Real.log_rpow hx',Real.log_mul (by norm_num) hz₀.ne'] at he
  have ht : (161:ℝ)/100 ≤ 3 - 2*Real.log 2 - 1/1000 := by linarith [Real.log_two_lt_d9]
  apply le_trans _ ((mul_le_mul_of_nonneg_right ht (Real.log_nonneg hz')).trans hs)
  linarith [Real.log_two_lt_d9]

lemma row_ledger {δ L Y R : ℝ} (hd : 0 < δ) (hu : δ < 1/55)
    (hl : 0 < L) (hy : 0 ≤ Y) (hr : 1 ≤ R) (ht : 100*L*R ≤ Y)
    {D : ℝ} (hd₁ : 1 ≤ D) (hd₂ : 8/5*hi δ*L ≤ D) :
    (Y+2)/D + R ≤ 4001/1000*Y/(gap δ*L) := by
  have hg : 0 < gap δ := by unfold gap lo; linarith
  have hs : gap δ ≤ 1/2 := by unfold gap lo; linarith
  have hh : gap δ ≤ 398/100*(8/5*hi δ) := by unfold gap lo hi; linarith
  have hd₀ : 0 < D := by linarith
  have h₁ : Y/D ≤ 398/100*Y/(gap δ*L) := by
    rw [div_le_div_iff₀ hd₀ (by positivity)]
    have h₀ := (mul_le_mul_of_nonneg_right hh hl.le).trans_eq (by
      ring : 398/100*(8/5*hi δ)*L = 398/100*(8/5*hi δ*L))
    exact (mul_le_mul_of_nonneg_left (h₀.trans
      (mul_le_mul_of_nonneg_left hd₂ (by norm_num))) hy).trans_eq (by ring)
  have h₂ : 2/D ≤ 2*R :=
    (div_le_self (by norm_num) hd₁).trans (le_mul_of_one_le_right (by norm_num) hr)
  have h₃ : 3*R ≤ 21/1000*Y/(gap δ*L) := by
    rw [le_div_iff₀ (by positivity)]
    have ht' := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ L*R)
    linarith [mul_nonneg hl.le (by linarith : 0 ≤ R)]
  rw [add_div,add_assoc]
  apply le_trans (add_le_add h₁ ((add_le_add h₂ le_rfl).trans
    ((le_of_eq (by ring : 2*R+R = 3*R)).trans h₃)))
  exact le_of_eq (by ring)

lemma row_ready {δ x Q : ℝ} {z m : ℕ} (hd : 0 < δ) (hu : δ < 1/55) (hx : 1 < x)
    (hq : x^((499:ℝ)/1000) ≤ Q) (hm : m ∈ Icc 1 ⌊x^lo δ⌋₊)
    (hz : 1 ≤ z) (hb : (z:ℝ) ≤ x^hi δ)
    (hc : 161 ≤ hi δ * Real.log x) (he : 8/5 * hi δ * Real.log x ≤ denominator z)
    (ht : 100*Real.log x ≤ x^((1:ℝ)/20)) :
    ((row Q (x^hi δ) m).card:ℝ) ≤ (4001/1000*Q/(gap δ*Real.log x))/m := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hm₁ := (mem_Icc.mp hm).1
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm₁)
  have hq' := (Real.one_le_rpow hx.le (by norm_num)).trans hq
  have h₁ : x^((9:ℝ)/20) ≤ Q/(m:ℝ) := by
    rw [le_div_iff₀ hm₀]
    have hh := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le
      (by positivity : 0 ≤ x^lo δ))
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^((9:ℝ)/20))).trans
    rw [← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx.le (by unfold lo; linarith)).trans hq
  have h₂ : (z:ℝ)^4 ≤ x^((2:ℝ)/5) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4).trans
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    unfold hi
    push_cast
    linarith
  have h₃ : 100*Real.log x*(z:ℝ)^4 ≤ Q/(m:ℝ) := by
    apply (mul_le_mul ht h₂ (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hx',show (1:ℝ)/20+2/5=9/20 by norm_num]
    exact h₁
  have h₄ : 1 ≤ denominator z := by linarith
  have h₅ : 1 ≤ (z:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hz)
  apply (rough_row hq' hm₁ hz hb (by linarith)).trans
  exact (row_ledger hd hu hl (by positivity) h₅ h₃ h₄ he).trans_eq (by ring)

theorem few (δ : ℝ) (hd : 0 < δ) (hu : δ < 1/55) : Few δ := by
  have hhi : 0 < hi δ := by unfold hi; linarith
  have hz : Tendsto (fun x : ℝ => ⌊x^hi δ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hhi)
  have h₀ := hz.eventually (selberg_denom_sq_eventually_ge (by norm_num : (0:ℝ)<1/1000))
  have h₁ : ∀ᶠ x : ℝ in atTop, 100*Real.log x ≤ x^((1:ℝ)/20) := by
    filter_upwards [OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 1
      (show (0:ℝ) < 1/40 by norm_num),eventually_gt_atTop (1:ℝ),
      (tendsto_rpow_atTop (show (0:ℝ)<1/40 by norm_num)).eventually_ge_atTop 100]
      with x hl hx hh
    rw [Real.rpow_one] at hl
    apply (mul_le_mul hh hl (Real.log_nonneg hx.le) (by positivity)).trans
    rw [←Real.rpow_add (by linarith : 0 < x),show (1:ℝ)/40+1/40=1/20 by norm_num]
  unfold Few
  filter_upwards [h₀,h₁,hz.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (161 / hi δ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1000 / δ)]
    with x hs ht hz₁ hx hx₁ hx₂
  intro Q hq _hq'
  have hx' : 0 < x := by linarith
  have hs₁ := (div_le_iff₀' hhi).mp hx₁
  have hs₂ := denom_log hx hz₁ (Nat.lt_floor_add_one _) hs₁ hs
  have hq' := (Real.one_le_rpow hx.le (by norm_num)).trans hq
  apply count_budget hq' hx hd hu ((div_le_iff₀' hd).mp hx₂)
  intro m hm
  exact row_ready hd hu hx hq hm hz₁ (Nat.floor_le (by positivity)) hs₁ hs₂ ht

end
end MaynardReduction.WindowInputs
