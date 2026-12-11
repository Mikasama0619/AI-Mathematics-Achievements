import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthRamanujanSumEulerProductSingularSeries : (letI := Classical.propDecidable;
∀ (P n : ℕ), 0 < P → Squarefree P → let c : ℕ → ℕ → ℝ := fun q m => Finset.sum (Nat.divisors (Nat.gcd q m)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)); Finset.sum (Nat.divisors P) (fun q => c q n / (Nat.totient q : ℝ) ^ 2) = Finset.prod P.primeFactors (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) ∧ (2 ∣ P → Odd n → Finset.sum (Nat.divisors P) (fun q => c q n / (Nat.totient q : ℝ) ^ 2) = 0)) := by
  intro P n hP hsq c
  have hdiv_mul : ∀ (p M : ℕ), p.Prime → ¬ (p ∣ M) → 0 < M →
      (p * M).divisors = M.divisors ∪ M.divisors.image (p * ·) := by
    intro p M hp hndvd hM
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, hne⟩
      by_cases hpd : p ∣ d
      · right
        rcases hpd with ⟨k, rfl⟩
        refine ⟨k, ⟨?_, by omega⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      · left
        have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact ⟨hcop.dvd_of_dvd_mul_left hd, by omega⟩
    · rintro (⟨hd, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero (by omega)⟩
      · exact ⟨mul_dvd_mul_left p hk, mul_ne_zero hp.ne_zero (by omega)⟩
  have hdiv_disj : ∀ (p M : ℕ), p.Prime → ¬ (p ∣ M) →
      Disjoint M.divisors (M.divisors.image (p * ·)) := by
    intro p M hp hndvd
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases Finset.mem_image.mp hd2 with ⟨k, _, rfl⟩
    have : p ∣ M := dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors hd1)
    exact hndvd this
  have hmoeb_mul_p : ∀ (p k : ℕ), p.Prime → ¬ (p ∣ k) →
      ArithmeticFunction.moebius (p * k) = - ArithmeticFunction.moebius k := by
    intro p k hp hndvd
    have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hndvd
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
  have hc_step : ∀ (p q : ℕ), p.Prime → ¬ (p ∣ q) → 0 < q →
      c (p * q) n / (Nat.totient (p * q) : ℝ) ^ 2 =
        (if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)) *
          (c q n / (Nat.totient q : ℝ) ^ 2) := by
    intro p q hp hndvd hq
    have hcop_pq : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
    have htot : (Nat.totient (p * q) : ℝ) = ((p : ℝ) - 1) * (Nat.totient q : ℝ) := by
      rw [Nat.totient_mul hcop_pq, Nat.totient_prime hp]
      have hp1 : 1 ≤ p := hp.one_le
      push_cast [Nat.cast_sub hp1]
      rfl
    have hp_sub_ne : ((p : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have htot_q_ne : (Nat.totient q : ℝ) ≠ 0 := by
      have : 0 < Nat.totient q := Nat.totient_pos.mpr hq
      exact_mod_cast ne_of_gt this
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte]
      have hgcd : Nat.gcd (p * q) n = p * Nat.gcd q n := by
        rcases hpn with ⟨n', rfl⟩
        rw [Nat.gcd_mul_left]
        congr 1
        apply Nat.dvd_antisymm
        · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) p)
        · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
          have hcop_gp : Nat.Coprime (Nat.gcd q (p * n')) p :=
            (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hcop_pq.symm)
          exact hcop_gp.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
      have hndvd_g : ¬ (p ∣ Nat.gcd q n) := fun h => hndvd (dvd_trans h (Nat.gcd_dvd_left q n))
      have hg_pos : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hq
      have hc_eq : c (p * q) n = ((p : ℝ) - 1) * c q n := by
        simp only [c, hgcd]
        rw [hdiv_mul p (Nat.gcd q n) hp hndvd_g hg_pos,
          Finset.sum_union (hdiv_disj p (Nat.gcd q n) hp hndvd_g),
          Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne_zero hxy)]
        have hsum1 : Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (p * q / d) : ℝ)) =
            - Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdq : d ∣ q := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left q n)
          have hdiv_eq : p * q / d = p * (q / d) := Nat.mul_div_assoc p hdq
          have hndvd_qd : ¬ (p ∣ q / d) := fun h => hndvd (dvd_trans h (Nat.div_dvd_of_dvd hdq))
          rw [hdiv_eq, hmoeb_mul_p p (q / d) hp hndvd_qd]
          push_cast
          ring
        have hsum2 : Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => ((p * d : ℕ) : ℝ) * (ArithmeticFunction.moebius (p * q / (p * d)) : ℝ)) =
            (p : ℝ) * Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Nat.mul_div_mul_left q d hp.pos]
          push_cast
          ring
        rw [hsum1, hsum2]
        ring
      rw [hc_eq, htot]
      field_simp
      try ring
    · simp only [hpn, ↓reduceIte]
      have hcop_pn : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn
      have hgcd : Nat.gcd (p * q) n = Nat.gcd q n := by
        apply Nat.dvd_antisymm
        · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have hcop_gp : Nat.Coprime (Nat.gcd (p * q) n) p :=
            (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hcop_pn.symm)
          exact hcop_gp.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
        · refine Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p) (Nat.gcd_dvd_right _ _)
      have hc_eq : c (p * q) n = - c q n := by
        simp only [c, hgcd]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdq : d ∣ q := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left q n)
        have hdiv_eq : p * q / d = p * (q / d) := Nat.mul_div_assoc p hdq
        have hndvd_qd : ¬ (p ∣ q / d) := fun h => hndvd (dvd_trans h (Nat.div_dvd_of_dvd hdq))
        rw [hdiv_eq, hmoeb_mul_p p (q / d) hp hndvd_qd]
        push_cast
        ring
      rw [hc_eq, htot]
      field_simp
      try ring
  have hmain : ∀ m : ℕ, 0 < m → Squarefree m →
      Finset.sum (Nat.divisors m) (fun q => c q n / (Nat.totient q : ℝ) ^ 2) =
        Finset.prod m.primeFactors (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hsqm
      by_cases hm1 : m = 1
      · subst hm1
        simp [c]
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpdvd : p ∣ m := Nat.minFac_dvd m
        let M := m / p
        have hm_eq : m = p * M := (Nat.mul_div_cancel' hpdvd).symm
        have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hm hpdvd) hp.pos
        have hM_lt : M < m := Nat.div_lt_self hm hp.one_lt
        have hndvd_M : ¬ (p ∣ M) := by
          intro h
          have hpp : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul_left p h
          exact hp.ne_one (Nat.isUnit_iff.mp (hsqm p hpp))
        have hsqM : Squarefree M := hsqm.squarefree_of_dvd ⟨p, by rw [hm_eq, mul_comm]⟩
        have ihM := ih M hM_lt hM_pos hsqM
        have hpf : m.primeFactors = insert p M.primeFactors := by
          rw [hm_eq, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
          simp
        have hp_not_mem : p ∉ M.primeFactors := by
          rw [Nat.mem_primeFactors]
          rintro ⟨_, hdvd, _⟩
          exact hndvd_M hdvd
        rw [hpf, Finset.prod_insert hp_not_mem, ← ihM]
        conv_lhs => rw [hm_eq]
        rw [hdiv_mul p M hp hndvd_M hM_pos,
          Finset.sum_union (hdiv_disj p M hp hndvd_M),
          Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne_zero hxy)]
        have hsum2 : Finset.sum M.divisors (fun q => c (p * q) n / (Nat.totient (p * q) : ℝ) ^ 2) =
            (if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)) *
              Finset.sum M.divisors (fun q => c q n / (Nat.totient q : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
          have hndvd_q : ¬ (p ∣ q) := fun h => hndvd_M (dvd_trans h (Nat.dvd_of_mem_divisors hq))
          exact hc_step p q hp hndvd_q hq_pos
        rw [hsum2]
        split_ifs <;> ring
  have heuler := hmain P hP hsq
  refine ⟨?_, ?_⟩
  · rw [heuler]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h : p ∣ n <;> simp [h]
  · intro h2P hodd
    rw [heuler]
    have h2mem : 2 ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2P, by omega⟩
    have h2ndvd : ¬ (2 ∣ n) := by
      rcases hodd with ⟨k, rfl⟩
      omega
    refine Finset.prod_eq_zero h2mem ?_
    simp [h2ndvd]
    norm_num
