import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Red2RoughMobiusLeastFactorStrict : (by
  classical
  exact
    ∀ N z : ℕ,
      ∑ p ∈ (Finset.range N).filter
            (fun p => p.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ N - p → z < r),
          (ArithmeticFunction.moebius (N - p) : ℤ)
        = (((Finset.range N).filter (fun p => p.Prime ∧ N - p = 1)).card : ℤ)
          - (((Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime ∧ z < N - p)).card : ℤ)
          - ∑ q ∈ (Finset.range N).filter (fun q => q.Prime ∧ z < q),
              ∑ m ∈ (Finset.Icc 2 N).filter
                  (fun m => (∀ r : ℕ, r.Prime → r ∣ m → q < r) ∧ q * m < N ∧ (N - q * m).Prime),
                (ArithmeticFunction.moebius m : ℤ)) := by
  intro N z
  classical
  set S_lhs := (Finset.range N).filter
    (fun p => p.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ N - p → z < r)
  set S₁ := (Finset.range N).filter (fun p => p.Prime ∧ N - p = 1)
  set S₂ := (Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime ∧ z < N - p)
  set Qset := (Finset.range N).filter (fun q => q.Prime ∧ z < q)
  set Mset : ℕ → Finset ℕ := fun q => (Finset.Icc 2 N).filter
    (fun m => (∀ r : ℕ, r.Prime → r ∣ m → q < r) ∧ q * m < N ∧ (N - q * m).Prime)
  set T_rhs := Qset.sigma Mset
  set S₃ := S_lhs.filter (fun p =>
    1 < N - p ∧ ¬ (N - p).Prime ∧
    ∀ r : ℕ, r.Prime → r ∣ (N - p) / (N - p).minFac → (N - p).minFac < r)
  have h_not_mem_S1_S2 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    have hprime := hp2.2.2.1
    rw [hp1.2.2] at hprime
    exact Nat.not_prime_one hprime
  have hS1_sub : S₁ ⊆ S_lhs := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, fun r hr hdvd => ?_⟩
    rw [hp.2.2] at hdvd
    exact absurd hdvd hr.not_dvd_one
  have hS2_sub : S₂ ⊆ S_lhs := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, fun r hr hdvd => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hr hp.2.2.1).mp hdvd]
    exact hp.2.2.2
  have hS3_sub : S₃ ⊆ S_lhs := Finset.filter_subset _ _
  have hdisj13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp3
    rw [Finset.mem_filter] at hp1 hp3
    omega
  have hdisj23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro p hp2 hp3
    rw [Finset.mem_filter] at hp2 hp3
    exact hp3.2.2.1 hp2.2.2.1
  have hzero_rest : ∀ p ∈ S_lhs, p ∉ S₁ ∪ S₂ ∪ S₃ → ArithmeticFunction.moebius (N - p) = 0 := by
    intro p hp hnot
    simp only [Finset.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnot1, hnot2⟩, hnot3⟩
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hpN : p < N := hp.1
    have hne1 : N - p ≠ 1 := fun heq => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp.2.1, heq⟩)
    have hnotp : ¬ (N - p).Prime := fun hpr =>
      hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp.2.1, hpr, hp.2.2 (N - p) hpr dvd_rfl⟩)
    have h1lt : 1 < N - p := by omega
    have hnot_strict : ¬ ∀ r : ℕ, r.Prime → r ∣ (N - p) / (N - p).minFac → (N - p).minFac < r := by
      intro hstr
      exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp.2⟩, h1lt, hnotp, hstr⟩)
    push Not at hnot_strict
    rcases hnot_strict with ⟨r, hr, hdvd, hle⟩
    set n := N - p
    set q := n.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ n / q := by
      have hqr : q ≤ r := Nat.minFac_le_of_dvd hr.two_le (dvd_trans hdvd (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
      have heq : r = q := by omega
      rw [heq] at hdvd
      exact hdvd
    have hqq_dvd : q * q ∣ n := by
      rcases hq_dvd_m with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc n = q * (n / q) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        _ = q * (q * t) := by rw [ht]
        _ = q * q * t := by ring
    have hnot_sf : ¬ Squarefree n := by
      intro hsf
      exact hq_prime.ne_one (Nat.isUnit_iff.mp (hsf q hqq_dvd))
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf
  have hsum_split :
      ∑ p ∈ S_lhs, (ArithmeticFunction.moebius (N - p) : ℤ) =
      (∑ p ∈ S₁, (ArithmeticFunction.moebius (N - p) : ℤ)) +
      (∑ p ∈ S₂, (ArithmeticFunction.moebius (N - p) : ℤ)) +
      (∑ p ∈ S₃, (ArithmeticFunction.moebius (N - p) : ℤ)) := by
    have hunion : S₁ ∪ S₂ ∪ S₃ ⊆ S_lhs := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · exact hS1_sub hp1
        · exact hS2_sub hp2
      · exact hS3_sub hp3
    rw [← Finset.sum_subset hunion (fun p hp hnot => by simp [hzero_rest p hp hnot])]
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    rw [Finset.sum_union hdisj123, Finset.sum_union h_not_mem_S1_S2]
  have hsum1 : ∑ p ∈ S₁, (ArithmeticFunction.moebius (N - p) : ℤ) = (S₁.card : ℤ) := by
    calc ∑ p ∈ S₁, (ArithmeticFunction.moebius (N - p) : ℤ)
        = ∑ _ ∈ S₁, (1 : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [hp.2.2, ArithmeticFunction.moebius_apply_one]
      _ = (S₁.card : ℤ) := by simp
  have hsum2 : ∑ p ∈ S₂, (ArithmeticFunction.moebius (N - p) : ℤ) = -(S₂.card : ℤ) := by
    calc ∑ p ∈ S₂, (ArithmeticFunction.moebius (N - p) : ℤ)
        = ∑ _ ∈ S₂, (-1 : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [ArithmeticFunction.moebius_apply_prime hp.2.2.1]
      _ = -(S₂.card : ℤ) := by simp
  have hsum3 :
      ∑ p ∈ S₃, (ArithmeticFunction.moebius (N - p) : ℤ) =
      - ∑ x ∈ T_rhs, (ArithmeticFunction.moebius x.2 : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => ⟨(N - p).minFac, (N - p) / (N - p).minFac⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, hpp, hrough⟩, h1lt, hnotp, hstrict⟩
      set n := N - p
      set q := n.minFac
      set m := n / q
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ n := Nat.minFac_dvd n
      have hqm_eq : q * m = n := Nat.mul_div_cancel' hqdvd
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1 : m = 1 := by
          have hm_pos : 0 < m := Nat.div_pos (Nat.minFac_le (by omega)) hq_prime.pos
          omega
        rw [hm1, mul_one] at hqm_eq
        rw [← hqm_eq] at hnotp
        exact hnotp hq_prime
      have hq_lt_N : q < N := by
        have hqn : q ≤ n := Nat.minFac_le (by omega)
        have hp_pos : 0 < p := hpp.pos
        omega
      have hz_lt_q : z < q := hrough q hq_prime hqdvd
      have hm_le_N : m ≤ N := by
        have hmn : m ≤ n := Nat.div_le_self n q
        omega
      have hqm_lt_N : q * m < N := by
        have hp_pos : 0 < p := hpp.pos
        omega
      have hNqm_prime : (N - q * m).Prime := by
        have heq : N - q * m = p := by omega
        rwa [heq]
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt_N, hq_prime, hz_lt_q⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm2, hm_le_N⟩, hstrict, hqm_lt_N, hNqm_prime⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : (N - p₁).minFac * ((N - p₁) / (N - p₁).minFac) = N - p₁ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd (N - p₁))
      have h2 : (N - p₂).minFac * ((N - p₂) / (N - p₂).minFac) = N - p₂ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd (N - p₂))
      have hprod : (N - p₁).minFac * ((N - p₁) / (N - p₁).minFac) =
          (N - p₂).minFac * ((N - p₂) / (N - p₂).minFac) :=
        congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.1 * x.2) heq
      rw [h1, h2] at hprod
      omega
    · intro x hqm
      rcases x with ⟨q, m⟩
      rw [Finset.mem_sigma] at hqm
      rcases hqm with ⟨hq, hm⟩
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hq with ⟨hqN, hq_prime, hz_lt_q⟩
      rcases hm with ⟨⟨hm2, hmN⟩, hm_strict, hqmN, hNqm_prime⟩
      dsimp only at hqN hq_prime hz_lt_q hm2 hmN hm_strict hqmN hNqm_prime
      set p := N - q * m
      have hqm_pos : 0 < q * m := Nat.mul_pos hq_prime.pos (by omega)
      have hnp : N - p = q * m := Nat.sub_sub_self (le_of_lt hqmN)
      have hpN : p < N := Nat.sub_lt (lt_trans hqm_pos hqmN) hqm_pos
      have hmin : (q * m).minFac = q := by
        have hqm1 : q * m ≠ 1 := by
          have : 2 ≤ q := hq_prime.two_le
          nlinarith
        have hmin_prime : (q * m).minFac.Prime := Nat.minFac_prime hqm1
        have hdvd := Nat.minFac_dvd (q * m)
        rcases hmin_prime.dvd_mul.mp hdvd with hdq | hdm
        · exact (Nat.prime_dvd_prime_iff_eq hmin_prime hq_prime).mp hdq
        · have hle : (q * m).minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le (dvd_mul_right q m)
          have hlt : q < (q * m).minFac := hm_strict _ hmin_prime hdm
          omega
      have hdiv : (q * m) / q = m := Nat.mul_div_right m hq_prime.pos
      have hp_mem : p ∈ S₃ := by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hpN, hNqm_prime, fun r hr hdvd => ?_⟩, by rw [hnp]; nlinarith [hq_prime.two_le],
          ?_, ?_⟩
        · rw [hnp] at hdvd
          rcases hr.dvd_mul.mp hdvd with hrq | hrm
          · rwa [(Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hrq]
          · exact lt_trans hz_lt_q (hm_strict r hr hrm)
        · rw [hnp]
          intro hpr
          rcases (Nat.dvd_prime hpr).mp (dvd_mul_right q m) with h1 | h2
          · exact hq_prime.ne_one h1
          · have hqm_eq : q = q * m := h2
            nlinarith [hq_prime.two_le]
        · rw [hnp, hmin, hdiv]
          exact hm_strict
      refine ⟨p, hp_mem, ?_⟩
      simp only [hnp, hmin, hdiv]
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, _, _⟩, h1lt, _, hstrict⟩
      set n := N - p
      set q := n.minFac
      set m := n / q
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hqm_eq : q * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hndvd : ¬ (q ∣ m) := by
        intro hdvd
        exact lt_irrefl q (hstrict q hq_prime hdvd)
      have hcop : Nat.Coprime q m := hq_prime.coprime_iff_not_dvd.mpr hndvd
      have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hqm_eq, ArithmeticFunction.moebius_apply_prime hq_prime] at hmul
      dsimp only
      rw [hmul]
      ring
  have hsigma :
      ∑ x ∈ T_rhs, (ArithmeticFunction.moebius x.2 : ℤ) =
      ∑ q ∈ Qset, ∑ m ∈ Mset q, (ArithmeticFunction.moebius m : ℤ) := by
    exact (Finset.sum_sigma' Qset Mset (fun _ m => (ArithmeticFunction.moebius m : ℤ))).symm
  rw [hsum_split, hsum1, hsum2, hsum3, hsigma]
  ring
