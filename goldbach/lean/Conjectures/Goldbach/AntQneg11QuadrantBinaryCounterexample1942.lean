import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def hasDivLe (n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 =>
    if 2 ≤ d + 1 ∧ (d + 1) * (d + 1) ≤ n ∧ Nat.mod n (d + 1) = 0 then true
    else hasDivLe n d

private theorem not_prime_of_hasDivLe {n k : ℕ} (h : hasDivLe n k = true) : ¬ n.Prime := by
  induction k with
  | zero => simp [hasDivLe] at h
  | succ d ih =>
    unfold hasDivLe at h
    split_ifs at h with hcond
    · rcases hcond with ⟨hd2, hdsq, hmod⟩
      intro hp
      have hdvd : d + 1 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (d + 1) hdvd with h1 | hself
      · omega
      · nlinarith
    · exact ih h

private def pairNotBothPrime (x y : ℕ) : Bool :=
  hasDivLe (x * x + x * y + 3 * y * y) 74 ||
    hasDivLe ((19 - x) * (19 - x) + (19 - x) * (42 - y) + 3 * (42 - y) * (42 - y)) 74

private def checkRow (x : ℕ) : ℕ → Bool
  | 0 => true
  | y + 1 => pairNotBothPrime x (y + 1) && checkRow x y

private theorem checkRow_spec {x m : ℕ} (h : checkRow x m = true) :
    ∀ y : ℕ, 1 ≤ y → y ≤ m →
      ¬ ((x * x + x * y + 3 * y * y).Prime ∧
        ((19 - x) * (19 - x) + (19 - x) * (42 - y) + 3 * (42 - y) * (42 - y)).Prime) := by
  induction m with
  | zero => intro y h1 h0; omega
  | succ k ih =>
    unfold checkRow at h
    rw [Bool.and_eq_true] at h
    intro y h1 hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · unfold pairNotBothPrime at h
      rw [Bool.or_eq_true] at h
      rintro ⟨hp1, hp2⟩
      rcases h.1 with hc1 | hc2
      · exact not_prime_of_hasDivLe hc1 hp1
      · exact not_prime_of_hasDivLe hc2 hp2
    · exact ih h.2 y h1 (Nat.lt_succ_iff.mp hlt)

private def checkGrid : ℕ → Bool
  | 0 => true
  | x + 1 => checkRow (x + 1) 41 && checkGrid x

private theorem checkGrid_spec {k : ℕ} (h : checkGrid k = true) :
    ∀ x y : ℕ, 1 ≤ x → x ≤ k → 1 ≤ y → y ≤ 41 →
      ¬ ((x * x + x * y + 3 * y * y).Prime ∧
        ((19 - x) * (19 - x) + (19 - x) * (42 - y) + 3 * (42 - y) * (42 - y)).Prime) := by
  induction k with
  | zero => intro x y h1 h0; omega
  | succ m ih =>
    unfold checkGrid at h
    rw [Bool.and_eq_true] at h
    intro x y hx1 hxle hy1 hyle
    rcases Nat.eq_or_lt_of_le hxle with rfl | hlt
    · exact checkRow_spec h.1 y hy1 hyle
    · exact ih h.2 x y hx1 (Nat.lt_succ_iff.mp hlt) hy1 hyle

private theorem checkGrid_9 : checkGrid 9 = true := by decide

theorem Conjectures.Goldbach.AntQneg11QuadrantBinaryCounterexample1942 : (by
  classical
  exact ¬ ∃ p q : QuadraticAlgebra ℤ (-3) 1,
    Prime p ∧ Prime q ∧
    0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
    p + q = ⟨19, 42⟩) := by
  have hformula : ∀ z : QuadraticAlgebra ℤ (-3) 1,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 := by
    intro z; simp [QuadraticAlgebra.norm]; ring
  have hnn : ∀ z : QuadraticAlgebra ℤ (-3) 1, 0 ≤ QuadraticAlgebra.norm z :=
    fun z => by have := hformula z; nlinarith
  have hprime_norm : ∀ p : QuadraticAlgebra ℤ (-3) 1,
      Prime p → 0 < p.im → (QuadraticAlgebra.norm p).natAbs.Prime := by
    intro p hp hpim
    set n := (QuadraticAlgebra.norm p).natAbs
    have hn_ge : 2 ≤ n := by
      have hf := hformula p
      have h3 : 3 ≤ QuadraticAlgebra.norm p := by nlinarith
      omega
    have hkey : ∀ k : ℕ, 0 < k → p ∣ (⟨(k : ℤ), 0⟩ : QuadraticAlgebra ℤ (-3) 1) → n.Prime := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkpos hdvd
        by_cases hk1 : k = 1
        · subst hk1
          have h1 : (⟨((1 : ℕ) : ℤ), 0⟩ : QuadraticAlgebra ℤ (-3) 1) = 1 := by
            ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
          rw [h1] at hdvd
          exact (hp.not_unit (isUnit_of_dvd_one hdvd)).elim
        · set q := k.minFac
          have hqprime : q.Prime := Nat.minFac_prime hk1
          have hqdvd : q ∣ k := Nat.minFac_dvd k
          set m := k / q
          have hkm : q * m = k := Nat.mul_div_cancel' hqdvd
          have hprod : (⟨(k : ℤ), 0⟩ : QuadraticAlgebra ℤ (-3) 1) =
              (⟨(q : ℤ), 0⟩ : QuadraticAlgebra ℤ (-3) 1) * ⟨(m : ℤ), 0⟩ := by
            ext <;> simp [← hkm]
          rw [hprod] at hdvd
          rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | hdm
          · have hmul_norm : (q : ℤ) * (q : ℤ) = QuadraticAlgebra.norm p * QuadraticAlgebra.norm c := by
              have h := congrArg QuadraticAlgebra.norm hc
              rw [map_mul QuadraticAlgebra.norm] at h
              simpa [QuadraticAlgebra.norm] using h
            have hmul_nat : q * q = n * (QuadraticAlgebra.norm c).natAbs := by
              have h := congrArg Int.natAbs hmul_norm
              simpa [Int.natAbs_mul, n] using h
            have hndvd : n ∣ q ^ 2 := by
              rw [sq]
              exact ⟨(QuadraticAlgebra.norm c).natAbs, hmul_nat⟩
            rcases (Nat.dvd_prime_pow hqprime).mp hndvd with ⟨e, he2, hneq⟩
            have he_cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
            rcases he_cases with rfl | rfl | rfl
            · rw [hneq] at hn_ge; simp at hn_ge
            · rw [hneq]; simpa using hqprime
            · exfalso
              have hcn : (QuadraticAlgebra.norm c).natAbs = 1 := by
                have hqpos : 0 < q * q := Nat.mul_pos hqprime.pos hqprime.pos
                have : q * q * 1 = q * q * (QuadraticAlgebra.norm c).natAbs := by
                  rw [hneq, sq] at hmul_nat
                  simpa using hmul_nat
                exact (Nat.eq_of_mul_eq_mul_left hqpos this).symm
              have hcn1 : QuadraticAlgebra.norm c = 1 := by
                have hcnn := hnn c
                omega
              have hcf := hformula c
              have hcim : c.im = 0 := by
                by_contra hne
                have : c.im ≤ -1 ∨ 1 ≤ c.im := by omega
                rcases this with h | h <;> nlinarith
              have hcre : c.re = 1 ∨ c.re = -1 := by
                have : c.re ≤ -2 ∨ c.re = -1 ∨ c.re = 0 ∨ c.re = 1 ∨ 2 ≤ c.re := by omega
                rcases this with h | h | h | h | h
                · nlinarith
                · right; exact h
                · nlinarith
                · left; exact h
                · nlinarith
              have him := congrArg QuadraticAlgebra.im hc
              simp [hcim] at him
              rcases hcre with hcre | hcre <;> rw [hcre] at him <;> omega
          · have hm_lt : m < k := Nat.div_lt_self hkpos hqprime.one_lt
            have hm_pos : 0 < m := by
              rcases Nat.eq_zero_or_pos m with h0 | hpos
              · rw [h0, mul_zero] at hkm; omega
              · exact hpos
            exact ih m hm_lt hm_pos hdm
    have hn_pos : 0 < n := by omega
    have hdvd_n : p ∣ (⟨(n : ℤ), 0⟩ : QuadraticAlgebra ℤ (-3) 1) := by
      refine ⟨⟨p.re + p.im, -p.im⟩, ?_⟩
      have hnp := hnn p
      have hn_eq : (n : ℤ) = QuadraticAlgebra.norm p := by omega
      ext
      · simp [QuadraticAlgebra.norm] at hn_eq ⊢
        linarith
      · simp
        ring
    exact hkey n hn_pos hdvd_n
  rintro ⟨p, q, hp, hq, hpre, hpim, hqre, hqim, hpq⟩
  have hre_sum : p.re + q.re = 19 := by
    have := congrArg QuadraticAlgebra.re hpq; simpa using this
  have him_sum : p.im + q.im = 42 := by
    have := congrArg QuadraticAlgebra.im hpq; simpa using this
  have hp_norm_prime := hprime_norm p hp hpim
  have hq_norm_prime := hprime_norm q hq hqim
  set x := p.re.toNat
  set y := p.im.toNat
  have hx_eq : (x : ℤ) = p.re := Int.toNat_of_nonneg (by omega)
  have hy_eq : (y : ℤ) = p.im := Int.toNat_of_nonneg (by omega)
  have hqx_eq : ((19 - x : ℕ) : ℤ) = q.re := by omega
  have hqy_eq : ((42 - y : ℕ) : ℤ) = q.im := by omega
  have hnp_eq : (QuadraticAlgebra.norm p).natAbs = x * x + x * y + 3 * y * y := by
    have h : QuadraticAlgebra.norm p = ((x * x + x * y + 3 * y * y : ℕ) : ℤ) := by
      simp [QuadraticAlgebra.norm, hx_eq, hy_eq]
    rw [h, Int.natAbs_natCast]
  have hnq_eq : (QuadraticAlgebra.norm q).natAbs =
      (19 - x) * (19 - x) + (19 - x) * (42 - y) + 3 * (42 - y) * (42 - y) := by
    have h : QuadraticAlgebra.norm q =
        (((19 - x) * (19 - x) + (19 - x) * (42 - y) + 3 * (42 - y) * (42 - y) : ℕ) : ℤ) := by
      simp [QuadraticAlgebra.norm, hqx_eq, hqy_eq]
    rw [h, Int.natAbs_natCast]
  rw [hnp_eq] at hp_norm_prime
  rw [hnq_eq] at hq_norm_prime
  by_cases hx9 : x ≤ 9
  · exact checkGrid_spec checkGrid_9 x y (by omega) hx9 (by omega) (by omega)
      ⟨hp_norm_prime, hq_norm_prime⟩
  · have hx' : 19 - (19 - x) = x := by omega
    have hy' : 42 - (42 - y) = y := by omega
    have hcontra := checkGrid_spec checkGrid_9 (19 - x) (42 - y) (by omega) (by omega) (by omega) (by omega)
    rw [hx', hy'] at hcontra
    exact hcontra ⟨hq_norm_prime, hp_norm_prime⟩
