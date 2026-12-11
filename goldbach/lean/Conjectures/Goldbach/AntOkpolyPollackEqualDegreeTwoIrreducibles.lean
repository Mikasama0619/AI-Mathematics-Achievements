import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntOkpolyPollackEqualDegreeTwoIrreducibles : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (f : Polynomial (NumberField.RingOfIntegers K)),
    1 ≤ f.natDegree →
    ∃ g h : Polynomial (NumberField.RingOfIntegers K),
      Irreducible g ∧ Irreducible h ∧
      g.natDegree = f.natDegree ∧ h.natDegree = f.natDegree ∧
      f = g + h) := by
  classical
  intro K _ _ f hfdeg
  let O := NumberField.RingOfIntegers K
  set d := f.natDegree
  have hd0 : d ≠ 0 := by omega
  -- Helper: two coprime ideals give a simultaneous congruence solution
  have hcrt : ∀ (A B : Ideal O) (r₁ r₂ : O), A ⊔ B = ⊤ →
      ∃ x : O, x - r₁ ∈ A ∧ x - r₂ ∈ B := by
    intro A B r₁ r₂ hsup
    have h1 : (1 : O) ∈ A ⊔ B := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨u, hu, v, hv, huv⟩
    refine ⟨r₁ * v + r₂ * u, ?_, ?_⟩
    · have heq : r₁ * v + r₂ * u - r₁ = (r₂ - r₁) * u := by
        calc
          r₁ * v + r₂ * u - r₁ = r₁ * (v - 1) + r₂ * u := by ring
          _ = r₁ * (-u) + r₂ * u := by
            have : v - 1 = -u := by
              calc v - 1 = v - (u + v) := by rw [huv]
              _ = -u := by ring
            rw [this]
          _ = (r₂ - r₁) * u := by ring
      rw [heq]; exact A.mul_mem_left (r₂ - r₁) hu
    · have heq : r₁ * v + r₂ * u - r₂ = (r₁ - r₂) * v := by
        calc
          r₁ * v + r₂ * u - r₂ = r₁ * v + r₂ * (u - 1) := by ring
          _ = r₁ * v + r₂ * (-v) := by
            have : u - 1 = -v := by
              calc u - 1 = u - (u + v) := by rw [huv]
              _ = -v := by ring
            rw [this]
          _ = (r₁ - r₂) * v := by ring
      rw [heq]; exact B.mul_mem_left (r₁ - r₂) hv
  -- Helper: if P is maximal and x ∉ P, then P^2 ⊔ span{x} = ⊤
  have hcop_pow2 : ∀ (P : Ideal O) (I : Ideal O), P.IsMaximal → ¬ (I ≤ P) → P ^ 2 ⊔ I = ⊤ := by
    intro P I hPmax hnotle
    by_contra hne
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP2M : P ^ 2 ≤ M := le_sup_left.trans hle
    have hPM : P ≤ M := hMmax.isPrime.le_of_pow_le hP2M
    have hpeq : P = M := hPmax.eq_of_le hMmax.ne_top hPM
    have hIM : I ≤ M := le_sup_right.trans hle
    rw [← hpeq] at hIM
    exact hnotle hIM
  -- Helper: existence of prime ideal avoiding a nonzero element with absNorm > B
  have hexists_prime : ∀ (c : O) (hc : c ≠ 0) (B : ℕ),
      ∃ P : Ideal O, P.IsMaximal ∧ P ≠ ⊥ ∧ c ∉ P ∧ B < P.absNorm := by
    intro c hc B
    set N := (Ideal.span ({c} : Set O)).absNorm
    have hNpos : 0 < N := by
      have hspan_ne : Ideal.span ({c} : Set O) ≠ ⊥ := by
        intro hbot
        have : c ∈ (⊥ : Ideal O) := hbot ▸ Ideal.mem_span_singleton_self c
        exact hc (Ideal.mem_bot.mp this)
      have hne0 : N ≠ 0 := fun h0 => hspan_ne (Ideal.absNorm_eq_zero_iff.mp h0)
      omega
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max B N + 1)
    have hp_not_top : Ideal.span ({(p : O)} : Set O) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      rcases htop with ⟨u, hu⟩
      have h1 : (1 : K) = (p : K) * (u : K) := by
        have := congrArg (algebraMap O K) hu
        simpa using this
      have hpK : (p : K) = algebraMap ℚ K (p : ℚ) := by simp
      have hnorm := congrArg (Algebra.norm ℚ) h1
      rw [map_one, map_mul, hpK, Algebra.norm_algebraMap] at hnorm
      have hu_int : IsIntegral ℤ (u : K) := u.2
      have hnorm_u_int : IsIntegral ℤ (Algebra.norm ℚ (u : K)) :=
        Algebra.isIntegral_norm ℚ hu_int
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_u_int
      have hz' : (z : ℚ) = Algebra.norm ℚ (u : K) := by simpa using hz
      have hq : (1 : ℚ) = ((p : ℤ) ^ Module.finrank ℚ K * z : ℤ) := by
        push_cast
        rw [hz']
        exact hnorm
      have hz_eq : (1 : ℤ) = (p : ℤ) ^ Module.finrank ℚ K * z := by
        exact_mod_cast hq
      have hfin_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hdvd : (p : ℤ) ∣ (1 : ℤ) := by
        refine ⟨(p : ℤ) ^ (Module.finrank ℚ K - 1) * z, ?_⟩
        calc
          (1 : ℤ) = (p : ℤ) ^ Module.finrank ℚ K * z := hz_eq
          _ = (p : ℤ) * ((p : ℤ) ^ (Module.finrank ℚ K - 1) * z) := by
            rw [← mul_assoc, ← pow_succ']
            congr 2
            omega
      have hnat_dvd : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      exact hp_prime.not_dvd_one hnat_dvd
    obtain ⟨P, hPmax, hple⟩ := Ideal.exists_le_maximal _ hp_not_top
    have hPne : P ≠ ⊥ := by
      intro hbot
      have hpmem : (p : O) ∈ (⊥ : Ideal O) := hbot ▸ hple (Ideal.mem_span_singleton_self (p : O))
      have hp0 : (p : O) = 0 := Ideal.mem_bot.mp hpmem
      have : p = 0 := by exact_mod_cast hp0
      exact hp_prime.ne_zero this
    have hcard_eq : P.absNorm = Nat.card (O ⧸ P) := Ideal.absNorm_apply P
    have hne0 : P.absNorm ≠ 0 := fun h0 => hPne (Ideal.absNorm_eq_zero_iff.mp h0)
    have hfin : Finite (O ⧸ P) := Nat.finite_of_card_ne_zero (hcard_eq ▸ hne0)
    letI : Fintype (O ⧸ P) := Fintype.ofFinite (O ⧸ P)
    have hp_dvd_norm : p ∣ P.absNorm := by
      have hpzero : (p : O ⧸ P) = 0 := by
        have hpmem : (p : O) ∈ P := hple (Ideal.mem_span_singleton_self (p : O))
        simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hpmem)
      have hnsmul : p • (1 : O ⧸ P) = 0 := by simpa using hpzero
      have hord_dvd : addOrderOf (1 : O ⧸ P) ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
      have h1ne0 : (1 : O ⧸ P) ≠ 0 := by
        intro h10
        exact hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h10)))
      have hord_ne1 : addOrderOf (1 : O ⧸ P) ≠ 1 := by
        intro h1
        have hsm : (1 : ℕ) • (1 : O ⧸ P) = 0 := h1 ▸ addOrderOf_nsmul_eq_zero (1 : O ⧸ P)
        exact h1ne0 (by simpa using hsm)
      have hord_eq : addOrderOf (1 : O ⧸ P) = p :=
        (hp_prime.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
      rw [hcard_eq, Nat.card_eq_fintype_card, ← hord_eq]
      exact addOrderOf_dvd_card
    have hPnorm_ge : p ≤ P.absNorm := Nat.le_of_dvd (by omega) hp_dvd_norm
    have hcnotP : c ∉ P := by
      intro hcP
      have hle : Ideal.span ({c} : Set O) ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcP)
      have hdvdN : P.absNorm ∣ N := Ideal.absNorm_dvd_absNorm_of_le hle
      have hleN : P.absNorm ≤ N := Nat.le_of_dvd hNpos hdvdN
      have : N < p := lt_of_le_of_lt (le_max_right B N) (Nat.lt_of_succ_le hp_ge)
      omega
    refine ⟨P, hPmax, hPne, hcnotP, ?_⟩
    have : B < p := lt_of_le_of_lt (le_max_left B N) (Nat.lt_of_succ_le hp_ge)
    omega
  -- Helper: P \ P^2 is nonempty for nonzero maximal ideal P
  have hexists_unif : ∀ (P : Ideal O), P.IsMaximal → P ≠ ⊥ → ∃ π : O, π ∈ P ∧ π ∉ P ^ 2 := by
    intro P hPmax hPne
    have hne : P ^ 2 ≠ P := by
      intro heq
      have hlt : P ^ 2 < P := by
        have hle : P ^ 2 ≤ P := Ideal.pow_le_self (by norm_num)
        refine lt_of_le_of_ne hle ?_
        intro h2
        have hmul : P * P = P * ⊤ := by rw [← sq, h2, Ideal.mul_top]
        have htop : P = ⊤ := mul_left_cancel₀ hPne hmul
        exact hPmax.ne_top htop
      exact (ne_of_lt hlt) heq
    by_contra hno
    push Not at hno
    have hle1 : P ≤ P ^ 2 := fun x hx => hno x hx
    exact hne (le_antisymm (Ideal.pow_le_self (by norm_num)) hle1)
  -- Helper: primitive polynomial if leadingCoeff and coeff 0 are coprime (or one is a unit)
  have hprim_of_coprime : ∀ (q : Polynomial O),
      IsCoprime q.leadingCoeff (q.coeff 0) → q.IsPrimitive := by
    intro q ⟨u, v, huv⟩
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have hr1 : r ∣ q.leadingCoeff := hr q.natDegree
    have hr0 : r ∣ q.coeff 0 := hr 0
    have hdvd1 : r ∣ (1 : O) := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hr1 u) (dvd_mul_of_dvd_right hr0 v)
    exact isUnit_of_dvd_one hdvd1
  -- Choose leading coefficients c_g, c_h with c_g + c_h = f.leadingCoeff
  set a := f.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hf0 => by
    have : d = 0 := by simp [d, hf0]
    omega)
  let cg : O := if a = 1 then 2 else 1
  let ch : O := a - cg
  have hcg0 : cg ≠ 0 := by
    by_cases ha1 : a = 1
    · simp only [cg, ha1, ↓reduceIte]
      intro h2
      have : (2 : ℕ) = 0 := by exact_mod_cast h2
      omega
    · simp only [cg, ha1, ↓reduceIte]; exact one_ne_zero
  have hch0 : ch ≠ 0 := by
    by_cases ha1 : a = 1
    · simp only [ch, cg, ha1, ↓reduceIte]
      have : (1 : O) - 2 = -1 := by ring
      rw [this]; exact neg_ne_zero.mpr one_ne_zero
    · simp only [ch, cg, ha1, ↓reduceIte]
      exact sub_ne_zero.mpr ha1
  have hprod0 : cg * ch ≠ 0 := mul_ne_zero hcg0 hch0
  obtain ⟨P, hPmax, hPne, hprodP, _⟩ := hexists_prime (cg * ch) hprod0 0
  obtain ⟨Q, hQmax, hQne, hprodQ, hQPnorm⟩ := hexists_prime (cg * ch) hprod0 P.absNorm
  have hPQ : P ≠ Q := fun h => by rw [h] at hQPnorm; exact lt_irrefl _ hQPnorm
  have hcgP : cg ∉ P := fun h => hprodP (P.mul_mem_right ch h)
  have hchQ : ch ∉ Q := fun h => hprodQ (Q.mul_mem_left cg h)
  have hPQ_sup : P ⊔ Q = ⊤ := by
    by_contra hne
    have hpeq := hPmax.eq_of_le hne le_sup_left
    have hqeq := hQmax.eq_of_le hne le_sup_right
    exact hPQ (hpeq.trans hqeq.symm)
  have hP2Q2_sup : P ^ 2 ⊔ Q ^ 2 = ⊤ := by
    refine hcop_pow2 P (Q ^ 2) hPmax ?_
    intro hle
    have hQP : Q ≤ P := hPmax.isPrime.le_of_pow_le hle
    exact hPQ (hQmax.eq_of_le hPmax.ne_top hQP).symm
  obtain ⟨πP, hπP, hπP2⟩ := hexists_unif P hPmax hPne
  obtain ⟨πQ, hπQ, hπQ2⟩ := hexists_unif Q hQmax hQne
  -- Choose g0 via CRT: g0 ≡ πP (mod P^2), g0 ≡ f.coeff 0 - πQ (mod Q^2), plus coprimality with cg or ch
  obtain ⟨g0', hg0'P, hg0'Q⟩ := hcrt (P ^ 2) (Q ^ 2) πP (f.coeff 0 - πQ) hP2Q2_sup
  have hIcop : (P ^ 2 * Q ^ 2) ⊔ Ideal.span ({cg * ch} : Set O) = ⊤ := by
    have h1 : P ^ 2 ⊔ Ideal.span ({cg * ch} : Set O) = ⊤ :=
      hcop_pow2 P _ hPmax (fun hle => hprodP (hle (Ideal.mem_span_singleton_self _)))
    have h2 : Q ^ 2 ⊔ Ideal.span ({cg * ch} : Set O) = ⊤ :=
      hcop_pow2 Q _ hQmax (fun hle => hprodQ (hle (Ideal.mem_span_singleton_self _)))
    exact Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr h1).mul_left (Ideal.isCoprime_iff_sup_eq.mpr h2))
  let target0 : O := if a = 1 then 1 else f.coeff 0 - 1
  obtain ⟨g0, hg0_pq, hg0_I⟩ := hcrt (P ^ 2 * Q ^ 2) (Ideal.span ({cg * ch} : Set O)) g0' target0 hIcop
  have hg0P2 : g0 - πP ∈ P ^ 2 := by
    have h1 : g0 - g0' ∈ P ^ 2 := Ideal.mul_le_right hg0_pq |> fun _ => Ideal.mul_le_left hg0_pq
    have := (P ^ 2).add_mem h1 hg0'P
    simpa [sub_add_sub_cancel] using this
  have hg0Q2 : (f.coeff 0 - g0) - πQ ∈ Q ^ 2 := by
    have h1 : g0 - g0' ∈ Q ^ 2 := Ideal.mul_le_right hg0_pq
    have h2 : g0 - (f.coeff 0 - πQ) ∈ Q ^ 2 := by
      have := (Q ^ 2).add_mem h1 hg0'Q
      simpa [sub_add_sub_cancel] using this
    have := (Q ^ 2).neg_mem h2
    have heq : -(g0 - (f.coeff 0 - πQ)) = (f.coeff 0 - g0) - πQ := by ring
    rwa [heq] at this
  -- Choose middle coefficients g_j for 1 ≤ j < d
  have hmid : ∀ j : ℕ, ∃ x : O, x ∈ P ∧ f.coeff j - x ∈ Q := by
    intro j
    obtain ⟨x, hxP, hxQ⟩ := hcrt P Q 0 (f.coeff j) hPQ_sup
    refine ⟨x, by simpa using hxP, ?_⟩
    have := Q.neg_mem hxQ
    simpa using this
  choose gmid hgmidP hgmidQ using hmid
  let gcoeff : ℕ → O := fun j =>
    if j = d then cg else if j = 0 then g0 else if j < d then gmid j else 0
  let g : Polynomial O := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (gcoeff j)
  let h : Polynomial O := f - g
  have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → Polynomial O) (j : ℕ),
      (∑ b ∈ s, F b).coeff j = ∑ b ∈ s, (F b).coeff j := by
    intro s F j
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hg_coeff : ∀ j : ℕ, g.coeff j = gcoeff j := by
    intro j
    rw [show g = ∑ b ∈ Finset.range (d + 1), Polynomial.monomial b (gcoeff b) from rfl, hsum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hj : j ≤ d
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    · have hgt : d < j := by omega
      have hzero : gcoeff j = 0 := by
        simp only [gcoeff, if_neg (ne_of_gt hgt), if_neg (by omega : j ≠ 0), if_neg (not_lt_of_ge (le_of_lt hgt))]
      rw [hzero]
      apply Finset.sum_eq_zero
      intro b hb
      have hlt : b < d + 1 := Finset.mem_range.mp hb
      simp [show b ≠ j by omega]
  have hg_deg : g.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      rw [hg_coeff]
      simp only [gcoeff, if_neg (ne_of_gt hj), if_neg (by omega : j ≠ 0), if_neg (not_lt_of_ge (le_of_lt hj))]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hg_coeff]
      simpa [gcoeff] using hcg0
  have hh_deg : h.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hj, hg_coeff]
      simp only [gcoeff, if_neg (ne_of_gt hj), if_neg (by omega : j ≠ 0), if_neg (not_lt_of_ge (le_of_lt hj)), sub_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_sub, hg_coeff]
      have hfd : f.coeff d = a := rfl
      rw [hfd]
      simpa [gcoeff, ch] using hch0
  have hg_lc : g.leadingCoeff = cg := by
    rw [Polynomial.leadingCoeff, hg_deg, hg_coeff]
    simp [gcoeff]
  have hh_lc : h.leadingCoeff = ch := by
    rw [Polynomial.leadingCoeff, hh_deg, Polynomial.coeff_sub, hg_coeff]
    have hfd : f.coeff d = a := rfl
    rw [hfd]
    simp [gcoeff, ch]
  have hg_c0 : g.coeff 0 = g0 := by
    rw [hg_coeff]
    simp [gcoeff, Ne.symm hd0]
  have hh_c0 : h.coeff 0 = f.coeff 0 - g0 := by
    rw [Polynomial.coeff_sub, hg_c0]
  have hg_eis : g.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hg_lc]; exact hcgP
    · intro k hk
      rw [hg_deg] at hk
      rw [hg_coeff]
      simp only [gcoeff, if_neg (ne_of_lt hk)]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        have hmem := P.add_mem (Ideal.pow_le_self (by norm_num) hg0P2) hπP
        simpa [sub_add_cancel] using hmem
      · simp only [hk0, ↓reduceIte, if_pos hk]
        exact hgmidP k
    · rw [hg_c0]
      intro hmem
      have hsub := (P ^ 2).sub_mem hmem hg0P2
      have heq : g0 - (g0 - πP) = πP := by ring
      rw [heq] at hsub
      exact hπP2 hsub
  have hh_eis : h.IsEisensteinAt Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hh_lc]; exact hchQ
    · intro k hk
      rw [hh_deg] at hk
      rw [Polynomial.coeff_sub, hg_coeff]
      simp only [gcoeff, if_neg (ne_of_lt hk)]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        have hmem := Q.add_mem (Ideal.pow_le_self (by norm_num) hg0Q2) hπQ
        simpa [sub_add_cancel] using hmem
      · simp only [hk0, ↓reduceIte, if_pos hk]
        exact hgmidQ k
    · rw [hh_c0]
      intro hmem
      have hsub := (Q ^ 2).sub_mem hmem hg0Q2
      have heq : (f.coeff 0 - g0) - ((f.coeff 0 - g0) - πQ) = πQ := by ring
      rw [heq] at hsub
      exact hπQ2 hsub
  have hg_prim : g.IsPrimitive := by
    apply hprim_of_coprime
    rw [hg_lc, hg_c0]
    by_cases ha1 : a = 1
    · rcases Ideal.mem_span_singleton.mp hg0_I with ⟨t, ht⟩
      simp only [target0, ha1, ↓reduceIte] at ht
      refine ⟨-(ch * t), 1, ?_⟩
      calc
        -(ch * t) * cg + 1 * g0 = g0 - (cg * ch) * t := by ring
        _ = 1 := by
          have : g0 - 1 = cg * ch * t := ht
          calc g0 - cg * ch * t = g0 - (g0 - 1) := by rw [← this]
          _ = 1 := by ring
    · have hcg1 : cg = 1 := by simp [cg, ha1]
      rw [hcg1]
      exact ⟨1, 0, by ring⟩
  have hh_prim : h.IsPrimitive := by
    apply hprim_of_coprime
    rw [hh_lc, hh_c0]
    by_cases ha1 : a = 1
    · have hch_neg1 : ch = -1 := by simp [ch, cg, ha1]; ring
      rw [hch_neg1]
      exact ⟨-1, 0, by ring⟩
    · rcases Ideal.mem_span_singleton.mp hg0_I with ⟨t, ht⟩
      simp only [target0, ha1, ↓reduceIte] at ht
      refine ⟨cg * t, 1, ?_⟩
      calc
        cg * t * ch + 1 * (f.coeff 0 - g0) = (f.coeff 0 - g0) + (cg * ch) * t := by ring
        _ = (f.coeff 0 - g0) + (g0 - (f.coeff 0 - 1)) := by rw [← ht]
        _ = 1 := by ring
  refine ⟨g, h, hg_eis.irreducible hPmax.isPrime hg_prim (by omega),
    hh_eis.irreducible hQmax.isPrime hh_prim (by omega), hg_deg, hh_deg, ?_⟩
  simp [h]
