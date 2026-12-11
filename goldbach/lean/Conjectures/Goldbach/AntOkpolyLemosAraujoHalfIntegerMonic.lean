import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

theorem Conjectures.Goldbach.AntOkpolyLemosAraujoHalfIntegerMonic : (by
  classical
  exact ∀ (m : ℕ), 1 ≤ m → Squarefree (4 * m - 1) →
    ∀ f : Polynomial (QuadraticAlgebra ℤ (-(m : ℤ)) 1),
      f.Monic → 2 ≤ f.natDegree →
      ∃ g h : Polynomial (QuadraticAlgebra ℤ (-(m : ℤ)) 1),
        g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
        f = g + h) := by
  intro m hm hsq f hf hd
  let R := QuadraticAlgebra ℤ (-(m : ℤ)) 1
  have hnorm_formula : ∀ z : R,
      4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + (4 * (m : ℤ) - 1) * z.im ^ 2 := by
    intro z
    simp [QuadraticAlgebra.norm]
    ring
  have hzero_of_norm : ∀ z : R, QuadraticAlgebra.norm z = 0 → z = 0 := by
    intro z hz
    have hf4 := hnorm_formula z
    rw [hz] at hf4
    have h4m : 3 ≤ 4 * (m : ℤ) - 1 := by omega
    have him : z.im = 0 := by nlinarith
    have hre : z.re = 0 := by nlinarith
    ext <;> simp [hre, him]
  have hnorm0 : QuadraticAlgebra.norm (0 : R) = 0 := by simp [QuadraticAlgebra.norm]
  have : NoZeroDivisors R := ⟨by
    intro a b hab
    have hn : QuadraticAlgebra.norm a * QuadraticAlgebra.norm b = 0 := by
      rw [← map_mul QuadraticAlgebra.norm, hab, hnorm0]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl (hzero_of_norm a ha)
    · exact Or.inr (hzero_of_norm b hb)⟩
  have : Nontrivial R := ⟨⟨0, 1, by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp [QuadraticAlgebra.re_one] at this⟩⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  -- Step 1: prime ideal criterion for inert odd primes p
  have hnat_mul : ∀ (k : ℕ) (w : R), (k : R) * w = ⟨(k : ℤ) * w.re, (k : ℤ) * w.im⟩ := by
    intro k w
    induction k with
    | zero => ext <;> simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ih]
      ext
      · change (j : ℤ) * w.re + w.re = ((j + 1 : ℕ) : ℤ) * w.re
        push_cast
        ring
      · change (j : ℤ) * w.im + w.im = ((j + 1 : ℕ) : ℤ) * w.im
        push_cast
        ring
  have hspan_mem : ∀ (p : ℕ) (z : R),
      z ∈ Ideal.span ({(p : R)} : Set R) ↔ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
    intro p z
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      rw [hnat_mul p w]
      exact ⟨⟨w.re, rfl⟩, ⟨w.im, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨a, b⟩, ?_⟩
      rw [hnat_mul p ⟨a, b⟩]
      ext <;> simp [ha, hb]
  have hspan_sq_mem : ∀ (p : ℕ) (z : R),
      z ∈ (Ideal.span ({(p : R)} : Set R)) ^ 2 ↔ (((p : ℤ) ^ 2) ∣ z.re ∧ ((p : ℤ) ^ 2) ∣ z.im) := by
    intro p z
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hsq_mul : ∀ w : R, (p : R) ^ 2 * w = ⟨(p : ℤ) ^ 2 * w.re, (p : ℤ) ^ 2 * w.im⟩ := by
      intro w
      rw [sq, mul_assoc, hnat_mul p w, hnat_mul p _]
      ext <;> simp [sq, mul_assoc]
    constructor
    · rintro ⟨w, rfl⟩
      rw [hsq_mul w]
      exact ⟨⟨w.re, rfl⟩, ⟨w.im, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨a, b⟩, ?_⟩
      rw [hsq_mul ⟨a, b⟩]
      ext <;> simp [ha, hb]
  let D : ℕ := 4 * m - 1
  have hD_ge3 : 3 ≤ D := by omega
  have hD_odd : Odd D := ⟨2 * m - 1, by omega⟩
  have hprime_ideal : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ¬ IsSquare (-(D : ZMod p)) →
      (Ideal.span ({(p : R)} : Set R)).IsPrime := by
    intro p hp hp2 hnsq
    have : Fact p.Prime := ⟨hp⟩
    rw [Ideal.isPrime_iff]
    constructor
    · intro htop
      have h1 : (1 : R) ∈ Ideal.span ({(p : R)} : Set R) := by rw [htop]; trivial
      have hd1 := ((hspan_mem p 1).mp h1).1
      rw [QuadraticAlgebra.re_one] at hd1
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp hd1
      exact hp.not_dvd_one this
    · intro a b hab
      have hab_re := ((hspan_mem p (a * b)).mp hab).1
      have hab_im := ((hspan_mem p (a * b)).mp hab).2
      have hnorm_ab : (p : ℤ) ∣ QuadraticAlgebra.norm (a * b) := by
        rcases hab_re with ⟨u, hu⟩
        rcases hab_im with ⟨v, hv⟩
        have hnf : QuadraticAlgebra.norm (a * b) =
            (a * b).re * (a * b).re + (a * b).re * (a * b).im + (m : ℤ) * (a * b).im * (a * b).im := by
          simp [QuadraticAlgebra.norm]
        refine ⟨(a * b).re * u + (a * b).re * v + (m : ℤ) * (a * b).im * v, ?_⟩
        rw [hnf, hu, hv]
        ring
      rw [map_mul QuadraticAlgebra.norm] at hnorm_ab
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnorm_zero : ∀ z : R, (p : ℤ) ∣ QuadraticAlgebra.norm z → z ∈ Ideal.span ({(p : R)} : Set R) := by
        intro z hzn
        have hz4 : (p : ℤ) ∣ (2 * z.re + z.im) ^ 2 + (D : ℤ) * z.im ^ 2 := by
          have hf4 := hnorm_formula z
          have hDint : (D : ℤ) = 4 * (m : ℤ) - 1 := by omega
          rw [← hDint] at hf4
          rw [← hf4]
          exact dvd_mul_of_dvd_right hzn 4
        have hcast : (((2 * z.re + z.im) ^ 2 + (D : ℤ) * z.im ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz4
        push_cast at hcast
        have him0 : (z.im : ZMod p) = 0 := by
          by_contra hne
          apply hnsq
          refine ⟨(2 * (z.re : ZMod p) + (z.im : ZMod p)) * (z.im : ZMod p)⁻¹, ?_⟩
          have hsq' : (2 * (z.re : ZMod p) + (z.im : ZMod p)) ^ 2 = -(D : ZMod p) * (z.im : ZMod p) ^ 2 := by
            linear_combination hcast
          have hinv : (z.im : ZMod p) ^ 2 * ((z.im : ZMod p)⁻¹) ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
          calc -(D : ZMod p) = (-(D : ZMod p) * (z.im : ZMod p) ^ 2) * ((z.im : ZMod p)⁻¹) ^ 2 := by
                rw [mul_assoc, hinv, mul_one]
            _ = (2 * (z.re : ZMod p) + (z.im : ZMod p)) ^ 2 * ((z.im : ZMod p)⁻¹) ^ 2 := by rw [← hsq']
            _ = ((2 * (z.re : ZMod p) + (z.im : ZMod p)) * (z.im : ZMod p)⁻¹) *
                ((2 * (z.re : ZMod p) + (z.im : ZMod p)) * (z.im : ZMod p)⁻¹) := by ring
        rw [him0] at hcast
        have h2re : (2 * (z.re : ZMod p)) ^ 2 = 0 := by simpa using hcast
        have h2re0 : (2 : ZMod p) * (z.re : ZMod p) = 0 := sq_eq_zero_iff.mp h2re
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          rcases (Nat.dvd_prime Nat.prime_two).mp h2dvd with h1 | h2
          · exact hp.ne_one h1
          · exact hp2 h2
        have hre0 : (z.re : ZMod p) = 0 := (mul_eq_zero.mp h2re0).resolve_left h2ne
        rw [hspan_mem]
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0,
          (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0⟩
      rcases hp_int.dvd_or_dvd hnorm_ab with ha | hb
      · exact Or.inl (hnorm_zero a ha)
      · exact Or.inr (hnorm_zero b hb)
  -- Step 2: infinitely many inert odd primes p > B via CRT + Jacobi reciprocity
  have hexists_inert : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ p ≠ 2 ∧ ¬ IsSquare (-(D : ZMod p)) := by
    intro B
    let ℓ := D.minFac
    have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_dvd : ℓ ∣ D := Nat.minFac_dvd D
    have hℓ_odd : ℓ ≠ 2 := by
      intro h2
      have : 2 ∣ D := h2 ▸ hℓ_dvd
      rcases hD_odd with ⟨k, hk⟩
      omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hD_div : ℓ * (D / ℓ) = D := Nat.mul_div_cancel' hℓ_dvd
    have hDdiv_pos : 0 < D / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ_dvd) hℓ.pos
    have : NeZero (D / ℓ) := ⟨by omega⟩
    have hcop_ℓ_Ddiv : Nat.Coprime ℓ (D / ℓ) := by
      rw [hℓ.coprime_iff_not_dvd]
      intro hdvd
      have hsq_dvd : ℓ * ℓ ∣ D := by
        rw [← hD_div]
        exact mul_dvd_mul_left ℓ hdvd
      have hu : IsUnit ℓ := hsq ℓ hsq_dvd
      exact hℓ.ne_one (Nat.isUnit_iff.mp hu)
    obtain ⟨r_z, hr_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ) (by
      intro h2
      rw [ZMod.ringChar_zmod_n] at h2
      exact hℓ_odd h2)
    let r : ℕ := r_z.val
    have hr_cast : (r : ZMod ℓ) = r_z := ZMod.natCast_zmod_val r_z
    have hr_leg : legendreSym ℓ (r : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [hr_cast] using hr_nsq
    let S := (Finset.range (max B 2 + 1)).filter (fun s => s.Prime ∧ s ≠ ℓ)
    let Q := 4 * (D / ℓ) * (∏ s ∈ S, s)
    have hcop_ℓ_4 : Nat.Coprime ℓ 4 := by
      rw [hℓ.coprime_iff_not_dvd]
      intro hd4
      have : ℓ ∣ 2 * 2 := hd4
      rcases hℓ.dvd_mul.mp this with h2 | h2
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
        · exact hℓ.ne_one h1
        · exact hℓ_odd h2'
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
        · exact hℓ.ne_one h1
        · exact hℓ_odd h2'
    have hcop_ℓ_S : Nat.Coprime ℓ (∏ s ∈ S, s) := by
      refine Nat.Coprime.prod_right fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).2
      exact (Nat.coprime_primes hℓ hs'.1).mpr hs'.2.symm
    have hcop_ℓ_Q : Nat.Coprime ℓ Q := (hcop_ℓ_4.mul_right hcop_ℓ_Ddiv).mul_right hcop_ℓ_S
    let crt := Nat.chineseRemainder hcop_ℓ_Q r 1
    let N : ℕ := crt.val + ℓ * Q
    have hQ_pos : 0 < Q := by
      have hS_pos : 0 < ∏ s ∈ S, s := Finset.prod_pos fun s hs => (Finset.mem_filter.mp hs).2.1.pos
      positivity
    have hN_gt1 : 1 < N := by
      have hℓ2 : 2 ≤ ℓ := hℓ.two_le
      dsimp only [N]
      nlinarith
    have hN_mod_ℓ : N ≡ r [MOD ℓ] := by
      have h1 := crt.property.1
      change (crt.val + ℓ * Q) % ℓ = r % ℓ
      rw [Nat.add_mul_mod_self_left]
      exact h1
    have hN_mod_Q : N ≡ 1 [MOD Q] := by
      have h2 := crt.property.2
      change (crt.val + ℓ * Q) % Q = 1 % Q
      rw [mul_comm ℓ Q, Nat.add_mul_mod_self_left]
      exact h2
    have hN_mod_4 : N % 4 = 1 := by
      have h4Q : 4 ∣ Q := dvd_mul_of_dvd_left (dvd_mul_right 4 (D / ℓ)) _
      exact (hN_mod_Q.of_dvd h4Q)
    have hN_odd : Odd N := ⟨2 * (N / 4), by omega⟩
    have hN_mod_Ddiv : N ≡ 1 [MOD (D / ℓ)] := by
      have hDQ : (D / ℓ) ∣ Q := dvd_mul_of_dvd_left (dvd_mul_left (D / ℓ) 4) _
      exact hN_mod_Q.of_dvd hDQ
    have hjac : jacobiSym (-(D : ℤ)) N = -1 := by
      rw [show (-(D : ℤ)) = (-1 : ℤ) * (D : ℤ) by ring, jacobiSym.mul_left]
      have hneg1 : jacobiSym (-1 : ℤ) N = 1 := by
        rw [jacobiSym.at_neg_one hN_odd]
        have hN4 : (N : ZMod 4) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff N 1 4).mpr hN_mod_4
        rw [hN4]
        rfl
      rw [hneg1, one_mul]
      have hrec : jacobiSym (D : ℤ) N = jacobiSym (N : ℤ) D := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hN_mod_4 hD_odd]
      rw [hrec, ← hD_div, jacobiSym.mul_right]
      have h1 : jacobiSym (N : ℤ) ℓ = -1 := by
        have hmod : (N : ℤ) % (ℓ : ℤ) = (r : ℤ) % (ℓ : ℤ) := by
          exact_mod_cast hN_mod_ℓ
        rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
        exact hr_leg
      have h2 : jacobiSym (N : ℤ) (D / ℓ) = 1 := by
        have hmod : (N : ℤ) % ((D / ℓ : ℕ) : ℤ) = 1 % ((D / ℓ : ℕ) : ℤ) := by
          exact_mod_cast hN_mod_Ddiv
        rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
      rw [h1, h2, mul_one]
    have hex_pf : ∃ p ∈ N.primeFactorsList, jacobiSym (-(D : ℤ)) p = -1 := by
      by_contra hall
      push Not at hall
      have hprod : jacobiSym (-(D : ℤ)) N = (N.primeFactorsList.map (fun p => jacobiSym (-(D : ℤ)) p)).prod := by
        have hne0 : N ≠ 0 := by omega
        have hlen : ∀ l : List ℕ, (∀ x ∈ l, x ≠ 0) →
            jacobiSym (-(D : ℤ)) l.prod = (l.map (fun p => jacobiSym (-(D : ℤ)) p)).prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a t ih =>
            intro hne
            have ha0 : a ≠ 0 := hne a (by simp)
            have ht0 : t.prod ≠ 0 := List.prod_ne_zero fun h0 => hne 0 (by simp [h0]) rfl
            rw [List.prod_cons, jacobiSym.mul_right' _ ha0 ht0, List.map_cons, List.prod_cons,
              ih (fun x hx => hne x (by simp [hx]))]
        have hne_list : ∀ x ∈ N.primeFactorsList, x ≠ 0 := fun x hx =>
          (Nat.prime_of_mem_primeFactorsList hx).ne_zero
        rw [← hlen N.primeFactorsList hne_list, Nat.prod_primeFactorsList hne0]
      rw [hprod] at hjac
      have hall01 : ∀ l : List ℤ, (∀ x ∈ l, x = 0 ∨ x = 1) → l.prod = 0 ∨ l.prod = 1 := by
        intro l
        induction l with
        | nil => intro _; exact Or.inr rfl
        | cons a t ih =>
          intro h
          rcases h a (by simp) with rfl | rfl
          · exact Or.inl (by simp)
          · rcases ih (fun x hx => h x (by simp [hx])) with ht | ht <;> simp [ht]
      have h01 : ∀ x ∈ N.primeFactorsList.map (fun p => jacobiSym (-(D : ℤ)) p), x = 0 ∨ x = 1 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        rcases jacobiSym.trichotomy (-(D : ℤ)) p with h0 | h1 | hm1
        · exact Or.inl h0
        · exact Or.inr h1
        · exact (hall p hp hm1).elim
      rcases hall01 _ h01 with h0 | h1 <;> omega
    rcases hex_pf with ⟨p, hp_mem, hp_jac⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hp_ne_ℓ : p ≠ ℓ := by
      intro hpeq
      rw [hpeq] at hp_dvd
      have : ℓ ∣ r := by
        have h0 : N % ℓ = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
        have h1 : r % ℓ = 0 := by rw [← hN_mod_ℓ]; exact h0
        exact Nat.dvd_of_mod_eq_zero h1
      have hr0 : (r : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff r ℓ).mpr this
      rw [hr_cast] at hr0
      exact hr_nsq ⟨0, by simp [hr0]⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hp_dvd
      have h2N : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
      omega
    have hp_gtB : B < p := by
      by_contra hle
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp_ne_ℓ⟩
      have hpQ : p ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
      have hmod0 : N % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
      have hmod1 : N ≡ 1 [MOD p] := hN_mod_Q.of_dvd hpQ
      have : 1 % p = 0 := by rw [← hmod1]; exact hmod0
      have : p ∣ 1 := Nat.dvd_of_mod_eq_zero this
      exact hp.not_dvd_one this
    have : Fact p.Prime := ⟨hp⟩
    have hp_nsq : ¬ IsSquare (-(D : ZMod p)) := by
      have hcast : ((-(D : ℤ) : ℤ) : ZMod p) = -(D : ZMod p) := by push_cast; rfl
      rw [← hcast, ← legendreSym.eq_neg_one_iff p, jacobiSym.legendreSym.to_jacobiSym]
      exact hp_jac
    exact ⟨p, hp_gtB, hp, hp_ne2, hp_nsq⟩
  -- Step 3: shift automorphism & coefficient helpers
  have hshift_equiv : ∀ t : R, ∃ e : R[X] ≃+* R[X],
      (∀ g : R[X], e g = g.comp (X + C t)) ∧ (∀ g : R[X], e.symm g = g.comp (X - C t)) := by
    intro t
    refine ⟨{
      toFun := fun g => g.comp (X + C t)
      invFun := fun g => g.comp (X - C t)
      left_inv := fun g => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have : (X + C t).comp (X - C t) = X := by simp
        rw [this, Polynomial.comp_X]
      right_inv := fun g => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have : (X - C t).comp (X + C t) = X := by simp
        rw [this, Polynomial.comp_X]
      map_mul' := fun a b => by rw [Polynomial.mul_comp]
      map_add' := fun a b => by rw [Polynomial.add_comp]
    }, fun _ => rfl, fun _ => rfl⟩
  have hmonic_comp_shift : ∀ (g : R[X]) (t : R), g.Monic → (g.comp (X + C t)).Monic := by
    intro g t hg
    have hX : (X + C t : R[X]).Monic := Polynomial.monic_X_add_C t
    exact hg.comp hX (by simp)
  have hnatDeg_comp_shift : ∀ (g : R[X]) (t : R), (g.comp (X + C t)).natDegree = g.natDegree := by
    intro g t
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hX_add_C_pow_coeff : ∀ (n : ℕ) (t : R), 1 ≤ n →
      ((X + C t : R[X]) ^ n).coeff (n - 1) = (n : R) * t := by
    intro n t hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp
      | succ j =>
        have hj : 1 ≤ j + 1 := by omega
        simp only [Nat.add_sub_cancel]
        rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        have htop : ((X + C t : R[X]) ^ (j + 1)).coeff (j + 1) = 1 := by
          have hm1 : ((X + C t : R[X]) ^ (j + 1)).Monic := (Polynomial.monic_X_add_C t).pow _
          have hd1 : ((X + C t : R[X]) ^ (j + 1)).natDegree = j + 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have hlc := hm1.leadingCoeff
          rw [Polynomial.leadingCoeff, hd1] at hlc
          exact hlc
        have ihj := ih hj
        simp only [Nat.add_sub_cancel] at ihj
        rw [ihj, htop]
        push_cast
        ring
  have hsum_comp_coeff : ∀ (s : Finset ℕ) (F : ℕ → R[X]) (q : R[X]) (n : ℕ),
      ((∑ k ∈ s, F k).comp q).coeff n = ∑ k ∈ s, ((F k).comp q).coeff n := by
    intro s F q n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, Polynomial.coeff_add, ih]
  have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → R[X]) (n : ℕ),
      (∑ k ∈ s, F k).coeff n = ∑ k ∈ s, (F k).coeff n := by
    intro s F n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hcoeff_top_comp : ∀ (g : R[X]) (n : ℕ) (t : R), g.natDegree ≤ n →
      (g.comp (X + C t)).coeff n = g.coeff n := by
    intro g n t hgn
    have hsum : g = ∑ k ∈ Finset.range (n + 1), C (g.coeff k) * X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' (p := g) (n := n + 1) (by omega)
    conv_lhs => rw [hsum]
    rw [hsum_comp_coeff]
    rw [Finset.sum_eq_single n]
    · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have htop : ((X + C t : R[X]) ^ n).coeff n = 1 := by
        have hm1 : ((X + C t : R[X]) ^ n).Monic := (Polynomial.monic_X_add_C t).pow _
        have hd1 : ((X + C t : R[X]) ^ n).natDegree = n := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have hlc := hm1.leadingCoeff
        rw [Polynomial.leadingCoeff, hd1] at hlc
        exact hlc
      rw [htop, mul_one]
    · intro k hk hkne
      have hklt : k < n := by
        have := Finset.mem_range.mp hk
        omega
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hdeg1 : (C (g.coeff k) * (X + C t : R[X]) ^ k).natDegree ≤
          (C (g.coeff k)).natDegree + ((X + C t : R[X]) ^ k).natDegree :=
        Polynomial.natDegree_mul_le
      have hdeg2 : ((X + C t : R[X]) ^ k).natDegree = k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      rw [Polynomial.natDegree_C, zero_add, hdeg2] at hdeg1
      omega
    · intro hn_not
      exact (hn_not (Finset.mem_range.mpr (by omega))).elim
  have hcoeff_sub1_comp : ∀ (g : R[X]) (t : R), g.Monic → 1 ≤ g.natDegree →
      (g.comp (X + C t)).coeff (g.natDegree - 1) = g.coeff (g.natDegree - 1) + (g.natDegree : R) * t := by
    intro g t hg hg1
    have hsplit : g = g.eraseLead + X ^ g.natDegree := by
      have h := Polynomial.eraseLead_add_C_mul_X_pow g
      rw [hg.leadingCoeff, map_one, one_mul] at h
      exact h.symm
    have herase_deg : g.eraseLead.natDegree ≤ g.natDegree - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      by_cases hkg : k = g.natDegree
      · rw [hkg]; exact Polynomial.eraseLead_coeff_natDegree
      · rw [Polynomial.eraseLead_coeff_of_ne k hkg]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hstep : (g.comp (X + C t)).coeff (g.natDegree - 1) =
        ((g.eraseLead + X ^ g.natDegree).comp (X + C t)).coeff (g.natDegree - 1) :=
      congrArg (fun p : R[X] => (p.comp (X + C t)).coeff (g.natDegree - 1)) hsplit
    rw [hstep, Polynomial.add_comp, Polynomial.coeff_add, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hcoeff_top_comp g.eraseLead (g.natDegree - 1) t herase_deg]
    rw [hX_add_C_pow_coeff g.natDegree t hg1]
    have herase_c : g.eraseLead.coeff (g.natDegree - 1) = g.coeff (g.natDegree - 1) :=
      Polynomial.eraseLead_coeff_of_ne (g.natDegree - 1) (by omega)
    rw [herase_c]
  have hirr_linear : ∀ c : R, Irreducible (X + C c : R[X]) := by
    intro c
    have hm1 : (X + C c : R[X]).Monic := Polynomial.monic_X_add_C c
    have hd1 : (X + C c : R[X]).natDegree = 1 := Polynomial.natDegree_X_add_C c
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : (X + C c : R[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have hne0 : (X + C c : R[X]) ≠ 0 := hm1.ne_zero
      have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
      have hdeg : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd1]
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hm1.leadingCoeff]
      have hcases : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
      rcases hcases with ha_deg | hb_deg
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
        have hu : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
        have hlc_eq : a.leadingCoeff = a.coeff 0 := by
          rw [Polynomial.leadingCoeff, ha_deg]
        rw [← hlc_eq]
        exact hu.map Polynomial.C
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
        have hu : IsUnit b.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm]; exact hlc⟩
        have hlc_eq : b.leadingCoeff = b.coeff 0 := by
          rw [Polynomial.leadingCoeff, hb_deg]
        rw [← hlc_eq]
        exact hu.map Polynomial.C
  have hirr_shift : ∀ (g : R[X]) (t : R), Irreducible g → Irreducible (g.comp (X - C t)) := by
    intro g t hg
    rcases hshift_equiv t with ⟨e, _, he_symm⟩
    rw [← he_symm g]
    refine ⟨?_, ?_⟩
    · intro hu
      have : IsUnit (e (e.symm g)) := hu.map e.toRingHom
      rw [e.apply_symm_apply] at this
      exact hg.not_isUnit this
    · intro a b hab
      have hg_eq : g = e a * e b := by
        calc g = e (e.symm g) := (e.apply_symm_apply g).symm
          _ = e (a * b) := by rw [hab]
          _ = e a * e b := e.map_mul a b
      rcases hg.isUnit_or_isUnit hg_eq with hua | hub
      · left
        have := hua.map e.symm.toRingHom
        simpa using this
      · right
        have := hub.map e.symm.toRingHom
        simpa using this
  -- Step 4: Main construction using two inert odd primes p < q both > f.natDegree
  let d := f.natDegree
  rcases hexists_inert (max d 2) with ⟨p, hp_gt, hp, hp2, hp_nsq⟩
  rcases hexists_inert p with ⟨q, hq_gt, hq, hq2, hq_nsq⟩
  let P := Ideal.span ({(p : R)} : Set R)
  let Q := Ideal.span ({(q : R)} : Set R)
  have hP_prime : P.IsPrime := hprime_ideal p hp hp2 hp_nsq
  have hQ_prime : Q.IsPrime := hprime_ideal q hq hq2 hq_nsq
  have hcop_dp : Nat.Coprime d p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have : p ≤ d := Nat.le_of_dvd (by omega) hdvd
    omega
  have hbez_dp : ∃ u_d : ℤ, (p : ℤ) ∣ ((d : ℤ) * u_d - 1) := by
    have h := Nat.gcd_eq_gcd_ab d p
    rw [hcop_dp.gcd_eq_one] at h
    push_cast at h
    refine ⟨Nat.gcdA d p, ⟨-Nat.gcdB d p, ?_⟩⟩
    linarith
  rcases hbez_dp with ⟨u_d, ⟨k_d, hk_d⟩⟩
  let t : R := (u_d : R) * (1 - f.coeff (d - 1))
  let f1 : R[X] := f.comp (X + C t)
  have hf1_monic : f1.Monic := hmonic_comp_shift f t hf
  have hf1_deg : f1.natDegree = d := hnatDeg_comp_shift f t
  have hf1_sub1 : f1.coeff (d - 1) - 1 ∈ P := by
    have hc : f1.coeff (d - 1) = f.coeff (d - 1) + (d : R) * t :=
      hcoeff_sub1_comp f t hf (by omega)
    rw [hc]
    have heq : f.coeff (d - 1) + (d : R) * t - 1 = (p : R) * ((k_d : R) * (1 - f.coeff (d - 1))) := by
      have hcast : ((d : R) * (u_d : R) - 1) = (p : R) * (k_d : R) := by
        have h1 : (((d : ℤ) * u_d - 1 : ℤ) : R) = (((p : ℤ) * k_d : ℤ) : R) := by rw [hk_d]
        simpa [R] using h1
      calc f.coeff (d - 1) + (d : R) * ((u_d : R) * (1 - f.coeff (d - 1))) - 1
          = ((d : R) * (u_d : R) - 1) * (1 - f.coeff (d - 1)) := by ring
        _ = (p : R) * ((k_d : R) * (1 - f.coeff (d - 1))) := by rw [hcast]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ P (Ideal.subset_span rfl)
  by_cases hd2 : d = 2
  · let h1 : R[X] := X + C (f1.coeff 0 - (p : R))
    let g1 : R[X] := f1 - h1
    have hh1_monic : h1.Monic := Polynomial.monic_X_add_C _
    have hh1_deg : h1.natDegree = 1 := Polynomial.natDegree_X_add_C _
    have hh1_irr : Irreducible h1 := hirr_linear _
    have hg1_deg : g1.natDegree = 2 := by
      have hlt : h1.natDegree < f1.natDegree := by omega
      have : (f1 + (-h1)).natDegree = f1.natDegree := by
        apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
        rw [Polynomial.natDegree_neg]
        exact hlt
      simpa [g1, sub_eq_add_neg, hf1_deg, hd2] using this
    have hg1_monic : g1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hg1_deg]
      have hf1_c2 : f1.coeff 2 = 1 := by
        have := hf1_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, hf1_deg, hd2] at this
        exact this
      have hh1_c2 : h1.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [g1, hf1_c2, hh1_c2]
    have hg1_irr : Irreducible g1 := by
      apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
      · rw [hg1_monic.leadingCoeff]
        intro h1P
        have htop : P = ⊤ := Ideal.eq_top_of_isUnit_mem P h1P isUnit_one
        exact hP_prime.ne_top htop
      · intro n hn
        rw [Polynomial.degree_eq_natDegree hg1_monic.ne_zero, hg1_deg] at hn
        have hn_lt : n < 2 := by exact_mod_cast hn
        have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl
        · have hc0 : g1.coeff 0 = (p : R) := by simp [g1, h1]
          rw [hc0]
          exact Ideal.subset_span rfl
        · have hc1 : g1.coeff 1 = f1.coeff 1 - 1 := by simp [g1, h1]
          rw [hc1]
          simpa [hd2] using hf1_sub1
      · rw [Polynomial.degree_eq_natDegree hg1_monic.ne_zero, hg1_deg]
        exact_mod_cast (by omega : 0 < 2)
      · have hc0 : g1.coeff 0 = (p : R) := by simp [g1, h1]
        rw [hc0, hspan_sq_mem]
        rintro ⟨hre, _⟩
        have hp_re : ((p : R)).re = (p : ℤ) := by simp [R]
        rw [hp_re] at hre
        have hnat : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa [sq] using hre)
        have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat
        have hp2_ge : 2 ≤ p := hp.two_le
        nlinarith
      · exact hg1_monic.isPrimitive
    refine ⟨g1.comp (X - C t), h1.comp (X - C t), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg, map_neg] using hmonic_comp_shift g1 (-t) hg1_monic
    · simpa [sub_eq_add_neg, map_neg] using hmonic_comp_shift h1 (-t) hh1_monic
    · exact hirr_shift g1 t hg1_irr
    · exact hirr_shift h1 t hh1_irr
    · rw [← Polynomial.add_comp]
      have hsum : g1 + h1 = f1 := sub_add_cancel f1 h1
      rw [hsum]
      rcases hshift_equiv t with ⟨e, he, he_symm⟩
      dsimp only [f1]
      rw [← he f, ← he_symm (e f), e.symm_apply_apply]
  · have hd_ge3 : 3 ≤ d := by omega
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    have hbez_pq : ∃ u v : ℤ, u * (p : ℤ) + v * (q : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab p q
      rw [hcop_pq.gcd_eq_one] at h
      push_cast at h
      refine ⟨Nat.gcdA p q, Nat.gcdB p q, ?_⟩
      linarith
    rcases hbez_pq with ⟨u, v, huv⟩
    let c0 : R := ((v * (q : ℤ)) : R) * f1.coeff 0
    have hex_s : ∃ s : ℤ,
        ¬ (((q : ℤ) ^ 2) ∣ (c0.re + s * ((p : ℤ) * (q : ℤ)))) ∧
        ¬ (((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - s * ((p : ℤ) * (q : ℤ)))) := by
      have hbad_q : ∀ s1 s2 : ℤ, s1 ≠ s2 → -2 ≤ s1 - s2 → s1 - s2 ≤ 2 →
          (((q : ℤ) ^ 2) ∣ (c0.re + s1 * ((p : ℤ) * (q : ℤ)))) →
          (((q : ℤ) ^ 2) ∣ (c0.re + s2 * ((p : ℤ) * (q : ℤ)))) → False := by
        intro s1 s2 hne hlo hhi h1 h2
        have hdiff : ((q : ℤ) ^ 2) ∣ (s1 - s2) * ((p : ℤ) * (q : ℤ)) := by
          have := dvd_sub h1 h2
          convert this using 1
          ring
        rcases hdiff with ⟨w, hw⟩
        have hq_dvd : (q : ℤ) ∣ (s1 - s2) * (p : ℤ) := by
          refine ⟨w, ?_⟩
          have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
          nlinarith
        have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        rcases hq_prime.dvd_or_dvd hq_dvd with hs | hqp
        · have habs : q ∣ (s1 - s2).natAbs := Int.natCast_dvd.mp hs
          have hpos : 0 < (s1 - s2).natAbs := by omega
          have hle2 : (s1 - s2).natAbs ≤ 2 := by omega
          have hq_le : q ≤ (s1 - s2).natAbs := Nat.le_of_dvd hpos habs
          omega
        · have : q ∣ p := Int.natCast_dvd_natCast.mp hqp
          have : q ≤ p := Nat.le_of_dvd hp.pos this
          omega
      have hbad_p : ∀ s1 s2 : ℤ, s1 ≠ s2 → -2 ≤ s2 - s1 → s2 - s1 ≤ 2 →
          (((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - s1 * ((p : ℤ) * (q : ℤ)))) →
          (((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - s2 * ((p : ℤ) * (q : ℤ)))) → False := by
        intro s1 s2 hne hlo hhi h1 h2
        have hdiff : ((p : ℤ) ^ 2) ∣ (s2 - s1) * ((p : ℤ) * (q : ℤ)) := by
          have := dvd_sub h1 h2
          convert this using 1
          ring
        rcases hdiff with ⟨w, hw⟩
        have hp_dvd : (p : ℤ) ∣ (s2 - s1) * (q : ℤ) := by
          refine ⟨w, ?_⟩
          have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
          nlinarith
        have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_prime.dvd_or_dvd hp_dvd with hs | hpq
        · have habs : p ∣ (s2 - s1).natAbs := Int.natCast_dvd.mp hs
          have hpos : 0 < (s2 - s1).natAbs := by omega
          have hle2 : (s2 - s1).natAbs ≤ 2 := by omega
          have hp_le : p ≤ (s2 - s1).natAbs := Nat.le_of_dvd hpos habs
          omega
        · have : p ∣ q := Int.natCast_dvd_natCast.mp hpq
          rcases (Nat.dvd_prime hq).mp this with h1' | h2'
          · exact hp.ne_one h1'
          · omega
      by_cases h0q : ((q : ℤ) ^ 2) ∣ (c0.re + 0 * ((p : ℤ) * (q : ℤ)))
      · have h1q : ¬ (((q : ℤ) ^ 2) ∣ (c0.re + 1 * ((p : ℤ) * (q : ℤ)))) :=
          fun h => hbad_q 0 1 (by omega) (by omega) (by omega) h0q h
        have h2q : ¬ (((q : ℤ) ^ 2) ∣ (c0.re + 2 * ((p : ℤ) * (q : ℤ)))) :=
          fun h => hbad_q 0 2 (by omega) (by omega) (by omega) h0q h
        by_cases h1p : ((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - 1 * ((p : ℤ) * (q : ℤ)))
        · exact ⟨2, h2q, fun h => hbad_p 1 2 (by omega) (by omega) (by omega) h1p h⟩
        · exact ⟨1, h1q, h1p⟩
      · by_cases h0p : ((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - 0 * ((p : ℤ) * (q : ℤ)))
        · have h1p : ¬ (((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - 1 * ((p : ℤ) * (q : ℤ)))) :=
            fun h => hbad_p 0 1 (by omega) (by omega) (by omega) h0p h
          have h2p : ¬ (((p : ℤ) ^ 2) ∣ ((f1.coeff 0 - c0).re - 2 * ((p : ℤ) * (q : ℤ)))) :=
            fun h => hbad_p 0 2 (by omega) (by omega) (by omega) h0p h
          by_cases h1q : ((q : ℤ) ^ 2) ∣ (c0.re + 1 * ((p : ℤ) * (q : ℤ)))
          · exact ⟨2, fun h => hbad_q 1 2 (by omega) (by omega) (by omega) h1q h, h2p⟩
          · exact ⟨1, h1q, h1p⟩
        · exact ⟨0, h0q, h0p⟩
    rcases hex_s with ⟨s, hs_q, hs_p⟩
    let b0 : R := c0 + ((s * ((p : ℤ) * (q : ℤ))) : R)
    let h1 : R[X] := X ^ (d - 1) + (∑ k ∈ Finset.Ico 1 (d - 1), C (((v * (q : ℤ)) : R) * f1.coeff k) * X ^ k) + C b0
    let g1 : R[X] := f1 - h1
    have hcoeff_h1 : ∀ n : ℕ, h1.coeff n =
        if n = d - 1 then 1
        else if 1 ≤ n ∧ n < d - 1 then ((v * (q : ℤ)) : R) * f1.coeff n
        else if n = 0 then b0
        else 0 := by
      intro n
      simp only [h1, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, hsum_coeff]
      have hsum_n : (∑ k ∈ Finset.Ico 1 (d - 1), (C (((v * (q : ℤ)) : R) * f1.coeff k) * X ^ k).coeff n) =
          if 1 ≤ n ∧ n < d - 1 then ((v * (q : ℤ)) : R) * f1.coeff n else 0 := by
        by_cases hn : n ∈ Finset.Ico 1 (d - 1)
        · rw [Finset.sum_eq_single n]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, if_pos (Finset.mem_Ico.mp hn)]
          · intro k _ hkn
            rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
          · intro h; exact (h hn).elim
        · rw [Finset.sum_eq_zero]
          · rw [if_neg (by simpa [Finset.mem_Ico] using hn)]
          · intro k hk
            have hkn : k ≠ n := fun h => hn (h ▸ hk)
            rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
      rw [hsum_n]
      split_ifs <;> first | omega | simp
    have hh1_deg_le : h1.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hcoeff_h1]
      split_ifs <;> first | omega | rfl
    have hh1_coeff_top : h1.coeff (d - 1) = 1 := by
      rw [hcoeff_h1]; simp
    have hh1_deg : h1.natDegree = d - 1 := by
      apply le_antisymm hh1_deg_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hh1_coeff_top]; exact one_ne_zero
    have hh1_monic : h1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hh1_deg, hh1_coeff_top]
    have hg1_deg : g1.natDegree = d := by
      have hlt : h1.natDegree < f1.natDegree := by omega
      have : (f1 + (-h1)).natDegree = f1.natDegree := by
        apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
        rw [Polynomial.natDegree_neg]
        exact hlt
      simpa [g1, sub_eq_add_neg, hf1_deg] using this
    have hg1_monic : g1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hg1_deg]
      have hf1_top : f1.coeff d = 1 := by
        have := hf1_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, hf1_deg] at this
        exact this
      have hh1_top : h1.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [g1, hf1_top, hh1_top]
    have huvR : (u : R) * (p : R) + (v : R) * (q : R) = 1 := by
      have h1 : (((u * (p : ℤ) + v * (q : ℤ)) : ℤ) : R) = (1 : R) := by rw [huv]; simp
      simpa [R] using h1
    have h1mvq : (1 : R) - (v : R) * (q : R) = (u : R) * (p : R) := by
      calc (1 : R) - (v : R) * (q : R) = ((u : R) * (p : R) + (v : R) * (q : R)) - (v : R) * (q : R) := by rw [huvR]
        _ = (u : R) * (p : R) := by ring
    have hh1_irr : Irreducible h1 := by
      apply Polynomial.irreducible_of_eisenstein_criterion hQ_prime
      · rw [hh1_monic.leadingCoeff]
        intro h1Q
        exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
      · intro n hn
        rw [Polynomial.degree_eq_natDegree hh1_monic.ne_zero, hh1_deg] at hn
        have hn_lt : n < d - 1 := by exact_mod_cast hn
        rw [hcoeff_h1]
        have hne : n ≠ d - 1 := by omega
        rw [if_neg hne]
        by_cases h0 : n = 0
        · subst h0
          rw [if_neg (by omega), if_pos rfl]
          have hb0 : b0 = (q : R) * ((v : R) * f1.coeff 0 + (s : R) * (p : R)) := by
            simp only [b0, c0]
            push_cast
            ring
          rw [hb0]
          exact Ideal.mul_mem_right _ Q (Ideal.subset_span rfl)
        · rw [if_pos (by omega)]
          have hmem : ((v * (q : ℤ)) : R) * f1.coeff n = (q : R) * ((v : R) * f1.coeff n) := by
            push_cast; ring
          rw [hmem]
          exact Ideal.mul_mem_right _ Q (Ideal.subset_span rfl)
      · rw [Polynomial.degree_eq_natDegree hh1_monic.ne_zero, hh1_deg]
        exact_mod_cast (by omega : 0 < d - 1)
      · rw [hcoeff_h1, if_neg (by omega), if_neg (by omega), if_pos rfl, hspan_sq_mem]
        rintro ⟨hre, _⟩
        have hb0_re : b0.re = c0.re + s * ((p : ℤ) * (q : ℤ)) := by
          simp [b0, R]
        rw [hb0_re] at hre
        exact hs_q hre
      · exact hh1_monic.isPrimitive
    have hg1_irr : Irreducible g1 := by
      apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
      · rw [hg1_monic.leadingCoeff]
        intro h1P
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
      · intro n hn
        rw [Polynomial.degree_eq_natDegree hg1_monic.ne_zero, hg1_deg] at hn
        have hn_lt : n < d := by exact_mod_cast hn
        simp only [g1, Polynomial.coeff_sub]
        rw [hcoeff_h1]
        by_cases htop : n = d - 1
        · subst htop
          rw [if_pos rfl]
          exact hf1_sub1
        · rw [if_neg htop]
          by_cases h0 : n = 0
          · subst h0
            rw [if_neg (by omega), if_pos rfl]
            have hsub0 : f1.coeff 0 - b0 = (p : R) * ((u : R) * f1.coeff 0 - (s : R) * (q : R)) := by
              calc f1.coeff 0 - b0
                  = ((1 : R) - (v : R) * (q : R)) * f1.coeff 0 - (s : R) * (p : R) * (q : R) := by
                    simp only [b0, c0]; push_cast; ring
                _ = ((u : R) * (p : R)) * f1.coeff 0 - (s : R) * (p : R) * (q : R) := by rw [h1mvq]
                _ = (p : R) * ((u : R) * f1.coeff 0 - (s : R) * (q : R)) := by ring
            rw [hsub0]
            exact Ideal.mul_mem_right _ P (Ideal.subset_span rfl)
          · rw [if_pos (by omega)]
            have hsubk : f1.coeff n - ((v * (q : ℤ)) : R) * f1.coeff n = (p : R) * ((u : R) * f1.coeff n) := by
              calc f1.coeff n - ((v * (q : ℤ)) : R) * f1.coeff n
                  = ((1 : R) - (v : R) * (q : R)) * f1.coeff n := by push_cast; ring
                _ = ((u : R) * (p : R)) * f1.coeff n := by rw [h1mvq]
                _ = (p : R) * ((u : R) * f1.coeff n) := by ring
            rw [hsubk]
            exact Ideal.mul_mem_right _ P (Ideal.subset_span rfl)
      · rw [Polynomial.degree_eq_natDegree hg1_monic.ne_zero, hg1_deg]
        exact_mod_cast (by omega : 0 < d)
      · simp only [g1, Polynomial.coeff_sub]
        rw [hcoeff_h1, if_neg (by omega), if_neg (by omega), if_pos rfl, hspan_sq_mem]
        rintro ⟨hre, _⟩
        have hsub_re : (f1.coeff 0 - b0).re = (f1.coeff 0 - c0).re - s * ((p : ℤ) * (q : ℤ)) := by
          simp [b0, R]
          ring
        rw [hsub_re] at hre
        exact hs_p hre
      · exact hg1_monic.isPrimitive
    refine ⟨g1.comp (X - C t), h1.comp (X - C t), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg, map_neg] using hmonic_comp_shift g1 (-t) hg1_monic
    · simpa [sub_eq_add_neg, map_neg] using hmonic_comp_shift h1 (-t) hh1_monic
    · exact hirr_shift g1 t hg1_irr
    · exact hirr_shift h1 t hh1_irr
    · rw [← Polynomial.add_comp]
      have hsum : g1 + h1 = f1 := sub_add_cancel f1 h1
      rw [hsum]
      rcases hshift_equiv t with ⟨e, he, he_symm⟩
      dsimp only [f1]
      rw [← he f, ← he_symm (e f), e.symm_apply_apply]
