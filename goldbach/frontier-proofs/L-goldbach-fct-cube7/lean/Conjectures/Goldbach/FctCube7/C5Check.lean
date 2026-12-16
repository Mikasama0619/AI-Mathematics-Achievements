import Conjectures.Goldbach.FctCube7.C5Trial

/- Exact finite ideal coverage for the degree eight field in
Poonen, Schaefer and Stoll, section 11. Reduction of the octic at
ramified primes is allowed. In a quotient of cardinality p^k the
generator satisfies X^(p^k)-X=0. The certificate checks that a product
of candidate generators equals a multiple of this expression, not
merely that the displayed candidates give some roots. -/

namespace FctCubeSeven.C5.Octic

open NumberField Row

abbrev RootCode := ℤ × ℕ × ℕ
abbrev Block := ℕ × List RootCode × List ℕ

def first (r : RootCode) : Row :=
  transform (centered r.2.1 r.2.2)

def second (r : RootCode) : Row :=
  transform (centered r.2.1 (r.2.2 / r.2.1^8))

def checkCode (p : ℕ) (r : RootCode) : Bool :=
  valid p r.1 (first r) (second r)

def bases (p k : ℕ) : List RootCode → Row
  | [] => scalar 1
  | r :: rs =>
    if price r.1 ∣ k then rem (prod (scaled (first r)) (bases p k rs)) p
    else bases p k rs

def residue (p k : ℕ) (rs : List RootCode) (w : ℕ) : Bool :=
  exactEq (rem (prod (sub (powering p 13 (p^k)) point) (digits p w)) p) (bases p k rs)

def allDegrees (p : ℕ) (rs : List RootCode) : ℕ → List ℕ → Bool
  | k, [] => decide (7779 ≤ p^k)
  | k, w :: ws => residue p k rs w && allDegrees p rs (k+1) ws

def viaFactor (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83].any
    (fun d => decide (1 < d ∧ d < n ∧ d ∣ n))

private theorem not_prime_of_factor {n : ℕ} (h : viaFactor n = true) : ¬ n.Prime := by
  unfold viaFactor at h
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  have h' : 1 < d ∧ d < n ∧ d ∣ n := of_decide_eq_true hd
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h'.2.2 with h1|h1 <;> omega

def skip (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => viaFactor (a+n) && skip a n

def pass (b : ℕ) : ℕ → List Block → Bool
  | a, [] => skip a (b-a)
  | a, (p,rs,ws) :: rest =>
    skip a (p-a) && rs.all (checkCode p) && allDegrees p rs 1 ws &&
      pass b (p+1) rest

def Covered (a b : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → a ≤ p → p < b →
    ∃ rs : List RootCode, rs.all (checkCode p) = true ∧ ∀ n : ℕ, 0 < n → p^n < 7779 →
      ∃ w : ℕ, residue p n rs w = true

private theorem skip_ok (p : ℕ) (hp : p.Prime) (a n : ℕ) (ha : a ≤ p)
    (h : skip a n = true) : a+n ≤ p := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [skip, Bool.and_eq_true] at h
    have hn := ih h.2
    have hh : a+n ≠ p := fun e => not_prime_of_factor h.1 (e.symm ▸ hp)
    omega

private theorem degrees_ok (p n : ℕ) (hp : p.Prime) (hn : p^n < 7779)
    (rs : List RootCode) (k : ℕ) (hk : k ≤ n)
    (ws : List ℕ) (h : allDegrees p rs k ws = true) :
    ∃ w : ℕ, residue p n rs w = true := by
  induction ws generalizing k with
  | nil =>
    rw [allDegrees,decide_eq_true_eq] at h
    exact False.elim (hn.not_ge (h.trans (Nat.pow_le_pow_right hp.pos hk)))
  | cons w ws ih =>
    rw [allDegrees,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hk with rfl|hlt
    · exact ⟨w,h.1⟩
    exact ih _ hlt h.2

theorem coverage (a b : ℕ) (blocks : List Block) (h : pass b a blocks = true) : Covered a b := by
  induction blocks generalizing a with
  | nil =>
    intro p hp ha hb
    rw [pass] at h
    have := skip_ok p hp a (b-a) ha h
    omega
  | cons r rest ih =>
    obtain ⟨q,rs,ws⟩ := r
    rw [pass,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    intro p hp ha hb
    have hq : q ≤ p := by
      have := skip_ok p hp a (q-a) ha h.1.1.1
      omega
    rcases eq_or_lt_of_le hq with rfl|hlt
    · exact ⟨rs,h.1.1.2,fun n hn hpn => degrees_ok _ n hp hpn rs 1 hn ws h.1.2⟩
    exact ih (q+1) h.2 p hp hlt hb

theorem Covered.join {a b c : ℕ} (h : Covered a b) (h' : Covered b c) : Covered a c := by
  intro p hp ha hc
  rcases lt_or_ge p b with hb|hb
  · exact h p hp ha hb
  exact h' p hp hb hc

variable {K : Type} [Field K] [NumberField K]

private theorem principal_of_zero (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8)
    (J : Ideal (𝓞 K)) (p n : ℕ) (hpr : p.Prime) (hb : p < 7779)
    (hJ : J.absNorm = p^n) (hn : 0 < n)
    [IsDomain (𝓞 K ⧸ J)] [CharP (𝓞 K ⧸ J) p]
    (rs : List RootCode) (hcheck : rs.all (checkCode p) = true)
    (hzero : value ((Ideal.Quotient.mk J) θ) (bases p n rs) = 0) :
    Submodule.IsPrincipal J := by
  let e := Ideal.Quotient.mk J
  have hroot := hθ.map e
  induction rs with
  | nil =>
    rw [bases,value_scalar,Int.cast_one] at hzero
    exact absurd hzero one_ne_zero
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hcheck
    rw [bases] at hzero
    split at hzero
    · rename_i hprice
      rw [value_rem,value_prod hroot,mul_eq_zero] at hzero
      rcases hzero with hzero|hzero
      · apply Row.principal θ hθ P hp hd J p n hpr hb r.1 (first r) (second r)
          (Nat.le_of_dvd hn hprice) hJ hcheck.1
        · apply Ideal.Quotient.eq_zero_iff_mem.mp
          rw [map_natCast]
          exact CharP.cast_eq_zero _ p
        · apply Ideal.Quotient.eq_zero_iff_mem.mp
          rw [value_map]
          exact hzero
      exact ih hcheck.2 hzero
    exact ih hcheck.2 hzero

set_option maxHeartbeats 1300000 in
theorem small_prime (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) (hproof : Covered 2 7779)
    (J : Ideal (𝓞 K)) (hne : J ≠ ⊥) (hJ : J.IsPrime)
    (hb : Ideal.absNorm J < 7779) : Submodule.IsPrincipal J := by
  classical
  have hmax : J.IsMaximal := hJ.isMaximal hne
  let _ := Ideal.Quotient.field J
  have hfin := Ring.HasFiniteQuotients.finiteQuotient hne
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let g := Ideal.Quotient.mk J
  obtain ⟨p, hc, n, hpr, hq⟩ := FiniteField.card' (𝓞 K ⧸ J)
  have hN : J.absNorm = p ^ (n:ℕ) := by
    rwa [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  rw [hN] at hb
  have hb' : p < 7779 := lt_of_le_of_lt (Nat.le_self_pow n.pos.ne' p) hb
  obtain ⟨rs, hh, hall⟩ := hproof p hpr hpr.two_le hb'
  obtain ⟨w, hw⟩ := hall n n.pos hb
  refine principal_of_zero θ hθ P hp hd J p n hpr hb' hN n.pos rs hh ?_
  unfold residue at hw
  have h := congrArg (value (g θ)) (matched hw)
  rw [value_rem,value_prod (hθ.map g),value_sub,value_point,
    value_powering p (hθ.map g) 13 _ (by omega),← hq, FiniteField.pow_card,sub_self,
    zero_mul] at h
  exact h.symm

theorem pid_of_cover (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) (hproof : Covered 2 7779) :
    IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hJ hb
  have hb' : Ideal.absNorm (I : Ideal (𝓞 K)) < 7779 := by
    exact_mod_cast lt_of_le_of_lt hb (minkowski_lt θ hθ P hp hd)
  exact small_prime θ hθ P hp hd hproof _ (nonZeroDivisors.coe_ne_zero I) hJ hb'

end FctCubeSeven.C5.Octic
