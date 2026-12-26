import Mathlib

/- Quadratic order separation. d is positive. These are orders, not necessarily maximal.
The finite bound counts elements, not representations. -/
namespace QuadraticGap
open Zsqrtd
abbrev R (d : ℕ) := Zsqrtd (-(d : ℤ))
variable {d : ℕ}

def gap (d : ℕ) : Set (R d) := {z |
  (∃ u v, Irreducible u ∧ Irreducible v ∧ u + v = z) ∧
  ¬ ∃ u v, Prime u ∧ Prime v ∧ u + v = z}

lemma nn (x : R d) : 0 ≤ x.norm := norm_nonneg (by omega) x
lemma form (x : R d) : x.norm = x.re^2 + d * x.im^2 := by
  rw [norm_def]; ring

lemma cancel (hd : 0 < d) {x y z : R d} (hx : x ≠ 0)
    (h : x*y = x*z) : y = z := by
  have h0 : (x*(y-z)).norm = 0 := by rw [mul_sub,h,sub_self,norm_zero]
  rw [norm_mul,mul_eq_zero,norm_eq_zero_iff (by omega : -(d:ℤ) < 0),
    norm_eq_zero_iff (by omega : -(d:ℤ) < 0)] at h0
  exact sub_eq_zero.mp (h0.resolve_left hx)

lemma prod {x y : R d} {p : ℕ} (hp : p.Prime)
    (h : x.norm * y.norm = (p:ℤ)*p) (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) :
    x.norm = p ∨ y.norm = p := by
  have e : x.norm.natAbs * y.norm.natAbs = p*p := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  have aux (a b : ℕ) (hab : a*b = p*p) (hb : b ≠ 1) (ha : p ∣ a) : b = p := by
    obtain ⟨k,rfl⟩ := ha
    rw [mul_assoc] at hab
    have hkb : k * b = p := Nat.eq_of_mul_eq_mul_left hp.pos hab
    exact ((Nat.dvd_prime hp).mp ⟨k, hkb.symm.trans (mul_comm k b)⟩).resolve_left hb
  rw [← norm_eq_one_iff] at hx hy
  have nx := nn x
  have ny := nn y
  rcases hp.dvd_mul.mp (show p ∣ x.norm.natAbs * y.norm.natAbs by rw [e]; simp) with a|a
  · have := aux _ _ e hy a
    omega
  · have := aux _ _ ((mul_comm _ _).trans e) hx a
    omega

lemma atom (p : ℕ) (hp : p.Prime) (h : ∀ x : R d, x.norm ≠ p) :
    Irreducible (p : R d) := by
  constructor
  · rw [← norm_eq_one_iff' (by omega : -(d:ℤ) ≤ 0), norm_natCast]
    have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  · intro x y e
    by_contra! bad
    have a := congrArg Zsqrtd.norm e
    rw [norm_natCast,norm_mul] at a
    exact (prod hp a.symm bad.1 bad.2).elim (h x) (h y)

lemma two (hd : 3 ≤ d) : Irreducible (2 : R d) := by
  suffices Irreducible ((2:ℕ) : R d) by simpa using this
  apply atom 2 Nat.prime_two
  intro x hx
  rw [form] at hx
  norm_num at hx
  have h3 : (3:ℤ) ≤ d := by omega
  by_cases h : x.im = 0
  · rw [h] at hx
    rcases le_or_gt x.re (-2) with h1|h1
    · nlinarith
    rcases le_or_gt x.re 1 with h2|h2
    · nlinarith [show -1 ≤ x.re by omega]
    · nlinarith [show 2 ≤ x.re by omega]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ x.im^2 by
      rcases lt_or_gt_of_ne h with h'|h' <;> nlinarith) (show (0:ℤ) ≤ d by omega)]

lemma notPrimeTwo : ¬ Prime (2 : R d) := by
  intro hp
  let t : R d := ⟨d,1⟩
  have no : ¬ (2 : R d) ∣ t := by
    rintro ⟨w,h⟩
    have e := congrArg Zsqrtd.im h
    simp [t] at e
    omega
  have h : (2 : R d) ∣ t*t := by
    have h2 : (2:ℤ) ∣ (d:ℤ)*d-d := by
      have e := Int.emod_nonneg (d:ℤ) (by decide : (2:ℤ) ≠ 0)
      have f := Int.emod_lt_of_pos (d:ℤ) (by decide : (0:ℤ) < 2)
      rcases (show (d:ℤ)%2 = 0 ∨ (d:ℤ)%2 = 1 by omega) with a|a
      · exact dvd_sub (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero a) _)
          (Int.dvd_of_emod_eq_zero a)
      · rw [show (d:ℤ)*d-d = d*((d:ℤ)-1) by ring]
        exact dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ (d:ℤ)-1) _
    obtain ⟨k,hk⟩ := h2
    refine ⟨⟨k,d⟩, ?_⟩
    ext <;> simp [t] <;> nlinarith
  exact (hp.dvd_or_dvd h).elim no no

lemma primeOdd (hd : 3 ≤ d) {x : R d} (hp : Prime x) : x.norm % 2 = 1 := by
  letI : NoZeroDivisors (R d) := ⟨by
    intro a b h
    have e := congrArg Zsqrtd.norm h
    rwa [norm_mul,norm_zero,mul_eq_zero,norm_eq_zero_iff (by omega : -(d:ℤ) < 0),
      norm_eq_zero_iff (by omega : -(d:ℤ) < 0)] at e⟩
  letI : IsDomain (R d) := NoZeroDivisors.to_isDomain _
  have h : ¬ (2:ℤ) ∣ x.norm := by
    rintro ⟨m,hm⟩
    have e : x * star x = 2 * (m : R d) := by
      rw [← norm_eq_mul_conj,hm]; push_cast <;> rfl
    rcases hp.dvd_or_dvd (show x ∣ 2 * (m:R d) from ⟨_, e.symm⟩) with a|a
    · obtain ⟨b,hb⟩ := a
      have hu := ((two hd).isUnit_or_isUnit hb).resolve_left hp.not_unit
      apply notPrimeTwo (d:=d)
      rw [hb]
      exact (associated_mul_unit_left _ _ hu).prime_iff.mpr hp
    · obtain ⟨b,hb⟩ := a
      rw [hb,mul_left_comm (2 : R d)] at e
      have he := cancel (by omega) hp.ne_zero e
      have h' : x = 2 * star b := by
        simpa [mul_comm] using congrArg star he
      have hu := (hp.irreducible.isUnit_or_isUnit h').resolve_left (two hd).not_isUnit
      exact notPrimeTwo (d:=d) ((associated_mul_unit_left (2:R d) (star b) hu).prime_iff.mp
        (by rw [← h']; exact hp))
  omega

lemma parity (x y : R d) : (x+y).norm % 2 = (x.norm + y.norm) % 2 := by
  have h : (x+y).norm = x.norm + y.norm + 2*(x.re*y.re + d*x.im*y.im) := by
    simp only [form,re_add,im_add]; ring
  rw [h]; omega

lemma witness (hd : 3 ≤ d) {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ∃ x : R d, 2+x ∈ gap d ∧ (x.norm = p ∨ x.norm = (p:ℤ)*p) := by
  have h : ∃ x : R d, Irreducible x ∧ (x.norm = p ∨ x.norm = (p:ℤ)*p) := by
    by_cases he : ∃ x : R d, x.norm = p
    · obtain ⟨x,hx⟩ := he
      refine ⟨x,⟨?_,?_⟩,Or.inl hx⟩
      · rw [← norm_eq_one_iff' (by omega : -(d:ℤ) ≤ 0),hx]
        have := hp.two_le
        omega
      · intro a b hab
        rw [hab,norm_mul] at hx
        have e : a.norm.natAbs * b.norm.natAbs = p := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs hx
        rw [← norm_eq_one_iff,← norm_eq_one_iff]
        rcases (Nat.dvd_prime hp).mp (show a.norm.natAbs ∣ p from ⟨_,e.symm⟩) with u|u
        · exact Or.inl u
        · rw [u] at e
          exact Or.inr (Nat.eq_of_mul_eq_mul_left hp.pos (e.trans (mul_one p).symm))
    · push Not at he
      exact ⟨p,atom p hp he,Or.inr (norm_natCast _)⟩
  obtain ⟨x,hx,hN⟩ := h
  refine ⟨x,⟨⟨2,x,two hd,hx,rfl⟩,?_⟩,hN⟩
  rintro ⟨a,b,ha,hb,e⟩
  have h2 : (2:R d).norm = 4 := by norm_num [form]
  have ho : (p:ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hne
    omega
  have hn : x.norm % 2 = 1 := by
    rcases hN with t|t
    · rw [t]; exact ho
    · rw [t,Int.mul_emod,ho]; decide
  have eq := congrArg (fun z : R d => z.norm % 2) e
  change (a+b).norm % 2 = (2+x).norm % 2 at eq
  rw [parity,parity,h2] at eq
  have ha1 := primeOdd hd ha
  have := primeOdd hd hb
  omega

lemma uniqueIndex {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {m : ℤ}
    (a : m = p ∨ m = (p:ℤ)*p) (b : m = q ∨ m = (q:ℤ)*q) : p = q := by
  have h : p ∣ q*q := by
    have e : (p:ℤ) ∣ (q:ℤ)*q := by
      have v : (p:ℤ) ∣ m := by rcases a with rfl|rfl <;> simp
      rcases b with b|b
      · rw [b] at v; exact dvd_mul_of_dvd_left v _
      · rwa [← b]
    exact_mod_cast e
  exact ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp h).elim id id)).resolve_left hp.ne_one

lemma height {x : R d} {n : ℕ} (h : x.norm ≤ (n:ℤ)^2) :
    (2+x).norm ≤ ((n:ℤ)+2)^2 := by
  have hx : x.re ≤ (n:ℤ) := by
    rw [form] at h
    by_contra! bad
    nlinarith [mul_nonneg (Int.natCast_nonneg d) (sq_nonneg x.im)]
  have e : (2+x).norm = x.norm + 4*x.re + 4 := by
    simp [form] <;> ring
  linarith

theorem finiteBound (hd : 3 ≤ d) (n : ℕ) :
    ∃ s : Finset (R d), Nat.primeCounting n ≤ s.card + 1 ∧
      ∀ z ∈ s, z ∈ gap d ∧ z.norm ≤ ((n:ℤ)+2)^2 := by
  classical
  let t := (Nat.primesLE n).erase 2
  have spec (p : ℕ) (h : p ∈ t) := Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2
  have ex (p : ℕ) (h : p ∈ t) :=
    witness hd (spec p h).2 (Finset.mem_erase.mp h).1
  let f : ℕ → R d := fun p => if h : p ∈ t then (ex p h).choose else 0
  have hf (p : ℕ) (h : p ∈ t) :
      2 + f p ∈ gap d ∧ ((f p).norm = p ∨ (f p).norm = (p:ℤ)*p) := by
    simp only [f,dif_pos h]
    exact (ex p h).choose_spec
  refine ⟨t.image (fun p => 2 + f p),?_,?_⟩
  · have inj : Set.InjOn (fun p => 2 + f p) (↑t : Set ℕ) := by
      intro p hp q hq e
      have eq : f p = f q := add_left_cancel e
      exact uniqueIndex (spec p hp).2 (spec q hq).2 (hf p hp).2
        (by rw [eq]; exact (hf q hq).2)
    rw [Finset.card_image_of_injOn inj,← Nat.primesLE_card_eq_primeCounting]
    dsimp [t]
    by_cases h : 2 ∈ Nat.primesLE n
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨(hf p hp).1,height ?_⟩
    have hle : (p:ℤ) ≤ n := by exact_mod_cast (spec p hp).1
    rcases (hf p hp).2 with h|h <;> rw [h] <;> nlinarith

open Real in
theorem quantitative (hd : 3 ≤ d) {n : ℕ} (hn : 4 ≤ n) :
    ∃ s : Finset (R d), (n:ℝ)*log 2 / log n ≤ (s.card:ℝ) + 1 ∧
      ∀ z ∈ s, z ∈ gap d ∧ z.norm ≤ ((n:ℤ)+2)^2 := by
  obtain ⟨s,hs,hz⟩ := finiteBound hd n
  exact ⟨s,(Chebyshev.pi_ge_of_four_le hn).trans (by exact_mod_cast hs),hz⟩

lemma infiniteGap (hd : 3 ≤ d) : (gap d).Infinite := by
  classical
  intro h
  obtain ⟨n,hn⟩ := (Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 Nat.tendsto_primeCounting) (h.toFinset.card + 2)))
  obtain ⟨s,hs,hz⟩ := finiteBound hd n
  have sub : s ⊆ h.toFinset := fun z hmem => h.mem_toFinset.mpr (hz z hmem).1
  have hsize := Finset.card_le_card sub
  have := hn n le_rfl
  omega

open Real in
theorem realBound (hd : 3 ≤ d) {X : ℝ} (hX : 36 ≤ X) :
    ∃ s : Finset (R d), Real.sqrt X * log 2 / (4 * log X) ≤ (s.card:ℝ) ∧
      ∀ z ∈ s, z ∈ gap d ∧ (z.norm:ℝ) ≤ X := by
  let n := ⌊Real.sqrt X - 2⌋₊
  have sq := Real.sq_sqrt (by linarith : 0 ≤ X)
  have sr := Real.sqrt_nonneg X
  have lo : 6 ≤ Real.sqrt X := by nlinarith
  have hn1 : (n:ℝ) ≤ Real.sqrt X - 2 := Nat.floor_le (by linarith)
  have hn2 : Real.sqrt X - 2 < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : 4 ≤ n := by
    by_contra! h
    have h3 : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    linarith
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s,hc,hz⟩ := finiteBound hd n
  have hp : 2 ≤ Nat.primeCounting n :=
    le_trans (show 2 ≤ Nat.primeCounting 4 by decide) (Nat.monotone_primeCounting hn)
  have hcp : (Nat.primeCounting n : ℝ) ≤ 2*(s.card:ℝ) := by
    exact_mod_cast (show Nat.primeCounting n ≤ 2*s.card by omega)
  refine ⟨s,?_,?_⟩
  · have lp := Real.log_pos (show (1:ℝ) < n by linarith)
    have lx := Real.log_pos (show 1 < X by linarith)
    have ll := Real.log_le_log (show (0:ℝ) < n by linarith)
      (show (n:ℝ) ≤ X by nlinarith)
    have a := (div_le_iff₀ lp).mp ((Chebyshev.pi_ge_of_four_le hn).trans hcp)
    have b := mul_le_mul_of_nonneg_right (show Real.sqrt X ≤ 2*n by linarith)
      (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4 * log X)).mpr
    nlinarith [mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α:=ℝ) s.card)]
  · intro z h
    refine ⟨(hz z h).1,?_⟩
    have a : (z.norm:ℝ) ≤ ((n:ℝ)+2)^2 := by exact_mod_cast (hz z h).2
    nlinarith

#print axioms realBound

lemma nearest (u n : ℤ) (hn : 0 < n) : ∃ k : ℤ, 4*(u-k*n)^2 ≤ n^2 := by
  let k := (2*u+n) / (2*n)
  have hi := Int.emod_lt_of_pos (2*u+n) (by omega : 0 < 2*n)
  have lo := Int.emod_nonneg (2*u+n) (by omega : 2*n ≠ 0)
  have he : (2*u+n) % (2*n) + 2*n*k = 2*u+n := Int.emod_add_mul_ediv _ _
  refine ⟨k,?_⟩
  have a : 0 ≤ n - 2*(u-k*n) := by linarith
  have b : 0 ≤ n + 2*(u-k*n) := by linarith
  nlinarith [mul_nonneg a b]

lemma division (hd : 0 < d) (hs : d ≤ 2) (a b : R d) (hb : b ≠ 0) :
    ∃ q : R d, (a-q*b).norm < b.norm := by
  have hn : 0 < b.norm := lt_of_le_of_ne (nn b)
    (Ne.symm (mt (norm_eq_zero_iff (by omega : -(d:ℤ) < 0) b).mp hb))
  let w := a * star b
  obtain ⟨i,hi⟩ := nearest w.re b.norm hn
  obtain ⟨j,hj⟩ := nearest w.im b.norm hn
  let q : R d := ⟨i,j⟩
  refine ⟨q,?_⟩
  apply lt_of_mul_lt_mul_right _ hn.le
  calc
    (a - q*b).norm * b.norm = ((a-q*b)*star b).norm := by rw [norm_mul,norm_conj]
    _ = (w - q*(b.norm : R d)).norm := by rw [norm_eq_mul_conj,sub_mul,mul_assoc q b]
    _ < b.norm * b.norm := by
      rw [form]
      simp only [re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,mul_zero,
        add_zero,zero_add,q]
      have hd2 : (d:ℤ) ≤ 2 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hd2 (sq_nonneg (w.im-j*b.norm))]

lemma smallPrime (hd : 0 < d) (hs : d ≤ 2) {p : R d} (hp : Irreducible p) :
    Prime p := by
  classical
  refine ⟨hp.ne_zero,hp.not_isUnit,?_⟩
  intro a b hab
  by_cases ha : p ∣ a
  · exact Or.inl ha
  right
  let P (n : ℕ) := ∃ x y : R d, x*p+y*a ≠ 0 ∧ (x*p+y*a).norm.natAbs = n
  have ex : ∃ n, P n := ⟨p.norm.natAbs,1,0,by simpa using hp.ne_zero,by simp⟩
  obtain ⟨x,y,hg,he⟩ := Nat.find_spec ex
  let g := x*p+y*a
  have divides (u v : R d) : g ∣ u*p+v*a := by
    obtain ⟨q,hq⟩ := division hd hs (u*p+v*a) g hg
    have eq : (u-q*x)*p+(v-q*y)*a = u*p+v*a-q*g := by dsimp [g]; ring
    by_cases h : u*p+v*a-q*g = 0
    · exact ⟨q,(sub_eq_zero.mp h).trans (mul_comm _ _)⟩
    have hm : P (u*p+v*a-q*g).norm.natAbs :=
      ⟨u-q*x,v-q*y,by rwa [eq],by rw [eq]⟩
    have hl := Nat.find_min' ex hm
    change g.norm.natAbs = Nat.find ex at he
    have h1 := nn g
    have h2 := nn (u*p+v*a-q*g)
    omega
  have hgp : g ∣ p := by simpa using divides 1 0
  have hga : g ∣ a := by simpa using divides 0 1
  obtain ⟨c,hc⟩ := hgp
  have unit : IsUnit g := by
    rcases hp.isUnit_or_isUnit hc with h|h
    · exact h
    · exfalso
      apply ha
      rw [hc]
      exact h.mul_right_dvd.mpr hga
  have hpb : p ∣ g*b := by
    dsimp [g]
    rw [add_mul,mul_assoc y a]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right hab _)
  obtain ⟨v,hv⟩ := unit.exists_left_inv
  simpa [← mul_assoc,hv] using dvd_mul_of_dvd_right hpb v

theorem classification (hd : 0 < d) : (gap d).Infinite ↔ 3 ≤ d := by
  refine ⟨?_,infiniteGap⟩
  intro h
  by_contra! hs
  obtain ⟨z,⟨a,b,ha,hb,he⟩,hn⟩ := h.nonempty
  exact hn ⟨a,b,smallPrime hd (by omega) ha,smallPrime hd (by omega) hb,he⟩

end QuadraticGap
#print axioms QuadraticGap.classification
#print axioms QuadraticGap.quantitative

namespace QuadraticGap
open Zsqrtd Filter
variable {d : ℕ}
lemma rootAP (hd : 3 ≤ d) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hm : p ≡ 1 [MOD 4*d]) : IsSquare (-(d : ZMod p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr : p % (4*d) = 1 := Eq.trans hm (Nat.mod_eq_of_lt (by omega : 1 < 4*d))
  have oddp : Odd p := by
    have := hp.eq_two_or_odd.resolve_left ho
    exact ⟨p/2, by omega⟩
  have h := jacobiSym.mod_right (-(d:ℤ)) oddp
  rw [show (-(d:ℤ)).natAbs = d by simp,hr,jacobiSym.one_right] at h
  simpa using ZMod.isSquare_of_jacobiSym_eq_one h

lemma oddGap (hd : 3 ≤ d) {x : R d} (hx : Irreducible x) (hn : x.norm % 2 = 1) :
    2+x ∈ gap d := by
  refine ⟨⟨2,x,two hd,hx,rfl⟩,?_⟩
  rintro ⟨a,b,ha,hb,e⟩
  have h2 : (2:R d).norm = 4 := by norm_num [form]
  have eq := congrArg (fun z : R d => z.norm % 2) e
  change (a+b).norm % 2 = (2+x).norm % 2 at eq
  rw [parity,parity,h2] at eq
  have ha1 := primeOdd hd ha
  have := primeOdd hd hb
  omega

lemma distinctLarge {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (hb : B < q)
    {m : ℤ} (hm : 0 < m) (hu : m ≤ (B:ℤ)*p)
    (a : (p:ℤ) ∣ m) (b : (q:ℤ) ∣ m) : p = q := by
  by_contra ne
  have hcop := (Nat.coprime_primes hp hq).mpr ne
  lift m to ℕ using hm.le
  have h1 : p ∣ m := by exact_mod_cast a
  have h2 : q ∣ m := by exact_mod_cast b
  have h3 := Nat.le_of_dvd (show 0 < m by omega) (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
  have h4 : m ≤ B*p := by exact_mod_cast hu
  nlinarith [Nat.mul_lt_mul_of_pos_right hb hp.pos]


lemma smallVector (hd : 3 ≤ d) {p : ℕ} (hp : p.Prime)
    (hr : IsSquare (-(d : ZMod p))) :
    ∃ b : R d, 0 < b.norm ∧ (p : ℤ) ∣ b.norm ∧ b.norm ≤ (1 + (d : ℤ)) * p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hr
  have hs : r * r = -(d : ZMod p) := by
    exact hr.symm
  let m := Nat.sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p :=
    fun u => (u.1.val : ZMod p) - r * (u.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin, pow_two] using
      Nat.lt_succ_sqrt' p
  obtain ⟨u, v, huv, hfv⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := (u.1.val : ℤ) - (v.1.val : ℤ)
  let b : ℤ := (u.2.val : ℤ) - (v.2.val : ℤ)
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    apply huv
    apply Prod.ext <;> apply Fin.ext
    · change (u.1.val : ℤ) - (v.1.val : ℤ) = 0 at ha
      exact_mod_cast (sub_eq_zero.mp ha)
    · change (u.2.val : ℤ) - (v.2.val : ℤ) = 0 at hb
      exact_mod_cast (sub_eq_zero.mp hb)
  have hlin : (a : ZMod p) = r * (b : ZMod p) := by
    dsimp only [f] at hfv
    dsimp only [a, b]
    push_cast
    linear_combination hfv
  have hcoord (i j : Fin (m + 1)) : ((i.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ (p : ℤ) := by
    have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    have hi' : (i.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast hi
    have hj' : (j.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
    have hi₀ : (0 : ℤ) ≤ i.val := by positivity
    have hj₀ : (0 : ℤ) ≤ j.val := by positivity
    have hm : (m : ℤ) ^ 2 ≤ (p : ℤ) := by
      exact_mod_cast Nat.sqrt_le' p
    have h₁ : 0 ≤ (m : ℤ) - ((i.val : ℤ) - (j.val : ℤ)) := by linarith
    have h₂ : 0 ≤ (m : ℤ) + ((i.val : ℤ) - (j.val : ℤ)) := by linarith
    nlinarith only [hm, mul_nonneg h₁ h₂]
  have hd0 : (0 : ℤ) < d := by
    exact_mod_cast (show 0 < d by omega)
  refine ⟨⟨a, b⟩, ?_, ?_, ?_⟩
  · rw [form]
    change 0 < a ^ 2 + (d : ℤ) * b ^ 2
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha)
        (mul_nonneg hd0.le (sq_nonneg b))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a)
        (mul_pos hd0 (sq_pos_of_ne_zero hb))
  · rw [form]
    change (p : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hlin]
    linear_combination (b : ZMod p) ^ 2 * hs
  · rw [form]
    change a ^ 2 + (d : ℤ) * b ^ 2 ≤ (1 + (d : ℤ)) * p
    have ha : a ^ 2 ≤ (p : ℤ) := hcoord u.1 v.1
    have hb : b ^ 2 ≤ (p : ℤ) := hcoord u.2 v.2
    linarith only [ha, mul_le_mul_of_nonneg_left hb hd0.le]

lemma extractOdd (hd : 3 ≤ d) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (b : R d) (hb : 0 < b.norm) (hdiv : (p:ℤ) ∣ b.norm) :
    ∃ a : R d, Irreducible a ∧ a.norm % 2 = 1 ∧ (p:ℤ) ∣ a.norm ∧
      a.norm ≤ (1 + (d:ℤ))*b.norm := by
  classical
  have hpodd : (p:ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left ho
    omega
  let w := (p : R d) * star b
  obtain ⟨i,hi⟩ := nearest w.re (2*b.norm) (by omega)
  obtain ⟨j,hj⟩ := nearest w.im (2*b.norm) (by omega)
  let q : R d := ⟨i,j⟩
  let t := q*b
  let z := (p : R d) - 2*t
  have hre : z.re = p - 2*t.re := by simp [z]
  have him : z.im = -2*t.im := by simp [z, neg_mul]
  have hzform : z.norm = (p:ℤ)*(p:ℤ) - 4*(p:ℤ)*t.re + 4*t.norm := by
    rw [form z,form t,hre,him]
    ring
  have hzodd : z.norm % 2 = 1 := by
    have hpp : ((p:ℤ)*(p:ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, hpodd]
      decide
    have h : z.norm = (p:ℤ)*(p:ℤ) + 2*(-2*(p:ℤ)*t.re + 2*t.norm) := by
      rw [hzform]
      ring
    rw [h,Int.add_emod,hpp,Int.mul_emod] <;> simp
  have hzdiv : (p:ℤ) ∣ z.norm := by
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨(p:ℤ) - 4*t.re + 4*q.norm*k, ?_⟩
    rw [hzform, show t.norm = q.norm * b.norm by exact norm_mul _ _, hk]
    ring
  have hzle : z.norm ≤ (1 + (d:ℤ))*b.norm := by
    have hrel : z*star b = w - (2*q)*(b.norm : R d) := by
      change ((p : R d) - 2*(q*b))*star b = _
      rw [sub_mul, ← mul_assoc (2 : R d) q b, mul_assoc (2*q) b,
        ← norm_eq_mul_conj]
    have hwi : (w.re-i*(2*b.norm))^2 ≤ b.norm^2 := by nlinarith [hi]
    have hwj : (w.im-j*(2*b.norm))^2 ≤ b.norm^2 := by nlinarith [hj]
    have hm : (z*star b).norm ≤ ((1 + (d:ℤ))*b.norm)*b.norm := by
      have hq : 2*q = (⟨2*i,2*j⟩ : R d) := by
        ext <;> simp [q]
      rw [hrel,form,hq]
      simp only [re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,
        mul_zero,zero_mul,add_zero,zero_add]
      change (w.re-2*i*b.norm)^2 + (d:ℤ)*(w.im-2*j*b.norm)^2 ≤ _
      nlinarith [hwi, mul_le_mul_of_nonneg_left hwj (Int.natCast_nonneg d)]
    rw [norm_mul,norm_conj] at hm
    exact le_of_mul_le_mul_right hm hb
  let P (n : ℕ) := ∃ a : R d, a.norm % 2 = 1 ∧ (p:ℤ) ∣ a.norm ∧
    a.norm.natAbs = n
  have hex : ∃ n, P n := ⟨z.norm.natAbs,z,hzodd,hzdiv,rfl⟩
  obtain ⟨a,haodd,hadiv,haeq⟩ := Nat.find_spec hex
  have hcast (x : R d) : (x.norm.natAbs : ℤ) = x.norm :=
    Int.natAbs_of_nonneg (nn x)
  have hdvdNat (x : R d) (hx : (p:ℤ) ∣ x.norm) : p ∣ x.norm.natAbs := by
    obtain ⟨k,hk⟩ := hx
    exact ⟨k.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
  have hdvdInt (x : R d) (hx : p ∣ x.norm.natAbs) : (p:ℤ) ∣ x.norm := by
    have h : (p:ℤ) ∣ (x.norm.natAbs : ℤ) := by exact_mod_cast hx
    simpa only [hcast] using h
  have hmin (x : R d) (hx : x.norm % 2 = 1) (hv : (p:ℤ) ∣ x.norm) :
      a.norm ≤ x.norm := by
    have h := Nat.find_min' hex (show P x.norm.natAbs from ⟨x,hx,hv,rfl⟩)
    rw [← haeq] at h
    have hh : (a.norm.natAbs : ℤ) ≤ (x.norm.natAbs : ℤ) := by exact_mod_cast h
    simpa only [hcast] using hh
  refine ⟨a, ⟨?_, ?_⟩,haodd,hadiv,(hmin z hzodd hzdiv).trans hzle⟩
  · rw [← norm_eq_one_iff' (by omega : -(d:ℤ) ≤ 0)]
    intro e
    have h := hdvdNat a hadiv
    rw [e] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  · intro x y hxy
    by_contra! hunits
    have hm : x.norm * y.norm = a.norm := by rw [hxy,norm_mul]
    have oddFactor (u v : R d) (huv : u.norm*v.norm = a.norm) : u.norm % 2 = 1 := by
      by_contra h
      have hzero : u.norm % 2 = 0 := by omega
      have eq := congrArg (fun n : ℤ => n % 2) huv
      rw [Int.mul_emod,hzero,haodd] at eq
      simp at eq
    have hox := oddFactor x y hm
    have hoy := oddFactor y x ((mul_comm _ _).trans hm)
    have hnx := nn x
    have hny := nn y
    have hux := hunits.1
    have huy := hunits.2
    rw [← norm_eq_one_iff' (by omega : -(d:ℤ) ≤ 0)] at hux huy
    have hx2 : 2 ≤ x.norm := by omega
    have hy2 : 2 ≤ y.norm := by omega
    have hnm : x.norm.natAbs * y.norm.natAbs = a.norm.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
    have h := hdvdNat a hadiv
    rw [← hnm] at h
    rcases hp.dvd_mul.mp h with h|h
    · have hle := hmin x hox (hdvdInt x h)
      nlinarith [mul_nonneg hnx (show 0 ≤ y.norm-2 by omega)]
    · have hle := hmin y hoy (hdvdInt y h)
      nlinarith [mul_nonneg hny (show 0 ≤ x.norm-2 by omega)]

open Filter

lemma manyAP (q B : ℕ) [NeZero q] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * n / Real.log n ≤
        (((Finset.range (n + 1)).filter
          fun p => p.Prime ∧ p ≡ 1 [MOD q] ∧ B < p).card : ℝ) := by
  classical
  let m := q * (B + 2)
  have hm : B + 2 ≤ m := by
    have hq : 1 ≤ q := NeZero.pos q
    simpa [m] using Nat.mul_le_mul_right (B + 2) hq
  have hm0 : 0 < m := by omega
  letI : NeZero m := ⟨hm0.ne'⟩
  have hmTot : 0 < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm0
  let c : ℝ := (m.totient : ℝ)⁻¹ / 2
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hc' : c < (m.totient : ℝ)⁻¹ := by
    dsimp [c]
    linarith [inv_pos.mpr hmTot]
  refine ⟨c, hc, ?_⟩
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := m) (a := 1) (by simp)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have he : ∀ᶠ n : ℕ in atTop,
      c < (({p ∈ Finset.Ioc 0 n | p.Prime ∧ p ≡ 1 [MOD m]}.card : ℝ) *
        Real.log n / n) := by
    simpa only [Function.comp_apply, Nat.floor_natCast] using ht.eventually_const_lt hc'
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hsub :
      {p ∈ Finset.Ioc 0 n | p.Prime ∧ p ≡ 1 [MOD m]} ⊆
        (Finset.range (n + 1)).filter
          (fun p => p.Prime ∧ p ≡ 1 [MOD q] ∧ B < p) := by
    intro p hp
    obtain ⟨hpIoc, hprime, hpmod⟩ := Finset.mem_filter.mp hp
    have hpn := (Finset.mem_Ioc.mp hpIoc).2
    have hpB : B < p := by
      by_contra! h
      have hpLt : p < m := by omega
      have h1Lt : 1 < m := by omega
      have hpeq : p = 1 := by
        change p % m = 1 % m at hpmod
        simpa only [Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt h1Lt] using hpmod
      have hp2 := hprime.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hprime, Nat.ModEq.of_dvd ⟨B + 2, rfl⟩ hpmod, hpB⟩
  have hcard := Finset.card_le_card hsub
  apply (div_le_iff₀ hlog).2
  exact ((lt_div_iff₀ hn0).mp hn).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog.le)


lemma linearFinite (hd : 3 ≤ d) (n : ℕ) :
    ∃ s : Finset (R d),
      ((Finset.range (n+1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4*d] ∧ (1+d)^2 < p).card ≤ s.card ∧
      ∀ z ∈ s, z ∈ gap d ∧ z.norm ≤ ((2*(1+d)^2+8:ℕ):ℤ)*n := by
  classical
  let B := (1+d)^2
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  let t := (Finset.range (n+1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4*d] ∧ B < p
  have spec (p : ℕ) (h : p ∈ t) := (Finset.mem_filter.mp h).2
  have ex (p : ℕ) (h : p ∈ t) :
      ∃ x : R d, 2+x ∈ gap d ∧ 0 < x.norm ∧ (p:ℤ) ∣ x.norm ∧ x.norm ≤ (B:ℤ)*p := by
    obtain ⟨hp,hm,hbig⟩ := spec p h
    have ho : p ≠ 2 := by omega
    obtain ⟨b,hb,hdiv,hub⟩ := smallVector hd hp (rootAP hd hp ho hm)
    obtain ⟨x,hx,hodd,hpx,hux⟩ := extractOdd hd hp ho b hb hdiv
    refine ⟨x,oddGap hd hx hodd,by have := nn x; omega,hpx,?_⟩
    apply hux.trans
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left hub (by positivity : (0:ℤ) ≤ 1+d)]
  let f : ℕ → R d := fun p => if h : p ∈ t then (ex p h).choose else 0
  have hf (p : ℕ) (h : p ∈ t) :
      2 + f p ∈ gap d ∧ 0 < (f p).norm ∧ (p:ℤ) ∣ (f p).norm ∧ (f p).norm ≤ (B:ℤ)*p := by
    simp only [f,dif_pos h]
    exact (ex p h).choose_spec
  refine ⟨t.image (fun p => 2 + f p),?_,?_⟩
  · have inj : Set.InjOn (fun p => 2 + f p) (↑t : Set ℕ) := by
      intro p hp q hq e
      have eq : f p = f q := add_left_cancel e
      exact distinctLarge (spec p hp).1 (spec q hq).1 (spec q hq).2.2
        (hf p hp).2.1 (hf p hp).2.2.2 (hf p hp).2.2.1 (by rw [eq]; exact (hf q hq).2.2.1)
    rw [Finset.card_image_of_injOn inj]
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨(hf p hp).1,?_⟩
    have hpn : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hn : (1:ℤ) ≤ n := by have := (spec p hp).1.pos; omega
    have hu := (hf p hp).2.2.2.trans (mul_le_mul_of_nonneg_left
      (show (p:ℤ) ≤ n by exact_mod_cast hpn) (Int.natCast_nonneg B))
    have aux (x : R d) : (2+x).norm ≤ 2*x.norm+8 := by
      have e : (2+x).norm = x.norm + 4*x.re + 4 := by simp [form] <;> ring
      rw [e,form]
      nlinarith [sq_nonneg (x.re-2),mul_nonneg (Int.natCast_nonneg d) (sq_nonneg x.im)]
    change _ ≤ ((2*B+8:ℕ):ℤ)*n
    push_cast
    linarith only [aux (f p),hu,hn]



theorem linearBound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset (R d),
      C * X / Real.log X ≤ (s.card:ℝ) ∧
      ∀ z ∈ s, z ∈ gap d ∧ (z.norm:ℝ) ≤ X := by
  let K : ℕ := 2*(1+d)^2+8
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by unfold K; omega)
  have hk0 : (0:ℝ) < K := by linarith
  letI : NeZero (4*d) := ⟨by omega⟩
  obtain ⟨c,hc,he⟩ := manyAP (4*d) ((1+d)^2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨c/(2*K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (((N:ℝ)+2)*K)] with X hX
  let n := ⌊X / K⌋₊
  have hn' : N+2 ≤ n := by
    apply Nat.le_floor
    push_cast
    exact (le_div_iff₀ hk0).mpr hX
  have hn2 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx0 : 0 ≤ X := le_trans (by positivity) hX
  have hnx : (n:ℝ)*K ≤ X := (le_div_iff₀ hk0).mp (Nat.floor_le (div_nonneg hx0 hk0.le))
  have hnx' : (n:ℝ) ≤ X := le_trans (le_mul_of_one_le_right (by positivity) hk) hnx
  have hx : X < ((n:ℝ)+1)*K := (div_lt_iff₀ hk0).mp (Nat.lt_floor_add_one (X/K))
  have hx2 : X ≤ n*(2*(K:ℝ)) := by nlinarith
  obtain ⟨s,hs,hz⟩ := linearFinite hd n
  refine ⟨s,?_,?_⟩
  · calc
      _ ≤ c*n / Real.log X := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (hn2.trans_le hnx')).le
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*K)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hx2 hc.le]
      _ ≤ c*n / Real.log n := div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos hn2) (Real.log_le_log (by positivity) hnx')
      _ ≤ _ := (hN n (by omega)).trans (by exact_mod_cast hs)
  · intro z h
    refine ⟨(hz z h).1,le_trans ?_ hnx⟩
    rw [mul_comm (n:ℝ)]
    exact_mod_cast (hz z h).2

end QuadraticGap
#print axioms QuadraticGap.finiteBound
#print axioms QuadraticGap.linearBound
