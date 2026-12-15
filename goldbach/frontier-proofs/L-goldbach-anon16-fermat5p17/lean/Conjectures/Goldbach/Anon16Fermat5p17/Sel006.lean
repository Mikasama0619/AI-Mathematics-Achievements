import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A006 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part006 by bangbangcow. -/
namespace F517BoundedPole

open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def Weight (i n : ℕ) (A : R[X]) : Prop := A = 0 ∨ 2*A.natDegree+i ≤ n

def Bounded (n : ℕ) (A B : R[X]) : Prop := Weight 0 n A ∧ Weight 17 n B

theorem add_weight {i n : ℕ} {a b : R[X]} (ha : Weight i n a) (hb : Weight i n b) :
    Weight i n (a+b) := by
  rcases ha with (rfl|ha)
  · simpa using hb
  rcases hb with (rfl|hb)
  · simpa [Weight] using (Or.inr ha : Weight i n a)
  right
  have hh := natDegree_add_le a b
  rcases le_total a.natDegree b.natDegree with h | h
  · rw [max_eq_right h] at hh; omega
  · rw [max_eq_left h] at hh; omega

theorem neg_weight {i n : ℕ} {a : R[X]} (ha : Weight i n a) : Weight i n (-a) := by
  rcases ha with (rfl|ha)
  · left; exact neg_zero
  · right; rwa [natDegree_neg]

theorem mul_weight {i j m n : ℕ} {a b : R[X]} (ha : Weight i m a) (hb : Weight j n b) :
    Weight (i+j) (m+n) (a*b) := by
  rcases ha with (rfl|ha)
  · left; exact zero_mul _
  rcases hb with (rfl|hb)
  · left; exact mul_zero _
  right
  have hh := natDegree_mul_le (p := a) (q := b)
  omega

theorem weaker_weight {i j m n : ℕ} {a : R[X]}
    (h : Weight i m a) (hk : j + m ≤ i + n) : Weight j n a := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem multiply_bounded {m n : ℕ} {a b c d f h : R[X]}
    (hf : f.natDegree ≤ 17) (hh : h.natDegree ≤ 8)
    (hu : Bounded m a b) (hv : Bounded n c d) :
    Bounded (m+n) (a*c+b*d*f) (a*d+b*c-b*d*h) := by
  have hac := mul_weight hu.1 hv.1
  have had := mul_weight hu.1 hv.2
  have hbc := mul_weight hu.2 hv.1
  have hbd := mul_weight hu.2 hv.2
  have hbdF : Weight 0 34 f := Or.inr (by omega)
  have hbdH : Weight 0 17 h := Or.inr (by omega)
  refine ⟨add_weight hac (weaker_weight (mul_weight hbd hbdF) (by omega)), ?_⟩
  rw [sub_eq_add_neg]
  exact add_weight (add_weight had hbc) (neg_weight (weaker_weight (mul_weight hbd hbdH) (by omega)))

section Division
variable [Nontrivial R]

theorem monic_div_bound {i n : ℕ} {a b : R[X]} (hb : b.Monic)
    (ha : Weight i n a) : Weight i (n-2*b.natDegree) (a /ₘ b) := by
  by_cases h : a /ₘ b = 0
  · exact Or.inl h
  have hd : b.degree ≤ a.degree :=
    le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt))
  have hD : b.natDegree ≤ a.natDegree := natDegree_le_natDegree hd
  rcases ha with hz|ha
  · simp [hz] at h
  · right
    rw [natDegree_divByMonic a hb]
    omega

theorem monic_div_leading {a b : R[X]} (hb : b.Monic) (h : a /ₘ b ≠ 0) :
    (a /ₘ b).leadingCoeff = a.leadingCoeff :=
  leadingCoeff_divByMonic_of_monic hb
    (le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt)))

omit [Nontrivial R] in
theorem monic_div_congr {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : R[X]} (hb : b.Monic) (q : S[X])
    (h : a.map φ = b.map φ * q) : (a /ₘ b).map φ = q := by
  rw [map_divByMonic φ hb,h,mul_divByMonic_cancel_left q (hb.map φ)]

theorem pair_division {S : Type*} [CommRing S] (φ : R →+* S)
    {a b d : R[X]} {n : ℕ} (hd : d.Monic) (h : Bounded n a b)
    {x y : S[X]} (hx : a.map φ = d.map φ*x) (hy : b.map φ = d.map φ*y) :
    ∃ A B : R[X], Bounded (n-2*d.natDegree) A B ∧ A.map φ=x ∧ B.map φ=y := by
  exact ⟨a /ₘ d, b /ₘ d, ⟨monic_div_bound hd h.1,monic_div_bound hd h.2⟩,
    monic_div_congr φ hd x hx,monic_div_congr φ hd y hy⟩

end Division

theorem square_lift {A : Type*} [CommRing A] (I : Ideal A) {s r e : A} {n : ℕ}
    (hn : 0 < n) (hr : r ∈ I) (hs : s = r + (2:A)^n * e) :
    ∃ q ∈ I^2, ∃ c : A, s^2 = q+(2:A)^(n+1)*c := by
  have h : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨k,rfl⟩ := h
  refine ⟨r^2,Ideal.pow_mem_pow hr 2,r*e+(2:A)^k*e^2,?_⟩
  rw [hs, pow_succ (2:A) k, pow_succ (2:A) (k+1),pow_succ (2:A) k]
  ring

section Domain
variable [IsDomain R]

def normPoly (f h a b : R[X]) : R[X] := a^2 - h*a*b - f*b^2

theorem norm_even {f h a b : R[X]} (hf : f.natDegree = 17) (hh : h.natDegree ≤ 8)
    (ha : a ≠ 0) (hab : b=0 ∨ 2*b.natDegree+17 < 2*a.natDegree) :
    (normPoly f h a b).natDegree = 2*a.natDegree ∧
      (normPoly f h a b).leadingCoeff = a.leadingCoeff^2 := by
  rcases hab with (rfl|hab)
  · simp [normPoly,natDegree_pow]
  have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hfbb : (f*b^2).natDegree ≤ f.natDegree + 2*b.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_mul_le
  have hs := natDegree_add_le (h*a*b) (f*b^2)
  have ht : (h*a*b+f*b^2).natDegree < (a^2).natDegree := by
    rw [natDegree_pow]
    omega
  have hd : (h*a*b+f*b^2).degree < (a^2).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ ha)]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  have he : normPoly f h a b=a^2-(h*a*b+f*b^2) := by unfold normPoly; ring
  rw [he,natDegree_sub_eq_left_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt hd,
    natDegree_pow,leadingCoeff_pow]
  exact ⟨rfl,rfl⟩

theorem norm_odd {f h a b : R[X]} (hf : f.natDegree = 17) (hm : f.Monic)
    (hh : h.natDegree ≤ 8) (hb : b ≠ 0) (hab : a=0 ∨ 2*a.natDegree < 2*b.natDegree+17) :
    (normPoly f h a b).natDegree = 2*b.natDegree+17 ∧
      (normPoly f h a b).leadingCoeff = -(b.leadingCoeff^2) := by
  have hdF : (f*b^2).natDegree = 2*b.natDegree+17 := by
    rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hb),hf,natDegree_pow,add_comm]
  have hLc : (f*b^2).leadingCoeff=b.leadingCoeff^2 := by rw [leadingCoeff_mul,hm.leadingCoeff,
    leadingCoeff_pow,one_mul]
  have ht : (a^2-h*a*b).natDegree < (f*b^2).natDegree := by
    rw [hdF]
    rcases hab with (rfl|hab)
    · simp
    have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    have hs := natDegree_sub_le (a^2) (h*a*b)
    rw [natDegree_pow] at hs
    omega
  have hd : (a^2-h*a*b).degree < (f*b^2).degree := by
    rw [degree_eq_natDegree (mul_ne_zero hm.ne_zero (pow_ne_zero _ hb))]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  unfold normPoly
  rw [natDegree_sub_eq_right_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt' hd,hdF,hLc]
  exact ⟨rfl,rfl⟩

end Domain
end
end F517BoundedPole
