import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleEstimate

/- Section 18 to Type II and four-prime boxes. Fold q1 q2 exactly before
using any positivity. The independent second moment of the multiplicity
uses the shifted divisor at n minus a and treats n equal to a separately.
The two box ranges are those of TypeIIPrep and FourPrimes, Goldbach
10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328. -/
namespace MaynardReduction.TripleBoxes
open Finset Filter TripleDispersion TripleBDH
open scoped Classical Topology
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

lemma tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_mono {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) : tau m ≤ tau n := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hz).trans hd,hn.ne'⟩

lemma tau_rotated {I : Finset ℕ} {Z : ℕ} (hz : 1 ≤ Z) (a : ℤ)
    (hi : ∀ n ∈ I, n+a.natAbs ≤ Z) :
    ∑ n ∈ I, tau ((n:ℤ)-a).natAbs ^ 6 ≤ 2*((Z:ℝ)*logarithm Z ^ 64) := by
  let d (n : ℕ) := ((n:ℤ)-a).natAbs
  let S := Icc 1 Z
  have hsub (B : Finset ℕ) (hb : B ⊆ I) (hinj : Set.InjOn d (B : Set ℕ)) :
      ∑ n ∈ B, tau (d n)^6 ≤ (Z:ℝ)*logarithm Z ^ 64 := by
    have hj : B.image d ⊆ insert 0 S := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      have h := hi n (hb hn)
      simp only [d,S,mem_insert,mem_Icc]
      omega
    rw [← sum_image (f:=fun m => tau m ^ 6) hinj]
    apply (sum_le_sum_of_subset_of_nonneg (f:=fun m => tau m^6) hj (fun _ _ _ => by positivity)).trans
    have h₀ : 0 ∉ S := by simp [S]
    have he : tau 0 = 0 := by simp [tau]
    rw [sum_insert h₀,he,zero_pow (by decide),zero_add,logarithm,
      max_eq_right (by exact_mod_cast hz : 1 ≤ (Z:ℝ)),add_comm 1]
    exact sum_divisors_pow_le_log 6 hz
  let p (n : ℕ) := (n:ℤ) ≤ a
  have hleft : Set.InjOn d ((I.filter p) : Set ℕ) := by
    intro n hn m hm he
    have h₁ : (n:ℤ) ≤ a := (mem_filter.mp hn).2
    have h₂ : (m:ℤ) ≤ a := (mem_filter.mp hm).2
    unfold d at he
    omega
  have hright : Set.InjOn d ((I.filter (fun n => ¬ p n)) : Set ℕ) := by
    intro n hn m hm he
    have h₁ : ¬ (n:ℤ) ≤ a := (mem_filter.mp hn).2
    have h₂ : ¬ (m:ℤ) ≤ a := (mem_filter.mp hm).2
    unfold d at he
    omega
  rw [← sum_filter_add_sum_filter_not I p,two_mul]
  exact add_le_add (hsub _ (filter_subset _ _) hleft) (hsub _ (filter_subset _ _) hright)

def residue (a : ℤ) (q n : ℕ) : ℝ :=
  if (q:ℤ) ∣ (n:ℤ)-a then (1:ℝ) else 0

lemma residue_cost {A : Finset ℕ} (a : ℤ) {n : ℕ} (h : (n:ℤ) ≠ a) :
    ∑ q ∈ A, tau q^2 * residue a q n ≤ tau ((n:ℤ)-a).natAbs ^ 3 := by
  let m := ((n:ℤ)-a).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (sub_ne_zero.mpr h)
  have hs : A.filter (fun q : ℕ => (q:ℤ) ∣ (n:ℤ)-a) ⊆ m.divisors := by
    intro q hq
    have hd := Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨by simpa only [Int.natAbs_natCast] using hd,hm.ne'⟩
  simp only [residue,mul_ite,mul_one,mul_zero,← sum_filter]
  apply le_trans (b:=∑ _q ∈ m.divisors, tau m^2)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun _ => tau m^2) hs
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun q hq => pow_le_pow_left₀ (tau_nn _) (tau_mono hm
      (Nat.dvd_of_mem_divisors (hs hq))) _
  rw [sum_const,nsmul_eq_mul]
  change tau m * tau m ^ 2 ≤ tau m ^ 3
  exact le_of_eq (by ring)

lemma norm_ap (a : ℤ) (q n : ℕ) :
    ‖apWeightC a q n‖ ≤ residue a q n + 1/(q.totient:ℝ) := by
  rw [apWeightC,Complex.norm_real,Real.norm_eq_abs,apWeightR]
  apply (abs_sub _ _).trans
  unfold residue
  have hv : 0 ≤ 1/(q.totient:ℝ) := by positivity
  split_ifs <;> simp only [abs_zero,abs_one,abs_of_nonneg hv] <;> linarith

def debit (p : ℕ) : ℕ := 2^(2*p)+64

lemma debit_large (p : ℕ) : 64 ≤ debit p := Nat.le_add_left _ _

lemma debit_ge (p : ℕ) : 2^p ≤ debit p :=
  le_trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (by omega : p ≤ 2*p)) (Nat.le_add_right _ _)

lemma debit_control {Z p : ℕ} (r : ℕ) (hr : 2^r ≤ debit p) (hz : 1 ≤ Z)
    {I : Finset ℕ} (hi : I ⊆ Icc 1 Z) :
    ∑ n ∈ I, tau n ^ r ≤ (Z:ℝ) * logarithm Z ^ debit p := by
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun n => tau n ^ r) hi
    (fun n _ _ => pow_nonneg (tau_nn n) r)).trans
  apply (sum_divisors_pow_le_log r hz).trans
  have hlog := log_one Z
  rw [logarithm,max_eq_right (by exact_mod_cast hz : 1 ≤ (Z:ℝ)),add_comm 1] at hlog ⊢
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hr) (by positivity)

set_option maxRecDepth 8192 in
theorem weighted_ap_cost {I A : Finset ℕ} {Z : ℕ} (a : ℤ) (p : ℕ) (hz : 1 ≤ Z)
    (hi : ∀ n ∈ I, 1 ≤ n ∧ n+a.natAbs ≤ Z) (ha : A ⊆ Icc 1 Z) :
    (∑ q ∈ A, tau q^2 * ∑ n ∈ I, tau n^p * ‖apWeightC a q n‖) ≤
      (tau a.natAbs ^ p + 4) * (Z:ℝ) * (logarithm Z ^ debit p)^2 := by
  let V := logarithm Z ^ debit p
  have hv : 1 ≤ V := one_le_pow₀ (log_one Z)
  have hv₀ : 0 ≤ V := by linarith
  have hI : I ⊆ Icc 1 Z := by
    intro n hn
    obtain ⟨hl,hu⟩ := hi n hn
    exact mem_Icc.mpr ⟨hl,by omega⟩
  have hτ : ∑ q ∈ A, tau q^2 ≤ (Z:ℝ)*V :=
    debit_control 2 ((by norm_num : (2:ℕ)^2 ≤ 64).trans (debit_large p)) hz ha
  have hσ : ∑ q ∈ A, tau q^2 * (1/(q.totient:ℝ)) ≤ V := by
    apply (sum_le_sum_of_subset_of_nonneg (f:=fun q => tau q^2 * (1/(q.totient:ℝ))) ha
      (fun _ _ _ => by positivity)).trans
    simp_rw [mul_comm (tau _ ^ 2)]
    exact (totient_sum Z 2).trans (pow_le_pow_right₀ (log_one Z)
      ((by norm_num : 2^(2+1) ≤ (64:ℕ)).trans (debit_large p)))
  let ν (n : ℕ) := tau ((n:ℤ)-a).natAbs
  let J := tau a.natAbs ^ p * ((Z:ℝ)*V)
  have hJ : 0 ≤ J := mul_nonneg (pow_nonneg (tau_nn _) _) (by positivity)
  have hself : ∑ n ∈ I, (if a.natAbs = n then J else 0) ≤ J := by
    rw [sum_ite_eq]
    split
    · exact le_rfl
    exact hJ
  have hshift : ∑ n ∈ I, ν n ^ 6 ≤ 2*((Z:ℝ)*V) := by
    apply (tau_rotated hz a (fun n hn => (hi _ hn).2)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (log_one _) (debit_large p)) (by positivity)) (by norm_num)
  have hmain (n : ℕ) : tau n^p * (∑ q ∈ A, tau q^2 * residue a q n) ≤
      (if a.natAbs = n then J else 0) + tau n^(2*p) + ν n^6 := by
    have hp := pow_nonneg (tau_nn n) p
    by_cases he : (n:ℤ) = a
    · have h₀ : a.natAbs = n := by rw [← he,Int.natAbs_natCast]
      rw [ite_eq_left h₀]
      have h₁ : (∑ q ∈ A, tau q^2 * residue a q n) = ∑ q ∈ A, tau q^2 := by simp [residue,he]
      rw [h₁]
      have he' : J = tau n^p * ((Z:ℝ)*V) := by unfold J; rw [h₀]
      rw [he']
      exact (mul_le_mul_of_nonneg_left hτ hp).trans ((le_add_of_nonneg_right
        (pow_nonneg (tau_nn n) _)).trans (le_add_of_nonneg_right (by positivity)))
    apply (mul_le_mul_of_nonneg_left (residue_cost a he) hp).trans
    have h₀ : 0 ≤ if a.natAbs = n then J else 0 := by split; exact hJ; exact le_rfl
    rw [mul_comm 2 p,pow_mul,show 6 = 3*2 by decide,pow_mul]
    change tau n^p*ν n^3 ≤ _
    have step (u v j : ℝ) (hj : 0 ≤ j) : u*v ≤ j + u^2 + v^2 := by
      nlinarith [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
    exact step _ _ _ h₀
  have hsum : (∑ n ∈ I, tau n^p*(∑ q ∈ A, tau q^2 * residue a q n)) ≤
      J + (Z:ℝ)*V + 2*((Z:ℝ)*V) := by
    apply (sum_le_sum fun n _ => hmain n).trans
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add (add_le_add hself (debit_control (2*p) (Nat.le_add_right _ _) hz hI)) hshift
  have hw : (∑ n ∈ I, tau n^p*(∑ q ∈ A, tau q^2 * (1/(q.totient:ℝ)))) ≤
      (Z:ℝ)*V*V := by
    rw [← sum_mul]
    exact mul_le_mul (debit_control p (debit_ge p) hz hI) hσ (sum_nonneg fun _ _ => by positivity)
      (by positivity)
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans _ ((add_le_add hsum hw).trans ?_)
  · simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun n _ => sum_le_sum fun q _ => ?_
    have hh := mul_le_mul_of_nonneg_left (norm_ap a q n)
      (by exact mul_nonneg (sq_nonneg (tau q)) (pow_nonneg (tau_nn n) p))
    exact (le_of_eq (by ring : tau q^2 * (tau n^p*‖apWeightC a q n‖) =
      tau q^2*tau n^p*‖apWeightC a q n‖)).trans (hh.trans_eq (by ring))
  change J + (Z:ℝ)*V + 2*((Z:ℝ)*V) + (Z:ℝ)*V*V ≤ (tau a.natAbs ^ p + 4)*(Z:ℝ)*V^2
  have hh : J + (Z:ℝ)*V + 2*((Z:ℝ)*V) ≤ (J + (Z:ℝ)*V + 2*((Z:ℝ)*V)) * V :=
    le_mul_of_one_le_right (by positivity) hv
  exact (add_le_add hh le_rfl).trans_eq (by unfold J; ring)

def vector (K L M : ℝ) := dyadicIoc K ×ˢ (dyadicIoc L ×ˢ dyadicIoc M)

def value (v : ℕ × ℕ × ℕ) : ℕ := v.1*v.2.1*v.2.2

def weight (η lam β : ℕ → ℂ) (v : ℕ × ℕ × ℕ) := η v.1 * lam v.2.1 * β v.2.2

lemma three_count (K L M : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (((vector K L M).filter (fun v => value v = n)).card:ℝ) ≤ tau n ^ 2 := by
  have hh (v : ℕ × ℕ × ℕ) (h : value v = n) :
      (v.1,v.2.1) ∈ n.divisors ×ˢ n.divisors := by
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨v.2.1*v.2.2,h.symm.trans (mul_assoc ..)⟩,
      by omega⟩,Nat.mem_divisors.mpr ⟨⟨v.1*v.2.2,h.symm.trans (by unfold value; ring)⟩,by omega⟩⟩
  have hi : ((vector K L M).filter (fun v => value v = n)).card ≤
      (n.divisors ×ˢ n.divisors).card := by
    refine card_le_card_of_injOn (fun v => (v.1,v.2.1)) (fun v h => hh v (mem_filter.mp h).2) ?_
    rintro ⟨i,j,k⟩ h₁ ⟨i',j',k'⟩ h₂ he
    have h₃ : i = i' := congrArg Prod.fst he
    have h₄ : j = j' := congrArg Prod.snd he
    subst i' j'
    have h₅ : i*j*k = n := (mem_filter.mp h₁).2
    have h₆ : i*j*k' = n := (mem_filter.mp h₂).2
    have hp : 0 < i*j := Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at h₅; omega
    rw [Nat.eq_of_mul_eq_mul_left hp (h₅.trans h₆.symm)]
  rw [card_product] at hi
  rw [tau,sq]
  exact_mod_cast hi

lemma weight_price {B : ℝ} (hB : 0 ≤ B) {η lam β : ℕ → ℂ} (hη : DivisorBounded B η)
    (hlam : DivisorBounded B lam) (hβ : DivisorBounded B β) {n : ℕ} (hn : 1 ≤ n)
    {v : ℕ × ℕ × ℕ} (he : value v = n) :
    ‖weight η lam β v‖ ≤ tau n ^ (3*⌈B⌉₊) := by
  have hb (f : ℕ → ℂ) (hf : DivisorBounded B f) (t : ℕ) (ht : t ∣ n) :
      ‖f t‖ ≤ tau n ^ ⌈B⌉₊ :=
    (hf _ (Nat.pos_of_dvd_of_pos ht hn)).trans
      ((divisors_rpow_le_pow_ceil (Nat.pos_of_dvd_of_pos ht hn) hB).trans
        (pow_le_pow_left₀ (tau_nn _) (tau_mono hn ht) _))
  have h₁ := hb η hη v.1 ⟨v.2.1*v.2.2,he.symm.trans (mul_assoc ..)⟩
  have h₂ := hb lam hlam v.2.1 ⟨v.1*v.2.2,he.symm.trans (by unfold value; ring)⟩
  have h₃ := hb β hβ v.2.2 ⟨v.1*v.2.1,he.symm.trans (mul_comm ..)⟩
  have hp := pow_nonneg (tau_nn n) ⌈B⌉₊
  rw [weight,norm_mul,norm_mul,mul_comm 3,pow_mul]
  exact (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) hp) h₃ (norm_nonneg _)
    (mul_nonneg hp hp)).trans_eq (by ring)

theorem triple_price {B K L M : ℝ} {η lam β : ℕ → ℂ} {X : ℕ}
    (hB : 0 ≤ B) (hη : DivisorBounded B η) (hlam : DivisorBounded B lam)
    (hβ : DivisorBounded B β) (hx : ∀ v ∈ vector K L M, value v ∈ Icc 1 X) (a : ℤ) (q : ℕ) :
    ‖trilinearDisc a q K L M η lam β‖ ≤
      ∑ n ∈ Icc 1 X, tau n ^ (3*⌈B⌉₊+2) * ‖apWeightC a q n‖ := by
  have he : trilinearDisc a q K L M η lam β =
      ∑ v ∈ vector K L M, weight η lam β v * apWeightC a q (value v) := by
    simp only [trilinearDisc,vector,sum_product,weight,value]
  rw [he]
  apply (norm_sum_le _ _).trans
  rw [← sum_fiberwise_of_maps_to hx]
  apply sum_le_sum
  intro n hn
  let J := (vector K L M).filter fun v => value v = n
  have ht := (mem_Icc.mp hn).1
  apply le_trans (b:=∑ _v ∈ J, tau n ^ (3*⌈B⌉₊)*‖apWeightC a q n‖)
  · apply sum_le_sum
    intro v hv
    have he := (mem_filter.mp hv).2
    rw [norm_mul,he]
    exact mul_le_mul_of_nonneg_right (weight_price hB hη hlam hβ ht he) (norm_nonneg _)
  rw [sum_const,nsmul_eq_mul,pow_add]
  exact (mul_le_mul_of_nonneg_right (three_count K L M ht)
    (mul_nonneg (pow_nonneg (tau_nn _) _) (norm_nonneg (apWeightC a q n)))).trans_eq (by ring)

def good (a : ℤ) (Q : ℝ) := (dyadicIoc Q).filter fun q => q.Coprime a.natAbs

def classes (a : ℤ) (Q R : ℝ) := good a (Q*R) ∪ good a (2*(Q*R))

lemma mem_dyad {q : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) :
    q ∈ dyadicIoc Q ↔ Q < (q:ℝ) ∧ (q:ℝ) ≤ 2*Q := by
  rw [dyadicIoc,mem_Ioc,Nat.floor_lt hQ,Nat.le_floor_iff (by positivity : 0 ≤ 2*Q)]

lemma pair_mem {a : ℤ} {Q R : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R) :
    ∀ v ∈ good a Q ×ˢ good a R, v.1*v.2 ∈ classes a Q R := by
  have hq : 0 < Q := by linarith
  have hr : 0 < R := by linarith
  rintro ⟨q,r⟩ hv
  obtain ⟨h₁,h₂⟩ := mem_product.mp hv
  obtain ⟨ht,hc⟩ := mem_filter.mp h₁
  obtain ⟨hu,hd⟩ := mem_filter.mp h₂
  obtain ⟨hq₁,hq₂⟩ := (mem_dyad hq.le).mp ht
  obtain ⟨hr₁,hr₂⟩ := (mem_dyad hr.le).mp hu
  have hcop : (q*r).Coprime a.natAbs := hc.mul_left hd
  have hl := (mul_lt_mul_of_pos_right hq₁ hr).trans_le
    (mul_le_mul_of_nonneg_left hr₁.le (Nat.cast_nonneg _))
  have hh := mul_le_mul hq₂ hr₂ (Nat.cast_nonneg _) (by positivity)
  simp only [classes,good,mem_union,mem_filter,mem_dyad (by positivity : 0 ≤ Q*R),
    mem_dyad (by positivity : 0 ≤ 2*(Q*R)),Nat.cast_mul]
  by_cases h : (q:ℝ)*r ≤ 2*(Q*R)
  · exact Or.inl ⟨⟨hl,h⟩,hcop⟩
  exact Or.inr ⟨⟨lt_of_not_ge h,by linarith⟩,hcop⟩

lemma class_mem {a : ℤ} {Q R : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R) {n : ℕ}
    (hn : n ∈ classes a Q R) : 1 ≤ n ∧ (n:ℝ) ≤ 4*Q*R := by
  have h : 1 ≤ Q*R := one_le_mul_of_one_le_of_one_le hQ hR
  have hl : 0 < Q*R := by linarith
  rcases mem_union.mp hn with h₁|h₂
  · obtain ⟨h₃,h₄⟩ := (mem_dyad hl.le).mp (mem_filter.mp h₁).1
    exact ⟨by exact_mod_cast (by linarith : (1:ℝ) ≤ n),by linarith⟩
  obtain ⟨h₃,h₄⟩ := (mem_dyad (by positivity : 0 ≤ 2*(Q*R))).mp (mem_filter.mp h₂).1
  exact ⟨by exact_mod_cast (by linarith : (1:ℝ) ≤ n),by linarith⟩

lemma pair_young {a : ℤ} {Q R T : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R) (ht : 0 < T)
    (F : ℕ → ℝ) (hf : ∀ q, 0 ≤ F q) :
    (∑ q ∈ good a Q, ∑ r ∈ good a R, F (q*r)) ≤
      T*(∑ n ∈ classes a Q R, F n) +
        (∑ n ∈ classes a Q R, tau n ^ 2 * F n)/T := by
  let V := good a Q ×ˢ good a R
  have he : (∑ q ∈ good a Q, ∑ r ∈ good a R, F (q*r)) = ∑ z ∈ V, F (z.1*z.2) := by
    rw [sum_product]
  rw [he,← sum_fiberwise_of_maps_to (pair_mem (a:=a) hQ hR),mul_sum,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  let J := V.filter fun z => z.1*z.2 = n
  have he : (∑ z ∈ J, F (z.1*z.2)) = ∑ _z ∈ J, F n :=
    sum_congr rfl fun z hz => congrArg F (mem_filter.mp hz).2
  rw [he,sum_const,nsmul_eq_mul]
  have hc : (J.card:ℝ) ≤ tau n := Nat.cast_le.mpr
    (TripleCRT.Pricing.rep_count _ _ (class_mem hQ hR hn).1)
  have hτ : tau n ≤ T + tau n^2/T := by
    rw [← sub_le_iff_le_add',le_div_iff₀ ht]
    nlinarith [sq_nonneg (tau n-T)]
  exact (mul_le_mul_of_nonneg_right (hc.trans hτ) (hf n)).trans_eq (by ring)

def width (a : ℤ) (c : ℝ) := 8*c + (a.natAbs:ℝ) + 4

def major (a : ℤ) (p : ℕ) (c : ℝ) :=
  (tau a.natAbs^p + 4) * width a c * ((2+Real.log (width a c)) ^ debit p)^2

lemma width_ge {c : ℝ} (hc : 0 < c) (a : ℤ) : 4 ≤ width a c := by
  unfold width
  linarith [Nat.cast_nonneg (α:=ℝ) a.natAbs]

lemma major_pos {c : ℝ} (hc : 0 < c) (a : ℤ) (p : ℕ) : 0 < major a p c := by
  have hh := width_ge hc a
  have hp : 0 < width a c := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ width a c)
  have ht := tau_nn a.natAbs
  unfold major
  positivity

lemma log_major {a : ℤ} {c x : ℝ} (hx : 16 ≤ x) (hc : 0 < c) (p : ℕ) :
    let Z := ⌊width a c*x⌋₊
    (tau a.natAbs ^ p + 4) * (Z:ℝ) * (logarithm Z ^ debit p)^2 ≤
      major a p c*x*(Real.log x)^(2*debit p) := by
  intro Z
  have hh := width_ge hc a
  have hp : 0 < width a c := by linarith
  have hx₀ : 0 < x := by linarith
  have hx₁ := log_floor_bound hx
  have hl := Real.log_nonneg (by linarith : 1 ≤ width a c)
  have hz : (Z:ℝ) ≤ width a c*x := Nat.floor_le (by positivity)
  have hm : logarithm Z ≤ (2+Real.log (width a c))*Real.log x := by
    have hv := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (Z:ℝ)))
      (max_le (by nlinarith : 1 ≤ width a c*x) hz)
    rw [Real.log_mul hp.ne' hx₀.ne'] at hv
    unfold logarithm
    nlinarith
  have ht := tau_nn a.natAbs
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ tau a.natAbs^p+4))
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (log_one Z)) _)
      (pow_le_pow_left₀ (zero_le_one.trans (log_one Z)) hm _) _) (sq_nonneg _) (by positivity)).trans_eq
  unfold major
  rw [mul_pow,mul_comm 2 (debit p),pow_mul]
  ring

theorem triple_weighted {B K L M Q R c x : ℝ} {η lam β : ℕ → ℂ}
    (hB : 0 ≤ B) (hη : DivisorBounded B η) (hlam : DivisorBounded B lam) (hβ : DivisorBounded B β)
    (hK : 0 < K) (hL : 0 < L) (hM : 0 < M) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hc : 0 < c) (hx : 16 ≤ x) (hqr : Q*R ≤ x) (hk : K*L*M ≤ c*x) (a : ℤ) :
    let p := 3*⌈B⌉₊+2
    ∑ q ∈ classes a Q R, tau q ^ 2 * ‖trilinearDisc a q K L M η lam β‖ ≤
      major a p c*x*(Real.log x)^(2*debit p) := by
  intro p
  let X := ⌊8*c*x⌋₊
  let Z := ⌊width a c*x⌋₊
  have hx₀ : 0 < x := by linarith
  have hw := width_ge hc a
  have hz : 1 ≤ Z := Nat.le_floor (by push_cast; nlinarith)
  have hi : ∀ n ∈ Icc 1 X, 1 ≤ n ∧ n+a.natAbs ≤ Z := by
    intro n hn
    have hn' : (n:ℝ) ≤ 8*c*x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
      (Nat.floor_le (by positivity))
    exact ⟨(mem_Icc.mp hn).1,Nat.le_floor (by
      unfold width
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) a.natAbs])⟩
  have ha : classes a Q R ⊆ Icc 1 Z := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := class_mem hQ hR hn
    exact mem_Icc.mpr ⟨h₁,Nat.le_floor (by nlinarith)⟩
  have hv : ∀ v ∈ vector K L M, value v ∈ Icc 1 X := by
    rintro ⟨k,l,m⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨h₃,h₄⟩ := mem_product.mp h₂
    obtain ⟨hk₁,hk₂⟩ := (mem_dyad (by linarith : 0 ≤ K)).mp h₁
    obtain ⟨hl₁,hl₂⟩ := (mem_dyad (by linarith : 0 ≤ L)).mp h₃
    obtain ⟨hm₁,hm₂⟩ := (mem_dyad (by linarith : 0 ≤ M)).mp h₄
    have h₅ := mul_le_mul (mul_le_mul hk₂ hl₂ (Nat.cast_nonneg _) (by positivity))
      hm₂ (Nat.cast_nonneg _) (by positivity)
    refine mem_Icc.mpr ⟨?_,Nat.le_floor ?_⟩
    · exact Nat.mul_pos (Nat.mul_pos (Nat.cast_pos.mp (by linarith : (0:ℝ) < k))
        (Nat.cast_pos.mp (by linarith : (0:ℝ) < l))) (Nat.cast_pos.mp (by linarith : (0:ℝ) < m))
    change ((k*l*m:ℕ):ℝ) ≤ 8*c*x
    push_cast
    linarith
  apply le_trans _ ((weighted_ap_cost a p hz hi ha).trans (log_major hx hc p))
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (triple_price hB hη hlam hβ hv a q) (sq_nonneg _)

def eligible (x δ Q K L : ℝ) : Prop :=
  L ≤ K ∧
    ((K*L ≤ x^((4:ℝ)/7-δ) ∧ K ≤ (K*L)^((3:ℝ)/4)) ∨
    (x^((1:ℝ)/7) ≤ L ∧ K ≤ x^((3:ℝ)/7+δ) ∧ K*L ≤ x^((3:ℝ)/5+δ) ∧
      K*L^4 ≤ x^((26:ℝ)/21+2*δ))) ∧ 2*Q*x^δ ≤ K*L

structure Gate (Csw : ℝ → ℝ) (η lam : ℕ → ℂ) (B x δ Q K L M : ℝ) : Prop where
  lo : x^((1:ℝ)/2-δ/2) ≤ Q
  hi : 2*Q ≤ x^((11:ℝ)/21)
  hK : x^δ ≤ K
  hL : x^δ ≤ L
  hM : x^δ ≤ M
  route : (eligible x δ Q K L ∧ SiegelWalfiszAt B Csw K η) ∨
    (eligible x δ Q L K ∧ SiegelWalfiszAt B Csw L lam)

lemma swap_trilinear (a : ℤ) (q : ℕ) (K L M : ℝ) (η lam β : ℕ → ℂ) :
    trilinearDisc a q K L M η lam β = trilinearDisc a q L K M lam η β := by
  unfold trilinearDisc
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
  rw [mul_comm (η k) (lam l),mul_comm k l]

def price (a : ℤ) (B c C x₀ A : ℝ) :=
  let p := 3*⌈B⌉₊+2
  let E := ((2*debit p:ℕ):ℝ)
  2*C + major a p c + 2*major a p c*(Real.log x₀)^(A+E)

set_option maxRecDepth 8192 in
lemma price_pos (a : ℤ) (B A : ℝ) {c C x₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hx₀ : 16 ≤ x₀) :
    0 < price a B c C x₀ A := by
  let p : ℕ := 3*⌈B⌉₊+2
  have h : 0 < major a p c := major_pos hc a p
  have hl := log_floor_bound hx₀
  have ht : 0 < Real.log x₀ := by linarith
  unfold price
  dsimp only
  positivity

lemma pair_tall {a : ℤ} {Q R H C A E x : ℝ} (F : ℕ → ℝ) (hf : ∀ q, 0 ≤ F q)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hx : 0 < Real.log x)
    (hW : ∑ n ∈ classes a Q R, tau n^2*F n ≤ H*x*(Real.log x)^E)
    (hS : ∑ n ∈ classes a Q R, F n ≤ 2*C*x/(Real.log x)^(2*A+E)) :
    (∑ q ∈ good a Q, ∑ r ∈ good a R, F (q*r)) ≤ (2*C+H)*x/(Real.log x)^A := by
  have ht := Real.rpow_pos_of_pos hx (A+E)
  apply (pair_young hQ hR ht F hf).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hS ht.le)
    (div_le_div_of_nonneg_right hW ht.le)).trans_eq
  rw [show 2*A+E=A+(A+E) by ring,Real.rpow_add hx A (A+E),Real.rpow_add hx A E]
  field_simp

lemma pair_short {a : ℤ} {Q R H A E x x₀ : ℝ} (F : ℕ → ℝ) (hf : ∀ q, 0 ≤ F q)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hx : 16 ≤ x) (hxx : x ≤ x₀) (hp : 0 ≤ A+E)
    (hh : 0 < H) (hW : ∑ n ∈ classes a Q R, tau n^2*F n ≤ H*x*(Real.log x)^E) :
    (∑ q ∈ good a Q, ∑ r ∈ good a R, F (q*r)) ≤
      2*H*(Real.log x₀)^(A+E)*x/(Real.log x)^A := by
  have hl := log_floor_bound hx
  have hx' : 0 < x := by linarith
  have hlog : 0 < Real.log x := by linarith
  have hS : ∑ n ∈ classes a Q R, F n ≤ H*x*(Real.log x)^E := by
    apply le_trans _ hW
    refine sum_le_sum fun n hn => le_mul_of_one_le_left (hf _) (one_le_pow₀ ?_)
    have hd : 1 ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨one_dvd _,Nat.one_le_iff_ne_zero.mp (class_mem hQ hR hn).1⟩
    unfold tau
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1,hd⟩)
  apply (pair_young hQ hR zero_lt_one F hf).trans
  rw [one_mul,div_one]
  apply (add_le_add hS hW).trans
  rw [le_div_iff₀ (by positivity)]
  have hu := Real.rpow_le_rpow hlog.le (Real.log_le_log hx' hxx) hp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*H)) hx'.le)
  rw [Real.rpow_add hlog]
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem merged_box {a : ℤ} (ha : a ≠ 0) {B A c₁ c₂ δ x₀ : ℝ} {Csw : ℝ → ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hA : 0 < A) (hb : 1 ≤ B)
    (hc : 0 < c₁) (hcc : c₁ ≤ c₂) (hx₀ : 16 ≤ x₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x Q R K L M : ℝ) (η lam β : ℕ → ℂ),
      16 ≤ x → 1 ≤ Q → 1 ≤ R → Q*R ≤ x → 1 ≤ K → 1 ≤ L → 1 ≤ M →
      c₁*x ≤ K*L*M → K*L*M ≤ c₂*x → DivisorBounded B η → DivisorBounded B lam →
      DivisorBounded B β → RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
      (x₀ ≤ x → Gate Csw η lam B x δ (Q*R) K L M) →
      ∑ q ∈ good a Q, ∑ r ∈ good a R, ‖trilinearDisc a (q*r) K L M η lam β‖ ≤
        D*x/(Real.log x)^A := by
  let p := 3*⌈B⌉₊+2
  let E : ℝ := 2*(debit p:ℝ)
  have he : 0 ≤ E := by unfold E; positivity
  have hc₂ := hc.trans_le hcc
  obtain ⟨C,hC,hbfi⟩ := lemmaTripleCombined a ha δ (2*A+E) B c₁ c₂ Csw
    hδ hδ' (by linarith) hb hc hcc
  refine ⟨price a B c₂ C x₀ A,price_pos a B A hc₂ hC hx₀,?_⟩
  intro x Q R K L M η lam β hx hq hr hqr hk hl hm hlo hhi hη hlam hβ hrη hrlam hgate
  let F (q : ℕ) := ‖trilinearDisc a q K L M η lam β‖
  have hf (q : ℕ) : 0 ≤ F q := norm_nonneg _
  have hw : ∑ n ∈ classes a Q R, tau n^2*F n ≤ major a p c₂*x*(Real.log x)^E := by
    have h := triple_weighted (by linarith : 0 ≤ B) hη hlam hβ
      (by linarith : 0 < K) (by linarith : 0 < L) (by linarith : 0 < M) hq hr hc₂ hx hqr hhi a
    have heq : E = ((2*debit p:ℕ):ℝ) := by unfold E; norm_num
    rw [heq,Real.rpow_natCast]
    exact h
  have hx' : 0 < x := by linarith
  have ht := log_floor_bound hx
  have ht' := log_floor_bound hx₀
  have ht₀ : 0 < Real.log x₀ := by linarith
  have hp : 0 < Real.log x := by linarith
  have hmaj := major_pos hc₂ a p
  have hprice : price a B c₂ C x₀ A =
      2*C+major a p c₂+2*major a p c₂*(Real.log x₀)^(A+E) := by
    unfold price E p
    norm_num
  rw [hprice]
  by_cases hlong : x₀ ≤ x
  · have hg := hgate hlong
    have hmod (U : ℝ) (hu : Q*R ≤ U) (hv : U ≤ 2*(Q*R)) :
        ∑ n ∈ good a U, F n ≤ C*x/(Real.log x)^(2*A+E) := by
      rcases hg.route with ⟨⟨ho,htile,hwide⟩,hs⟩|⟨⟨ho,htile,hwide⟩,hs⟩
      · exact hbfi x U K L M hx hlo hhi hg.hK hg.hL hg.hM (hg.lo.trans hu) (hv.trans hg.hi)
          ((mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ x^δ)).trans hwide)
          ho htile η lam β hη hlam hβ hrη hrlam hs
      unfold F
      simp_rw [swap_trilinear a _ K L M η lam β]
      rw [mul_comm K L] at hlo hhi
      exact hbfi x U L K M hx hlo hhi hg.hL hg.hK hg.hM (hg.lo.trans hu) (hv.trans hg.hi)
        ((mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ x^δ)).trans hwide)
        ho htile lam η β hlam hη hβ hrlam hrη hs
    have h₁ : Q*R ≤ 2*(Q*R) := by nlinarith
    have hs : ∑ n ∈ classes a Q R, F n ≤ 2*C*x/(Real.log x)^(2*A+E) := by
      have hu := sum_union_inter (s₁:=good a (Q*R)) (s₂:=good a (2*(Q*R))) (f:=F)
      apply le_trans _ ((add_le_add (hmod _ le_rfl h₁) (hmod _ h₁ le_rfl)).trans_eq (by ring))
      unfold classes
      rw [← hu]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)
    apply (pair_tall (A:=A) F hf hq hr hp hw hs).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) hx'.le) (by positivity)
  apply (pair_short (A:=A) F hf hq hr hx (le_of_not_ge hlong) (by linarith) hmaj hw).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by positivity)) hx'.le) (by positivity)

def band (K : ℝ) (u : ℕ) := Ioc ⌊K⌋₊ ⌊(2:ℝ)^u*K⌋₊

def extended (a : ℤ) (q : ℕ) (K L M : ℝ) (u v w : ℕ) (η lam β : ℕ → ℂ) :=
  ∑ n ∈ band K u, ∑ l ∈ band L v, ∑ m ∈ band M w,
    η n * lam l * β m * apWeightC a q (n*l*m)

lemma split_dyad {K : ℝ} (hK : 1 ≤ K) (u : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ band K u, f n = ∑ i ∈ range u, ∑ n ∈ dyadicIoc ((2:ℝ)^i*K), f n := by
  induction u with
  | zero => simp [band]
  | succ u ih =>
    rw [sum_range_succ,← ih]
    have h : K ≤ 2^u*K := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    have he : 2^(u+1)*K = 2*(2^u*K) := by ring
    unfold band dyadicIoc
    rw [he,sum_Ioc_consecutive f (Nat.floor_mono h)
      (Nat.floor_mono (by linarith : 2^u*K ≤ 2*(2^u*K)))]

def cuboid (u v w : ℕ) := range u ×ˢ (range v ×ˢ range w)

lemma split_extended {K L M : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (a : ℤ) (q : ℕ) (u v w : ℕ) (η lam β : ℕ → ℂ) :
    extended a q K L M u v w η lam β =
      ∑ z ∈ cuboid u v w, trilinearDisc a q (2^z.1*K) (2^z.2.1*L) (2^z.2.2*M) η lam β := by
  simp only [extended,split_dyad hK,split_dyad hL,split_dyad hM,cuboid,sum_product,trilinearDisc]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [sum_comm (s:=dyadicIoc (2^j*L)) (t:=range w)]
  rw [sum_comm]

lemma stretch {u i : ℕ} (hu : u ≤ 2) (hi : i ∈ range u) {K : ℝ} (hK : 1 ≤ K) :
    K ≤ 2^i*K ∧ 2^i*K ≤ 2*K := by
  have h : i ≤ 1 := by rw [mem_range] at hi; omega
  have hw : (2:ℝ)^i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans_eq (pow_one _)
  exact ⟨le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)),
    mul_le_mul_of_nonneg_right hw (by linarith)⟩

theorem extended_box {a : ℤ} (ha : a ≠ 0) {B A c₁ c₂ δ x₀ : ℝ} {Csw : ℝ → ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hA : 0 < A) (hb : 1 ≤ B)
    (hc : 0 < c₁) (hcc : c₁ ≤ c₂) (hx₀ : 16 ≤ x₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x Q R K L M : ℝ) (u v w : ℕ) (η lam β : ℕ → ℂ),
      16 ≤ x → 1 ≤ Q → 1 ≤ R → Q*R ≤ x → 1 ≤ K → 1 ≤ L → 1 ≤ M →
      u ≤ 2 → v ≤ 2 → w ≤ 2 → c₁*x ≤ K*L*M → K*L*M ≤ c₂*x →
      DivisorBounded B η → DivisorBounded B lam → DivisorBounded B β →
      RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
      (x₀ ≤ x → ∀ i ∈ range u, ∀ j ∈ range v, ∀ k ∈ range w,
        Gate Csw η lam B x δ (Q*R) (2^i*K) (2^j*L) (2^k*M)) →
      ∑ q ∈ good a Q, ∑ r ∈ good a R, ‖extended a (q*r) K L M u v w η lam β‖ ≤
        D*x/(Real.log x)^A := by
  obtain ⟨D,hD,hmain⟩ := merged_box (Csw:=Csw) ha hδ hδ' hA hb hc
    (by linarith : c₁ ≤ 8*c₂) hx₀
  refine ⟨8*D,by positivity,?_⟩
  intro x Q R K L M u v w η lam β hx hq hr hqr hk hl hm hu hv hw h₁ h₂ hη hlam hβ hrη hrlam hg
  let V := cuboid u v w
  let T (z : ℕ × ℕ × ℕ) (q r : ℕ) :=
    trilinearDisc a (q*r) (2^z.1*K) (2^z.2.1*L) (2^z.2.2*M) η lam β
  have hterm (z : ℕ × ℕ × ℕ) (hz : z ∈ V) :
      ∑ q ∈ good a Q, ∑ r ∈ good a R, ‖T z q r‖ ≤ D*x/(Real.log x)^A := by
    obtain ⟨hi,hjk⟩ := mem_product.mp hz
    obtain ⟨hj,hh⟩ := mem_product.mp hjk
    obtain ⟨hk₁,hk₂⟩ := stretch hu hi hk
    obtain ⟨hl₁,hl₂⟩ := stretch hv hj hl
    obtain ⟨hm₁,hm₂⟩ := stretch hw hh hm
    have hpos : 0 ≤ 2^z.1*K := by positivity
    have hpos' : 0 ≤ 2^z.2.1*L := by positivity
    apply hmain x Q R _ _ _ η lam β hx hq hr hqr (hk.trans hk₁) (hl.trans hl₁)
      (hm.trans hm₁) _ _ hη hlam hβ hrη hrlam (fun hx' => hg hx' _ hi _ hj _ hh)
    · exact h₁.trans (mul_le_mul (mul_le_mul hk₁ hl₁ (by positivity) hpos) hm₁ (by positivity)
        (mul_nonneg hpos hpos'))
    apply (mul_le_mul (mul_le_mul hk₂ hl₂ hpos' (by positivity)) hm₂ (by positivity)
      (by positivity)).trans
    linarith
  have hfd : (V.card:ℝ) ≤ 8 := by
    have hh : V.card ≤ 8 := by
      simp only [V,cuboid,card_product,card_range]
      exact Nat.mul_le_mul hu (Nat.mul_le_mul hv hw)
    exact_mod_cast hh
  apply le_trans (b:=∑ q ∈ good a Q, ∑ r ∈ good a R, ∑ z ∈ V, ‖T z q r‖)
  · refine sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
    rw [split_extended hk hl hm]
    exact norm_sum_le V _
  simp_rw [sum_comm (s:=good a R) (t:=V)]
  rw [sum_comm]
  apply (sum_le_sum hterm).trans
  rw [sum_const,nsmul_eq_mul]
  have hx' : 0 < x := by linarith
  have ht := log_floor_bound hx
  have hl' : 0 < Real.log x := by linarith
  exact (mul_le_mul_of_nonneg_right hfd (by positivity : 0 ≤ D*x/(Real.log x)^A)).trans_eq (by ring)

def MaynardModuliRegion (x ε Q₁ Q₂ : ℝ) : Prop :=
  1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ Q₁*Q₂^2 < x^(1-100*ε) ∧
  Q₁^12*Q₂^7 < x^(4-100*ε) ∧ Q₁^20*Q₂^19 < x^(10-100*ε)

def internalEps (ε : ℝ) := min (ε/100) (1/10000)

lemma epsilon_range {ε : ℝ} (hε : 0 < ε) :
    0 < internalEps ε ∧ internalEps ε ≤ 1/10000 ∧ internalEps ε ≤ ε/100 :=
  ⟨lt_min (by positivity) (by norm_num),min_le_right _ _,min_le_left _ _⟩

lemma level_limit {ε x Q R : ℝ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hreg : MaynardModuliRegion x ε Q R) :
    Q*R ≤ x^((11:ℝ)/21-internalEps ε) ∧ Q*R ≤ x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  obtain ⟨hQ,hR,h₁,_,h₂⟩ := hreg
  obtain ⟨hp,_,hs⟩ := epsilon_range hε
  have hu : Q*R < x^((11:ℝ)/21-internalEps ε) := by
    apply lt_of_pow_lt_pow_left₀ 21 (by positivity)
    rw [← Real.rpow_mul_natCast hx₀.le,show (Q*R)^21=(Q*R^2)*(Q^20*R^19) by ring]
    apply (mul_lt_mul_of_pos_right h₁ (by positivity : 0 < Q^20*R^19)).trans
    apply (mul_lt_mul_of_pos_left h₂ (by positivity : 0 < x^(1-100*ε))).trans_le
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith)
  exact ⟨hu.le,hu.le.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith : (11:ℝ)/21-internalEps ε ≤ 1)).trans_eq (Real.rpow_one _))⟩

lemma full_window {ε x Q R : ℝ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hreg : MaynardModuliRegion x ε Q R) (hsize : 2 ≤ x^internalEps ε) :
    2*(Q*R) ≤ x^((11:ℝ)/21) := by
  have hx₀ : 0 < x := by linarith
  have hq := hreg.1
  have hr := hreg.2.1
  apply (mul_le_mul hsize (level_limit hε hx hreg).1 (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add hx₀]
  congr 1
  ring

lemma three_quarters {K L : ℝ} (hk : 0 < K) (hl : 0 < L)
    (h : (K*L)^((1:ℝ)/4) ≤ L) : K ≤ (K*L)^((3:ℝ)/4) := by
  apply le_of_mul_le_mul_right _ hl
  have hp := mul_pos hk hl
  calc
    K*L = (K*L)^((3:ℝ)/4)*(K*L)^((1:ℝ)/4) := by
      rw [← Real.rpow_add hp,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 900000 in
lemma first_gate {x δ Q K L M c K' L' B : ℝ} {η lam : ℕ → ℂ} {Csw : ℝ → ℝ}
    (hx : 16 ≤ x) (_hδ : 0 < δ) (hδ' : δ ≤ 1/10000)
    (hk : 1 ≤ K) (hl : 1 ≤ L) (_hm : 1 ≤ M) (hc : 0 < c)
    (hsize : 4 ≤ x^δ) (hlarge : 1/c ≤ x^((1:ℝ)/10)) (hlo : c*x ≤ K*L*M)
    (hq₁ : x^((1:ℝ)/2-δ/2) ≤ Q) (hq₂ : 2*Q ≤ x^((11:ℝ)/21))
    (hqkl : x^(2*δ)*Q ≤ K*L) (hkl : K*L ≤ x^((4:ℝ)/7-2*δ))
    (hk₁ : (4*(K*L))^((1:ℝ)/4) ≤ K) (hl₁ : (4*(K*L))^((1:ℝ)/4) ≤ L)
    (hk' : K ≤ K') (hk'' : K' ≤ 2*K) (hl' : L ≤ L') (hl'' : L' ≤ 2*L)
    (hs : SiegelWalfiszAt B Csw K' η) (ht : SiegelWalfiszAt B Csw L' lam) :
    Gate Csw η lam B x δ Q K' L' M := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hq := (Real.rpow_pos_of_pos hx₀ _).trans_le hq₁
  have hk₀ : 0 < K' := by linarith
  have hl₀ : 0 < L' := by linarith
  have h₁ := mul_le_mul hk' hl' (by positivity : 0 ≤ L) hk₀.le
  have h₂ : K'*L' ≤ 4*(K*L) :=
    (mul_le_mul hk'' hl'' hl₀.le (by positivity)).trans_eq (by ring)
  have hu : (K'*L')^((1:ℝ)/4) ≤ (4*(K*L))^((1:ℝ)/4) :=
    Real.rpow_le_rpow (by positivity) h₂ (by norm_num)
  have hv : x^δ ≤ (4*(K*L))^((1:ℝ)/4) := by
    have h₃ : x^(δ*4) ≤ K*L := by
      apply le_trans _ hqkl
      apply le_trans _ (mul_le_mul_of_nonneg_left hq₁ (by positivity))
      rw [← Real.rpow_add hx₀]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    have h₄ : x^(δ*4) ≤ 4*(K*L) := h₃.trans (by nlinarith)
    have h₅ := Real.rpow_le_rpow (by positivity) h₄ (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_mul hx₀.le,show δ*4*(1/4)=δ by ring] at h₅
    exact h₅
  have hh : x^δ ≤ M := by
    have he : x^δ*(K*L) ≤ c*x := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/c)
      rw [← mul_assoc,← mul_assoc (1/c) c x,div_mul_cancel₀ _ hc.ne',one_mul]
      apply (mul_le_mul (mul_le_mul hlarge le_rfl (by positivity) (by positivity)) hkl
        (by positivity) (by positivity)).trans
      rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
      exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith :
        (1:ℝ)/10+δ+(4/7-2*δ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact le_of_mul_le_mul_right (he.trans (hlo.trans_eq (mul_comm _ _))) (by positivity : 0 < K*L)
  have htop : K'*L' ≤ x^((4:ℝ)/7-δ) := by
    apply h₂.trans
    apply (mul_le_mul hsize hkl (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hx₀,show δ+(4/7-2*δ)=4/7-δ by ring]
  have hbot : 2*Q*x^δ ≤ K'*L' := by
    rw [mul_right_comm 2 Q (x^δ)]
    apply le_trans _ (hqkl.trans h₁)
    apply mul_le_mul_of_nonneg_right _ hq.le
    rw [two_mul δ,Real.rpow_add hx₀]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hq₁,hq₂,hv.trans (hk₁.trans hk'),hv.trans (hl₁.trans hl'),hh,?_⟩
  rcases le_total L' K' with h|h
  · exact Or.inl ⟨⟨h,Or.inl ⟨htop,three_quarters hk₀ hl₀ (hu.trans (hl₁.trans hl'))⟩,hbot⟩,hs⟩
  have hs' := hu.trans (hk₁.trans hk')
  rw [mul_comm K' L'] at hs' htop hbot
  exact Or.inr ⟨⟨h,Or.inl ⟨htop,three_quarters hl₀ hk₀ hs'⟩,hbot⟩,ht⟩

set_option maxHeartbeats 750000 in
lemma second_gate {x δ Q K L M K' M' B : ℝ} {η lam : ℕ → ℂ} {Csw : ℝ → ℝ}
    (hx : 16 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1/10000)
    (hsize : 2 ≤ x^(2*δ)) (hq₁ : x^((1:ℝ)/2-δ/2) ≤ Q) (hq₂ : 2*Q ≤ x^((11:ℝ)/21))
    (hl : x^((1:ℝ)/7) ≤ L) (hk : L ≤ K) (hm : x^(10*δ) ≤ M)
    (hlo : x^((4:ℝ)/7-3*δ) ≤ K*L) (hkhi : K ≤ x^((3:ℝ)/7+8*δ))
    (hkl : K*L ≤ x^((3:ℝ)/5+8*δ)) (hl4 : K*L^4 ≤ x^((26:ℝ)/21+18*δ))
    (hk' : K ≤ K') (hk'' : K' ≤ 2*K) (hm' : M ≤ M')
    (hs : SiegelWalfiszAt B Csw K' η) :
    Gate Csw η lam B x (10*δ) Q K' L M' := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl₀ := (Real.rpow_pos_of_pos hx₀ _).trans_le hl
  have hk₀ := hl₀.trans_le hk
  have hsmall := (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith :
    10*δ ≤ (1:ℝ)/7)).trans hl
  have hslot : 2*Q*x^(10*δ) ≤ K'*L := by
    apply (mul_le_mul_of_nonneg_right hq₂ (by positivity : 0 ≤ x^(10*δ))).trans
    rw [← Real.rpow_add hx₀]
    exact ((Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith :
      (11:ℝ)/21+10*δ ≤ 4/7-3*δ)).trans hlo).trans (mul_le_mul_of_nonneg_right hk' hl₀.le)
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)).trans hq₁,hq₂,
    hsmall.trans (hk.trans hk'),hsmall,hm.trans hm',
    Or.inl ⟨⟨hk.trans hk',Or.inr ⟨hl,?_,?_,?_⟩,hslot⟩,hs⟩⟩
  · apply hk''.trans
    apply (mul_le_mul hsize hkhi hk₀.le (by positivity)).trans_eq
    rw [← Real.rpow_add hx₀,show 2*δ+(3/7+8*δ)=3/7+10*δ by ring]
  · apply (mul_le_mul_of_nonneg_right hk'' hl₀.le).trans
    rw [mul_assoc]
    apply (mul_le_mul hsize hkl (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hx₀,show 2*δ+(3/5+8*δ)=3/5+10*δ by ring]
  · apply (mul_le_mul_of_nonneg_right hk'' (by positivity : 0 ≤ L^4)).trans
    rw [mul_assoc]
    apply (mul_le_mul hsize hl4 (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hx₀,show 2*δ+(26/21+18*δ)=26/21+2*(10*δ) by ring]

theorem q1q2_combined_box_le
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ R S M : ℝ) (k_R k_S : ℕ) (f_R f_S β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ k_R → k_R ≤ 2 → 1 ≤ k_S → k_S ≤ 2 →
        1 ≤ R → 1 ≤ S → 1 ≤ M →
        c₁ * x ≤ R * S * M → R * S * M ≤ c₂ * x →
        x ^ (2 * internalEps ε) * (Q₁ * Q₂) ≤ R * S →
        R * S ≤ x ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
        (4 * (R * S)) ^ ((1 : ℝ) / 4) ≤ R →
        (4 * (R * S)) ^ ((1 : ℝ) / 4) ≤ S →
        DivisorBounded B₀ f_R → DivisorBounded B₀ f_S → DivisorBounded B₀ β →
        RoughSupported (z0Param x) f_R → RoughSupported (z0Param x) f_S →
        (∀ i ∈ Finset.range k_R, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ i * R) f_R) →
        (∀ j ∈ Finset.range k_S, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ j * S) f_S) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊,
              ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊,
                ∑ m ∈ dyadicIoc M,
                  f_R r * f_S s * β m * apWeightC a (q₁ * q₂) (r * s * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hp,hu,_⟩ := epsilon_range hε
  have h₁ := (tendsto_rpow_atTop hp).eventually_ge_atTop 4
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (1/c₁)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h₁.and h₂)
  obtain ⟨C,hC,h⟩ := extended_box (Csw:=C_SW) ha hp (by linarith) hA hB0 hc1 hc12
    (le_max_left 16 X)
  refine ⟨C,hC,?_⟩
  intro x Q R K L M u v η lam β hx hr hq _ hu' _ hv hk hl hm hlo hhi hw ht hk₄ hl₄
    hη hlam hβ hrη hrlam hs ht'
  have hx₀ := (level_limit hε hx hr).2
  have hgate : max 16 X ≤ x → ∀ i ∈ range u, ∀ j ∈ range v, ∀ k ∈ range 1,
      Gate C_SW η lam B₀ x (internalEps ε) (Q*R) (2^i*K) (2^j*L) (2^k*M) := by
    intro hh i hi j hj k hk'
    have hz : k = 0 := by rw [mem_range] at hk'; omega
    rw [hz,pow_zero,one_mul]
    obtain ⟨h₃,h₄⟩ := hX x ((le_max_right _ _).trans hh)
    have htop := full_window hε hx hr (by linarith)
    exact first_gate hx hp hu hk hl hm hc1 h₃ h₄ hlo hq htop hw ht hk₄ hl₄
      (stretch hu' hi hk).1 (stretch hu' hi hk).2 (stretch hv hj hl).1 (stretch hv hj hl).2
      (hs i hi) (ht' j hj)
  simpa only [good,extended,band,pow_one,dyadicIoc] using
    h x Q R K L M u v 1 η lam β hx hr.1 hr.2.1 hx₀ hk hl hm hu' hv (by decide)
      hlo hhi hη hlam hβ hrη hrlam hgate

theorem q1q2_combined_branch2_box_le
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ K L M : ℝ) (k_K k_M : ℕ) (η lam β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ k_K → k_K ≤ 2 → 1 ≤ k_M → k_M ≤ 2 →
        1 ≤ K → 1 ≤ L → 1 ≤ M →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ((1 : ℝ) / 7) ≤ L →
        L ≤ K →
        x ^ (10 * internalEps ε) ≤ M →
        x ^ ((4 : ℝ) / 7 - 3 * internalEps ε) ≤ K * L →
        K ≤ x ^ ((3 : ℝ) / 7 + 8 * internalEps ε) →
        K * L ≤ x ^ ((3 : ℝ) / 5 + 8 * internalEps ε) →
        K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 18 * internalEps ε) →
        DivisorBounded B₀ η → DivisorBounded B₀ lam → DivisorBounded B₀ β →
        RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
        (∀ i ∈ Finset.range k_K, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ i * K) η) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ Finset.Ioc ⌊K⌋₊ ⌊(2 : ℝ) ^ k_K * K⌋₊,
              ∑ ℓ ∈ dyadicIoc L,
                ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊(2 : ℝ) ^ k_M * M⌋₊,
                  η k * lam ℓ * β m * apWeightC a (q₁ * q₂) (k * ℓ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hp,hu,_⟩ := epsilon_range hε
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hp).eventually_ge_atTop 2)
  obtain ⟨C,hC,h⟩ := extended_box (Csw:=C_SW) ha (by positivity : 0 < 10*internalEps ε)
    (by linarith) hA hB0 hc1 hc12 (le_max_left 16 X)
  refine ⟨C,hC,?_⟩
  intro x Q R K L M u w η lam β hx hr hq _ hu' _ hw hk hl hm hlo hhi hl₁ hkl hm₁ hs
    ht hv h₄ hη hlam hβ hrη hrlam hsw
  have hx₀ := (level_limit hε hx hr).2
  have hgate : max 16 X ≤ x → ∀ i ∈ range u, ∀ j ∈ range 1, ∀ k ∈ range w,
      Gate C_SW η lam B₀ x (10*internalEps ε) (Q*R) (2^i*K) (2^j*L) (2^k*M) := by
    intro hh i hi j hj k hk'
    have hz : j = 0 := by rw [mem_range] at hj; omega
    rw [hz,pow_zero,one_mul]
    have hz' := hX x ((le_max_right _ _).trans hh)
    have htop := full_window hε hx hr hz'
    have hx' : 1 ≤ x := by linarith
    have hlarge := hz'.trans (Real.rpow_le_rpow_of_exponent_le hx' (by linarith :
      internalEps ε ≤ 2*internalEps ε))
    exact second_gate hx hp hu hlarge hq htop hl₁ hkl hm₁ hs ht hv h₄
      (stretch hu' hi hk).1 (stretch hu' hi hk).2 (stretch hw hk' hm).1 (hsw i hi)
  simpa only [good,extended,band,pow_one,dyadicIoc] using
    h x Q R K L M u 1 w η lam β hx hr.1 hr.2.1 hx₀ hk hl hm hu' (by decide) hw
      hlo hhi hη hlam hβ hrη hrlam hgate

end
end MaynardReduction.TripleBoxes
