import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleBoxes
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BVD

/- The repository sub-half Bombieri Vinogradov theorem is unconditional.
A common cutoff is enough: Abel summation after the modulus average uses
no maximal estimate. This is independent of the GRH implementation. -/
namespace MaynardReduction.PrimeWindows
open Finset Filter TripleBDH TripleBoxes TripleDispersion OAI.LargePrimeGaps
open scoped Classical Topology
noncomputable section

def psi (a : ℤ) (q N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n * apWeightR a q n

lemma residue_id (a : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ b < q, (∀ n : ℕ, ((q:ℤ) ∣ (n:ℤ)-a ↔ n % q = b)) ∧
      (q.Coprime a.natAbs → b.Coprime q) := by
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  let b := (a:ZMod q).val
  have he (n : ℕ) : (q:ℤ) ∣ (n:ℤ)-a ↔ n % q = b := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,← ZMod.val_natCast]
    exact eq_comm.trans (ZMod.val_injective q).eq_iff.symm
  refine ⟨b,ZMod.val_lt _,he,?_⟩
  intro hc
  have hd : (q:ℤ) ∣ (b:ℤ)-a := (he b).mpr (Nat.mod_eq_of_lt (ZMod.val_lt _))
  have h₁ := Nat.gcd_dvd_left b q
  have h₂ := Nat.gcd_dvd_right b q
  have h₃ : (b.gcd q:ℤ) ∣ a :=
    (dvd_sub_right (Int.natCast_dvd_natCast.mpr h₁)).mp ((Int.natCast_dvd_natCast.mpr h₂).trans hd)
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h₂ (Int.natCast_dvd.mp h₃)))

lemma endpoint {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : q.Coprime a.natAbs)
    (y : ℝ) : |psi a q ⌊y⌋₊| ≤ 2*(endpointError y q:ℝ) := by
  obtain ⟨b,hb,he,hb'⟩ := residue_id a hq
  let S := (range q).filter fun j => q.Coprime j
  let P (j : ℕ) := residuePrefix ArithmeticFunction.vonMangoldt ⌊y⌋₊ q j
  let v := y/q.totient
  let E : ℝ := endpointError y q
  have hp (j : ℕ) (hj : j ∈ S) : |P j - v| ≤ E := by
    obtain ⟨hu,hc⟩ := mem_filter.mp hj
    have h := le_sup (f:=fun t : ℕ => if t.Coprime q then
      NNReal.mk (|P t - v|) (abs_nonneg _) else 0) hu
    rw [ite_eq_left hc.symm] at h
    exact NNReal.coe_le_coe.mpr h
  have hc : S.card = q.totient := rfl
  have hφ := Nat.totient_pos.mpr hq
  have hφ' : (0:ℝ) < q.totient := by positivity
  have hm : |(∑ j ∈ S, P j)/(q.totient:ℝ) - v| ≤ E := by
    have h₀ := (abs_sum_le_sum_abs (fun j => P j - v) S).trans
      (sum_le_sum fun j hj => hp j hj)
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at h₀
    rw [show (∑ j ∈ S, P j)/(q.totient:ℝ)-v =
      ((∑ j ∈ S, P j)-(q.totient:ℝ)*v)/(q.totient:ℝ) by field_simp <;> ring,
      abs_div,abs_of_pos hφ',div_le_iff₀ hφ',mul_comm E]
    exact h₀
  have hs : ∑ j ∈ S, P j =
      ∑ n ∈ Ioc 0 ⌊y⌋₊, if n.Coprime q then ArithmeticFunction.vonMangoldt n else 0 := by
    have hP (j : ℕ) : P j = ∑ n ∈ Ioc 0 ⌊y⌋₊,
        if n % q = j then ArithmeticFunction.vonMangoldt n else 0 := by
      unfold P
      rw [residuePrefix,residueSlice,sum_filter]
    rw [sum_congr rfl (fun j _ => hP j)]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    have hg : q.Coprime (n % q) ↔ n.Coprime q := by
      exact Nat.coprime_comm.trans ((show (n % q).Coprime q ↔ q.Coprime n by
        simp only [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]).trans Nat.coprime_comm)
    have hm' : n % q ∈ S ↔ n.Coprime q := by
      unfold S
      rw [mem_filter,mem_range,hg,and_iff_right (Nat.mod_lt n hq)]
    simp only [sum_ite_eq,hm']
  have hf : psi a q ⌊y⌋₊ = P b - (∑ j ∈ S, P j)/(q.totient:ℝ) := by
    rw [psi,hs]
    unfold P
    rw [residuePrefix,residueSlice,sum_filter,sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [apWeightR,he]
    split_ifs <;> ring
  rw [hf,two_mul]
  exact (abs_sub_le _ v _).trans (add_le_add (hp b
    (mem_filter.mpr ⟨mem_range.mpr hb,(hb' ha).symm⟩)) (by rwa [abs_sub_comm]))

lemma residue_card (a : ℤ) {q N : ℕ} (hq : 1 ≤ q) :
    (∑ n ∈ Ioc 0 N, TripleBoxes.residue a q n) ≤ (N:ℝ)/q.totient + 1 := by
  obtain ⟨b,_,he,_⟩ := residue_id a hq
  let S := (Ioc 0 N).filter (fun n => n % q = b)
  have h : S.card ≤ (range (N/q+1)).card := by
    refine card_le_card_of_injOn (fun n => n/q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hn).1).2))
    intro n h₁ m h₂ hj
    change n/q = m/q at hj
    rw [← Nat.mod_add_div n q,(mem_filter.mp h₁).2,hj,← (mem_filter.mp h₂).2,
      Nat.mod_add_div]
  have hdiv : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/q := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N q
  rw [card_range] at h
  simp only [TripleBoxes.residue,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (hdiv.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_le.mpr (Nat.totient_le _)))) le_rfl

lemma total_ap_cost (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, |apWeightR a q n| ≤ 2*(N:ℝ)*(1/(q.totient:ℝ))+1 := by
  have h (n : ℕ) : |apWeightR a q n| ≤ TripleBoxes.residue a q n + 1/(q.totient:ℝ) := by
    simpa only [apWeightC,Complex.norm_real,Real.norm_eq_abs] using norm_ap a q n
  apply (sum_le_sum fun n _ => h n).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  apply (add_le_add (residue_card a (N:=N) hq) (le_refl ((N:ℝ)*(1/(q.totient:ℝ))))).trans_eq
  ring

lemma abs_ap {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (n : ℕ) : |apWeightR a q n| ≤ 1 := by
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq)
  have h₁ := one_div_le_one_div_of_le zero_lt_one hφ
  have h₀ : 0 ≤ 1/(q.totient:ℝ) := by positivity
  rw [apWeightR,abs_le]
  split_ifs <;> constructor <;> linarith

lemma psi_trivial {N q : ℕ} {x : ℝ} (hx : 16 ≤ x) (hn : (N:ℝ) ≤ x) (hq : 1 ≤ q) (a : ℤ) :
    |psi a q N| ≤ Real.log x * (2*(N:ℝ)*(1/(q.totient:ℝ))+1) := by
  have hl := log_floor_bound hx
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_ap_cost a hq N) (by linarith))
  rw [psi,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n hi
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr h₁) ((Nat.cast_le.mpr h₂).trans hn))) (abs_nonneg _)

lemma pay_log {x A d : ℝ} (hx : 16 ≤ x) (m : ℕ)
    (h : (Real.log x)^(A+m) ≤ x^(1-d)) :
    x^d * (Real.log x)^m ≤ x/(Real.log x)^A := by
  have ht := log_floor_bound hx
  have hl : 0 < Real.log x := by linarith
  have hx₀ : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity)]
  rw [Real.rpow_add hl,Real.rpow_natCast] at h
  rw [mul_assoc,mul_comm ((Real.log x)^m)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^d)).trans_eq
    (by rw [← Real.rpow_add hx₀,show d+(1-d)=1 by ring,Real.rpow_one])

lemma total_cost {x : ℝ} {Q : ℕ} (hx : 16 ≤ x) (hQ : (Q:ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, 1/(q.totient:ℝ) ≤ 4*(Real.log x)^2 := by
  have hh : ∑ q ∈ Icc 1 Q, 1/(q.totient:ℝ) ≤ (logarithm Q)^2 := by
    simpa only [pow_zero,mul_one,zero_add,pow_one] using totient_sum Q 0
  have ht := log_floor_bound hx
  have hlog : logarithm Q ≤ 2*Real.log x := by
    have hs := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 (Q:ℝ)))
      (max_le (by linarith : 1 ≤ x) hQ)
    unfold logarithm
    linarith
  exact hh.trans ((pow_le_pow_left₀ (zero_le_one.trans (log_one Q)) hlog 2).trans_eq (by ring))

lemma tiny_prefix {x d : ℝ} {N Q : ℕ} {S : Finset ℕ} (hx : 16 ≤ x) (hd : d ≤ 1)
    (hN : (N:ℝ) ≤ x^d) (hQ : (Q:ℝ) ≤ x^d) (hs : S ⊆ Icc 1 Q) (a : ℕ → ℤ) :
    ∑ q ∈ S, |psi (a q) q N| ≤ 9*(x^d*(Real.log x)^3) := by
  have hx₀ : 0 < x := by linarith
  have ht := log_floor_bound hx
  have hl : 0 < Real.log x := by linarith
  have hp : x^d ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hd).trans_eq (Real.rpow_one _)
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun q => |psi (a q) q N|) hs
    (fun _ _ _ => abs_nonneg _)).trans
  apply (sum_le_sum fun q h => psi_trivial hx (hN.trans hp) (mem_Icc.mp h).1 (a q)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    Nat.card_Icc,Nat.add_sub_cancel]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 2))
    (total_cost hx (hQ.trans hp)) (sum_nonneg fun _ _ => by positivity) (by positivity)
  have h₂ : (Q:ℝ) ≤ x^d*(Real.log x)^2 := hQ.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hl.le).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
theorem uniform_psi_residues {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℕ → ℤ) (N : ℕ) (S : Finset ℕ),
      (N:ℝ) ≤ x → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime (a q).natAbs) →
      ∑ q ∈ S, |psi (a q) q N| ≤ C*x/(Real.log x)^A := by
  let d := σ+1/2
  have hd : 0 < d := by unfold d; linarith
  have hd₁ : d < 1 := by unfold d; linarith
  have hs' : σ/d < 1/2 := by rw [div_lt_iff₀ hd]; unfold d; linarith
  obtain ⟨M,hM,hBV⟩ := roughFifthBVSubHalf (σ/d) A hs' ha
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hBV
  refine ⟨9+2*M/d^A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),(tendsto_rpow_atTop hd).eventually_ge_atTop Y,
    eventually_log_rpow_le_rpow (A+3) (sub_pos.mpr hd₁)] with x hx hy hlog
  intro a N S hn hsub hcop
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ht := log_floor_bound hx
  have hl : 0 < Real.log x := by linarith
  by_cases hn' : (N:ℝ) ≤ x^d
  · have hq : (⌊x^σ⌋₊:ℝ) ≤ x^d := (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold d; linarith))
    apply (tiny_prefix hx hd₁.le hn' hq hsub a).trans
    rw [add_mul,add_div]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pay_log (d:=d) hx 3 (by simpa using hlog)) (by norm_num)
  have hN : x^d ≤ (N:ℝ) := (lt_of_not_ge hn').le
  have hNp : 0 < (N:ℝ) := (Real.rpow_pos_of_pos hx₀ _).trans_le hN
  have hlogN := Real.log_le_log (Real.rpow_pos_of_pos hx₀ _) hN
  rw [Real.log_rpow hx₀] at hlogN
  have hlogN' := (mul_pos hd hl).trans_le hlogN
  have hb : x^σ ≤ (N:ℝ)^(σ/d) := by
    have h := Real.rpow_le_rpow (by positivity) hN (div_pos hs hd).le
    rw [← Real.rpow_mul hx₀.le,mul_div_cancel₀ _ hd.ne'] at h
    exact h
  have he (q : ℕ) (h : q ∈ S) : |psi (a q) q N| ≤ 2*(endpointError (N:ℝ) q:ℝ) := by
    simpa only [Nat.floor_natCast] using endpoint (mem_Icc.mp (hsub h)).1 (hcop _ h) N
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  have hsub' := hsub.trans (Icc_subset_Icc_right (a:=1) (Nat.floor_mono hb))
  have h₁ := (sum_le_sum_of_subset_of_nonneg
    (f:=fun q => (endpointError (N:ℝ) q:ℝ)) hsub'
    (fun _ _ _ => NNReal.coe_nonneg _)).trans (hY _ (hy.trans hN))
  rw [Real.rpow_neg hlogN'.le,← div_eq_mul_inv] at h₁
  have h₂ := h₁.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn hM.le)
    (by positivity) (Real.rpow_le_rpow (by positivity) hlogN ha.le))
  apply (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [add_mul 9,add_div]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [Real.mul_rpow hd.le hl.le]
  exact le_of_eq (by field_simp)

theorem uniform_psi {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (N : ℕ) (S : Finset ℕ),
      (N:ℝ) ≤ x → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime a.natAbs) →
      ∑ q ∈ S, |psi a q N| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_psi_residues hs hu ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro a
  exact hx (fun _ => a)

def theta (a : ℤ) (q N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, if n.Prime then Real.log n * apWeightR a q n else 0

def primeDisc (a : ℤ) (q L U : ℕ) : ℝ :=
  ∑ p ∈ (Icc L U).filter Nat.Prime, apWeightR a q p

lemma prime_correction {x : ℝ} {N q : ℕ} (hx : 16 ≤ x)
    (hn : (N:ℝ) ≤ x) (hq : 1 ≤ q) (a : ℤ) :
    |theta a q N| ≤ |psi a q N| + 2*Real.sqrt x*Real.log x := by
  have he : psi a q N - theta a q N =
      ∑ n ∈ (Ioc 0 N).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n * apWeightR a q n := by
    rw [psi,theta,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
    simp [hp]
  have hs : (Ioc 0 N).filter (fun n => ¬n.Prime) ⊆
      (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime) :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.le_floor hn))
  rw [show |theta a q N| = |psi a q N - (psi a q N - theta a q N)| by rw [sub_sub_cancel]]
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  have hh := Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ x)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hh
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hh)
  refine sum_le_sum fun n _ => ?_
  rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (abs_ap hq a n)

lemma uniform_theta_residues {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℕ → ℤ) (N : ℕ) (S : Finset ℕ),
      (N:ℝ) ≤ x → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime (a q).natAbs) →
      ∑ q ∈ S, |theta (a q) q N| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_psi_residues hs hu ha
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (16:ℝ),
    eventually_log_rpow_le_rpow (A+1) (by linarith : 0 < 1-(σ+1/2))] with x h₀ hx he
  intro a N S hn hsub hcop
  apply (sum_le_sum fun q hq => prime_correction hx hn (mem_Icc.mp (hsub hq)).1 (a q)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_mul C,add_div]
  apply add_le_add (h₀ a N S hn hsub hcop)
  have hx₀ : 0 < x := by linarith
  have hlog := log_floor_bound hx
  have hl : 0 < Real.log x := by linarith
  have hcard : (S.card:ℝ) ≤ x^σ := by
    have hc := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have h₁ := pay_log (d:=σ+1/2) (A:=A) hx 1 (by simpa using he)
  rw [pow_one,Real.rpow_add hx₀,← Real.sqrt_eq_rpow] at h₁
  apply (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ 2*Real.sqrt x*Real.log x)).trans
  rw [mul_div_assoc]
  linarith only [h₁]

lemma uniform_theta {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (N : ℕ) (S : Finset ℕ),
      (N:ℝ) ≤ x → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime a.natAbs) →
      ∑ q ∈ S, |theta a q N| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_theta_residues hs hu ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro a
  exact hx (fun _ => a)

def inverseLog (n : ℕ) := 1/Real.log (max 2 (n:ℝ))

lemma inverseLog_pos (n : ℕ) : 0 < inverseLog n := one_div_pos.mpr
  (Real.log_pos ((by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _)))

lemma inverseLog_anti {n m : ℕ} (h : n ≤ m) : inverseLog m ≤ inverseLog n := by
  exact one_div_le_one_div_of_le (Real.log_pos
    ((by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _)))
    (Real.log_le_log (by positivity) (max_le_max le_rfl (Nat.cast_le.mpr h)))

lemma inverseLog_bound : inverseLog 0 ≤ 2 := by
  have hl := Real.log_two_gt_d9
  unfold inverseLog
  rw [Nat.cast_zero,max_eq_left (by norm_num),div_le_iff₀ (by linarith)]
  linarith

lemma abel_defect {B : ℝ} {S : Finset ℕ} (g : ℕ → ℕ → ℝ) {N : ℕ}
    (hp : ∀ n ≤ N, ∑ q ∈ S, |∑ t ∈ Ioc 0 n, g q t| ≤ B) :
    ∑ q ∈ S, |∑ t ∈ Ioc 0 N, (inverseLog t - inverseLog N)*g q t| ≤
      (inverseLog 0 - inverseLog N)*B := by
  induction N with
  | zero => simp
  | succ n ih =>
    let u := inverseLog n - inverseLog (n+1)
    have hu : 0 ≤ u := sub_nonneg.mpr (inverseLog_anti (by omega))
    have he (q : ℕ) :
        (∑ t ∈ Ioc 0 (n+1), (inverseLog t - inverseLog (n+1))*g q t) =
        (∑ t ∈ Ioc 0 n, (inverseLog t - inverseLog n)*g q t) + u * ∑ t ∈ Ioc 0 n, g q t := by
      rw [sum_Ioc_succ_top (by omega),sub_self,zero_mul,add_zero,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold u; ring
    simp_rw [he]
    apply (sum_le_sum fun q _ => abs_add_le _ _).trans
    simp only [sum_add_distrib,abs_mul,abs_of_nonneg hu,← mul_sum]
    exact (add_le_add (ih (fun k hk => hp k (by omega)))
      (mul_le_mul_of_nonneg_left (hp n (by omega)) hu)).trans_eq (by unfold u; ring)

lemma abel_bound {B : ℝ} (hb : 0 ≤ B) {a : ℕ → ℤ} {S : Finset ℕ} {N : ℕ}
    (hp : ∀ n ≤ N, ∑ q ∈ S, |theta (a q) q n| ≤ B) :
    ∑ q ∈ S, |∑ t ∈ (Ioc 0 N).filter Nat.Prime, apWeightR (a q) q t| ≤ 2*B := by
  let g (q t : ℕ) := if t.Prime then Real.log t * apWeightR (a q) q t else 0
  have he (q : ℕ) :
      (∑ t ∈ (Ioc 0 N).filter Nat.Prime, apWeightR (a q) q t) =
      (∑ t ∈ Ioc 0 N, (inverseLog t - inverseLog N)*g q t) +
      inverseLog N * theta (a q) q N := by
    rw [theta,mul_sum,← sum_add_distrib,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : t.Prime
    · have h₂ : (2:ℝ) ≤ t := by exact_mod_cast h.two_le
      have hlog := Real.log_pos (show 1 < (t:ℝ) by linarith)
      simp only [g,h,ite_true,inverseLog,max_eq_right h₂]
      field_simp
      ring
    simp [g,h]
  simp_rw [he]
  apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
  simp only [sum_add_distrib,abs_mul,abs_of_pos (inverseLog_pos N),← mul_sum]
  apply (add_le_add (abel_defect (S:=S) (N:=N) g hp)
    (mul_le_mul_of_nonneg_left (hp N le_rfl) (inverseLog_pos N).le)).trans
  rw [← add_mul,sub_add_cancel]
  exact mul_le_mul_of_nonneg_right inverseLog_bound hb

theorem uniform_prime_intervals_residues {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℕ → ℤ) (L U : ℕ) (S : Finset ℕ),
      1 ≤ L → U ≤ ⌊x⌋₊ → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime (a q).natAbs) →
      ∑ q ∈ S, |primeDisc (a q) q L U| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_theta_residues hs hu ha
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (16:ℝ)] with x h₀ hx
  intro a L U S hL hU hsub hcop
  have hx₀ : 0 < x := by linarith
  have hl := log_floor_bound hx
  have ht : 0 < Real.log x := by linarith
  by_cases hLU : L ≤ U
  · let B := C*x/(Real.log x)^A
    let P (q n : ℕ) := ∑ t ∈ (Ioc 0 n).filter Nat.Prime, apWeightR (a q) q t
    have hh (n : ℕ) (hn : n ≤ U) : ∑ q ∈ S, |P q n| ≤ 2*B := by
      apply abel_bound (a:=a) (by unfold B; positivity)
      intro k hk
      exact h₀ a _ _ ((Nat.cast_le.mpr ((hk.trans hn).trans hU)).trans (Nat.floor_le hx₀.le)) hsub hcop
    have he (q : ℕ) : primeDisc (a q) q L U = P q U - P q (L-1) := by
      have h₁ : Icc L U = Ioc (L-1) U := by ext n; simp only [mem_Icc,mem_Ioc]; omega
      rw [primeDisc,h₁]
      unfold P
      simp_rw [sum_filter]
      rw [eq_sub_iff_add_eq,add_comm,sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : L-1 ≤ U)]
    simp_rw [he]
    apply (sum_le_sum fun _ _ => abs_sub _ _).trans
    rw [sum_add_distrib]
    exact (add_le_add (hh U le_rfl) (hh (L-1) (by omega))).trans_eq (by unfold B; ring)
  simp only [primeDisc,Icc_eq_empty_of_lt (lt_of_not_ge hLU),filter_empty,sum_empty,abs_zero,sum_const_zero]
  positivity

theorem uniform_prime_intervals {σ A : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (L U : ℕ) (S : Finset ℕ),
      1 ≤ L → U ≤ ⌊x⌋₊ → S ⊆ Icc 1 ⌊x^σ⌋₊ → (∀ q ∈ S, q.Coprime a.natAbs) →
      ∑ q ∈ S, |primeDisc a q L U| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_prime_intervals_residues hs hu ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro a
  exact hx (fun _ => a)

lemma prime_pair_cost {x Q R : ℝ} (a : ℤ) (hx : 16 ≤ x)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hqr : Q*R ≤ x) {L U : ℕ} (hl : 1 ≤ L) (hu : U ≤ ⌊x⌋₊) :
    ∑ n ∈ classes a Q R, tau n^2 * |primeDisc a n L U| ≤
      major a 0 1*x*(Real.log x)^((2*debit 0:ℕ):ℝ) := by
  let Z := ⌊width a 1*x⌋₊
  let I := (Icc L U).filter Nat.Prime
  have hw := width_ge zero_lt_one a
  have hz : 1 ≤ Z := Nat.le_floor (by push_cast; nlinarith)
  have hs : classes a Q R ⊆ Icc 1 Z := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := class_mem hQ hR hn
    exact mem_Icc.mpr ⟨h₁,Nat.le_floor (by nlinarith)⟩
  have hi : ∀ n ∈ I, 1 ≤ n ∧ n+a.natAbs ≤ Z := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have h₃ : (n:ℝ) ≤ x := (Nat.cast_le.mpr (h₂.trans hu)).trans (Nat.floor_le (by linarith))
    refine ⟨hl.trans h₁,Nat.le_floor ?_⟩
    unfold width
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) a.natAbs]
  rw [Real.rpow_natCast]
  apply le_trans _ ((weighted_ap_cost a 0 hz hi hs).trans (log_major hx zero_lt_one _))
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [apWeightC,Complex.norm_real,Real.norm_eq_abs,pow_zero,one_mul]
  exact abs_sum_le_sum_abs _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem thm11_prime_interval_small_Q (a : ℤ) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x Q₁ Q₂ : ℝ, 16 ≤ x →
      1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - ε / 2) →
        ∀ L U : ℕ, 1 ≤ L → U ≤ ⌊x⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs),
              |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
            C*x/(Real.log x)^A := by
  let σ := max (1/4:ℝ) (1/2-ε/4)
  have hs : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_max_left _ _)
  have hu : σ < 1/2 := max_lt (by norm_num) (by linarith)
  let E := ((2*debit 0:ℕ):ℝ)
  have he : 0 ≤ E := by unfold E; positivity
  obtain ⟨D,hD,h⟩ := uniform_prime_intervals hs hu (by linarith : 0 < 2*A+E)
  have hy := (tendsto_rpow_atTop (by linarith : 0 < ε/4)).eventually_ge_atTop 4
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp ((h.and hy).and (eventually_ge_atTop (16:ℝ)))
  let H := major a 0 1
  have hH := major_pos zero_lt_one a 0
  have h₀ := (hx₀ x₀ le_rfl).2
  have hl₀ := log_floor_bound h₀
  have ht₀ : 0 < Real.log x₀ := by linarith
  have hp : 0 < H := hH
  refine ⟨2*D+H+2*H*(Real.log x₀)^(A+E),by positivity,?_⟩
  intro x Q R hx hq hr hqr L U hL hU
  have hx₁ : 1 ≤ x := by linarith
  have hx' : 0 < x := by linarith
  have hl := log_floor_bound hx
  have ht : 0 < Real.log x := by linarith
  have hqr' : Q*R ≤ x := hqr.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith : (1:ℝ)/2-ε/2 ≤ 1)).trans_eq (Real.rpow_one _))
  let F (n : ℕ) := |primeDisc a n L U|
  have hf (n : ℕ) : 0 ≤ F n := abs_nonneg _
  have hw : ∑ n ∈ classes a Q R, tau n^2*F n ≤ H*x*(Real.log x)^E :=
    prime_pair_cost a hx hq hr hqr' hL hU
  by_cases hx₂ : x₀ ≤ x
  · obtain ⟨hb,hsize⟩ := (hx₀ x hx₂).1
    have hsub : classes a Q R ⊆ Icc 1 ⌊x^σ⌋₊ := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := class_mem hq hr hn
      refine mem_Icc.mpr ⟨h₁,Nat.le_floor ?_⟩
      rw [mul_assoc] at h₂
      apply h₂.trans
      have hq₀ := one_le_mul_of_one_le_of_one_le hq hr
      apply (mul_le_mul hsize hqr (by linarith) (by positivity)).trans
      rw [← Real.rpow_add hx']
      exact Real.rpow_le_rpow_of_exponent_le hx₁ ((by linarith :
        ε/4+(1/2-ε/2) ≤ 1/2-ε/4).trans (le_max_right _ _))
    have hcop : ∀ q ∈ classes a Q R, q.Coprime a.natAbs := by
      intro n hn
      rcases mem_union.mp hn with h₁|h₂
      · exact (mem_filter.mp h₁).2
      exact (mem_filter.mp h₂).2
    have h₁ : ∑ n ∈ classes a Q R, F n ≤ 2*D*x/(Real.log x)^(2*A+E) :=
      (hb a L U _ hL hU hsub hcop).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx'.le) (by positivity))
    apply (pair_tall (A:=A) F hf hq hr ht hw h₁).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hx'.le) (by positivity)
  apply (pair_short (A:=A) F hf hq hr hx (le_of_not_ge hx₂) (by linarith) hp hw).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hx'.le) (by positivity)

lemma inverse_large_q {x : ℝ} {q : ℕ} {D : ℝ} (hD : 0 < D)
    (hdiv : (q.divisors.card:ℝ) ≤ D*(q:ℝ)^((1:ℝ)/2)) (hx : 16 ≤ x)
    (hq : x^((1:ℝ)/4) ≤ (q:ℝ)) : 1/(q.totient:ℝ) ≤ D/x^((1:ℝ)/8) := by
  have hx' : 0 < x := by linarith
  have hq' := (Real.rpow_pos_of_pos hx' _).trans_le hq
  apply (inverse_modulus (Nat.cast_pos.mp hq')).trans
  apply (div_le_div_of_nonneg_right hdiv hq'.le).trans
  have h₁ := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Real.rpow_mul hx'.le,show (1:ℝ)/4*(1/2)=1/8 by norm_num] at h₁
  rw [div_le_div_iff₀ hq' (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (q:ℝ)^((1:ℝ)/2))).trans_eq
  rw [← Real.rpow_add hq',show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]

def primeFactor (logarithmic : Bool) (n : ℕ) : ℝ :=
  if logarithmic then Real.log n else 1

def primeColumn (flag : Bool) (a : ℤ) (q L U : ℕ) :=
  ∑ p ∈ (Icc L U).filter Nat.Prime, primeFactor flag p * apWeightR a q p

lemma primeFactor_le {x : ℝ} (hx : 16 ≤ x) {n : ℕ} (hn : n.Prime)
    (hn' : (n:ℝ) ≤ x) (flag : Bool) : |primeFactor flag n| ≤ Real.log x := by
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.pos)
  unfold primeFactor
  split
  · rw [abs_of_nonneg (Real.log_nonneg hn₀)]
    exact Real.log_le_log (by linarith) hn'
  rw [abs_one]
  exact log_floor_bound hx

lemma trivial_prime {x : ℝ} (hx : 16 ≤ x) {q L U : ℕ} (hq : 1 ≤ q)
    (hl : 1 ≤ L) (hu : U ≤ ⌊x⌋₊) (a : ℤ) (flag : Bool) :
    |primeColumn flag a q L U| ≤ Real.log x * (2*x*(1/(q.totient:ℝ))+1) := by
  let S := (Icc L U).filter Nat.Prime
  have hh : S ⊆ Ioc 0 U := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨hl.trans h₁,h₂⟩
  have hux : (U:ℝ) ≤ x := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith))
  have ht := log_floor_bound hx
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ n ∈ S, Real.log x*|apWeightR a q n|)
  · refine sum_le_sum fun n hn => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (primeFactor_le hx (mem_filter.mp hn).2
      ((Nat.cast_le.mpr (mem_Ioc.mp (hh hn)).2).trans hux) flag) (abs_nonneg _)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => abs_nonneg _)).trans
  apply (total_ap_cost a hq U).trans
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hux (by norm_num)) (by positivity)) le_rfl

set_option maxHeartbeats 900000 in
theorem unrestricted_primes (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (flag : Bool) (a : ℤ) (q L U : ℕ),
      1 ≤ q → q.Coprime a.natAbs → 1 ≤ L → U ≤ ⌊x⌋₊ →
      |primeColumn flag a q L U| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := uniform_prime_intervals (by norm_num : (0:ℝ) < 1/4) (by norm_num) ha
  obtain ⟨B,hB,h'⟩ := uniform_theta (by norm_num : (0:ℝ) < 1/4) (by norm_num) ha
  obtain ⟨D,hD,hd⟩ := FactorRow.divisor_bound ((1:ℝ)/2) (by norm_num)
  refine ⟨C+2*B+(2*D+1),by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop (16:ℝ),
    eventually_log_rpow_le_rpow (A+1) (by norm_num : (0:ℝ) < 1-7/8)] with x h₀ h₁ hx hlog
  intro flag a q L U hq hcop hl hu
  have hx' : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ht := log_floor_bound hx
  have ht' : 0 < Real.log x := by linarith
  by_cases hqs : (q:ℝ) ≤ x^((1:ℝ)/4)
  · have hs : ({q}:Finset ℕ) ⊆ Icc 1 ⌊x^((1:ℝ)/4)⌋₊ :=
      singleton_subset_iff.mpr (mem_Icc.mpr ⟨hq,Nat.le_floor hqs⟩)
    have hc : ∀ r ∈ ({q}:Finset ℕ), r.Coprime a.natAbs := by simpa using hcop
    cases flag with
    | false =>
      have hmain := h₀ a L U _ hl hu hs hc
      rw [sum_singleton] at hmain
      apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : C ≤ C+2*B+(2*D+1)) hx'.le) (by positivity))
      simpa [primeColumn,primeFactor,primeDisc] using hmain
    | true =>
      by_cases hlu : L ≤ U
      · have h₃ (n : ℕ) (hn : n ≤ U) : |theta a q n| ≤ B*x/(Real.log x)^A := by
          have h₄ := h₁ a n _ ((Nat.cast_le.mpr (hn.trans hu)).trans (Nat.floor_le hx'.le)) hs hc
          simpa only [sum_singleton] using h₄
        have he : primeColumn true a q L U = theta a q U - theta a q (L-1) := by
          rw [primeColumn,show Icc L U = Ioc (L-1) U by ext n; simp only [mem_Icc,mem_Ioc]; omega]
          simp only [sum_filter,primeFactor,ite_true,theta]
          rw [eq_sub_iff_add_eq,add_comm,sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : L-1 ≤ U)]
        rw [he]
        apply (abs_sub _ _).trans
        apply (add_le_add (h₃ U le_rfl) (h₃ (L-1) (by omega))).trans
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      simp only [primeColumn,Icc_eq_empty_of_lt (lt_of_not_ge hlu),filter_empty,sum_empty,abs_zero]
      positivity
  have hinv := inverse_large_q hD (hd q hq) hx (le_of_not_ge hqs)
  have hh : 2*x*(1/(q.totient:ℝ))+1 ≤ (2*D+1)*x^((7:ℝ)/8) := by
    have h₂ := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2*x)
    have h₃ : 2*x*(D/x^((1:ℝ)/8)) = 2*D*x^((7:ℝ)/8) := by
      rw [← mul_div_assoc,div_eq_iff (by positivity),mul_assoc (2*D),
        ← Real.rpow_add hx',show (7:ℝ)/8+1/8=1 by norm_num,Real.rpow_one]
      ring
    rw [h₃] at h₂
    rw [add_mul,one_mul]
    exact add_le_add h₂ (Real.one_le_rpow hx₁ (by norm_num))
  have hpay := pay_log (d:=(7:ℝ)/8) (A:=A) hx 1 (by simpa using hlog)
  rw [pow_one] at hpay
  apply (trivial_prime hx hq hl hu a flag).trans
  apply (mul_le_mul_of_nonneg_left hh ht'.le).trans
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : 2*D+1 ≤ C+2*B+(2*D+1)) hx'.le) (by positivity))
  rw [mul_div_assoc,← mul_assoc, mul_comm (Real.log x) (2*D+1),mul_assoc,
    mul_comm (Real.log x) (x^((7:ℝ)/8))]
  exact mul_le_mul_of_nonneg_left hpay (by positivity)

def sifted (flag : Bool) (a : ℤ) (q d L U : ℕ) :=
  ∑ n ∈ (Icc L U).filter (fun n => n.Prime ∧ ¬n ∣ d),
    (primeFactor flag n:ℂ) * apWeightC a q n

theorem sifted_intervals (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (flag : Bool) (a : ℤ) (q d L U : ℕ),
      1 ≤ q → 1 ≤ d → q.Coprime a.natAbs → 1 ≤ L → U ≤ ⌊x⌋₊ →
      ‖sifted flag a q d L U‖ ≤ C*x*(d.divisors.card:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := unrestricted_primes A ha
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (16:ℝ),
    eventually_log_rpow_le_rpow (A+1) zero_lt_one] with x h₁ hx h₂
  intro flag a q d L U hq hd hcop hl hu
  have hx' : 0 < x := by linarith
  have ht := log_floor_bound hx
  have ht₀ : 0 < Real.log x := by linarith
  let S := (Icc L U).filter Nat.Prime
  let F (p : ℕ) := (primeFactor flag p:ℂ) * apWeightC a q p
  have he : sifted flag a q d L U = (primeColumn flag a q L U:ℂ) -
      ∑ p ∈ S.filter (fun p => p ∣ d), F p := by
    have hh : (primeColumn flag a q L U:ℂ) = ∑ p ∈ S, F p := by
      simp only [primeColumn,S,F,apWeightC,Complex.ofReal_sum,Complex.ofReal_mul]
    have hs : sifted flag a q d L U = ∑ p ∈ S.filter (fun p => ¬p ∣ d), F p := by
      unfold S sifted
      rw [filter_filter]
    rw [hh,hs,eq_sub_iff_add_eq,add_comm,sum_filter_add_sum_filter_not]
  have hcost : Real.log x ≤ x/(Real.log x)^A := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    rwa [Real.rpow_add ht₀,Real.rpow_one,Real.rpow_one] at h₂
  have hb : ‖∑ p ∈ S.filter (fun p => p ∣ d), F p‖ ≤
      (d.divisors.card:ℝ)*(x/(Real.log x)^A) := by
    have hs : S.filter (fun p => p ∣ d) ⊆ d.divisors :=
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,Nat.one_le_iff_ne_zero.mp hd⟩
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _p ∈ S.filter (fun p => p ∣ d), Real.log x)
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨hj,ht'⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hu' := (Nat.cast_le.mpr ((mem_Icc.mp hj).2.trans hu)).trans (Nat.floor_le hx'.le)
      unfold F
      rw [norm_mul,apWeightC,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_ap hq a p)).trans
        (primeFactor_le hx ht' hu' flag)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) hcost ht₀.le (by positivity)
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hτ : 1 ≤ (d.divisors.card:ℝ) := by exact_mod_cast divisors_card_pos_of_pos hd
  have hbase := (h₁ flag a q L U hq hcop hl hu).trans
    (le_mul_of_one_le_right (by positivity) hτ)
  exact (add_le_add hbase hb).trans_eq (by ring)

end
end MaynardReduction.PrimeWindows
