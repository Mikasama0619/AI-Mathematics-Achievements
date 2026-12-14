import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Endpoint
import Mathlib.NumberTheory.Chebyshev

namespace MaynardReduction
open Finset ArithmeticFunction Real Filter
noncomputable section

def rest (x : ℝ) := (Icc 1 ⌊x⌋₊).filter fun n : ℕ => ¬ n.Prime

theorem rest_sum {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ rest x, vonMangoldt n ≤ 2 * √x * log x := by
  have h := Chebyshev.psi_sub_theta_le hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext n; simp only [mem_Ioc,mem_Icc]; omega] at h
  exact h

theorem phi_bound {q : ℕ} (hq : 0 < q) :
    (q : ℝ) ≤ (q.divisors.card : ℝ) * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq)
          (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by simp
  exact_mod_cast h

def hits (a : ℤ) (n : ℕ) (S : Finset ℕ) :=
  S.filter fun q : ℕ => (q : ℤ) ∣ (n : ℤ) - a

theorem hits_le (a : ℤ) (n : ℕ) (S : Finset ℕ) (hn : (n : ℤ) ≠ a) :
    (hits a n S).card ≤ (Int.natAbs ((n : ℤ)-a)).divisors.card := by
  apply card_le_card
  intro q hq
  have h := (mem_filter.mp hq).2
  exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr h,
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hn)⟩

def restAP (x : ℝ) (a : ℤ) (q : ℕ) :=
  ∑ n ∈ (rest x).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - a), vonMangoldt n

theorem restAP_swap (x : ℝ) (a : ℤ) (S : Finset ℕ) :
    ∑ q ∈ S, restAP x a q =
      ∑ n ∈ rest x, (hits a n S).card * vonMangoldt n := by
  simp only [restAP, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem restAP_total {x D : ℝ} (hx : 1 ≤ x) (a : ℤ) (S : Finset ℕ)
    (hd : 0 ≤ D)
    (ht : ∀ n ∈ rest x, (n : ℤ) ≠ a →
      ((Int.natAbs ((n : ℤ)-a)).divisors.card : ℝ) ≤ D) :
    ∑ q ∈ S, restAP x a q ≤
      D * (2 * √x * log x) + (S.card : ℝ) * vonMangoldt a.natAbs := by
  rw [restAP_swap]
  have h0 : 0 ≤ (S.card : ℝ)*vonMangoldt a.natAbs :=
    mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
  calc
    _ ≤ ∑ n ∈ rest x, (D * vonMangoldt n +
        if a.natAbs = n then (S.card : ℝ)*vonMangoldt a.natAbs else 0) := by
      refine sum_le_sum fun n hn => ?_
      by_cases he : (n : ℤ) = a
      · have hna : a.natAbs = n := by rw [← he]; simp
        rw [ite_eq_left hna,hna]
        exact le_add_of_nonneg_of_le (mul_nonneg hd vonMangoldt_nonneg)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) vonMangoldt_nonneg)
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hits_le a n S he)).trans
            (ht n hn he)) vonMangoldt_nonneg) (by split <;> first | exact h0 | exact le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_ite_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (rest_sum hx) hd)
        (by split <;> first | exact le_rfl | exact h0)

theorem reciprocal_total {D : ℝ} {S : Finset ℕ} {N : ℕ} (hn : 1 ≤ N)
    (hs : S ⊆ Icc 1 N) (hd : 0 ≤ D)
    (ht : ∀ q ∈ S, (q.divisors.card : ℝ) ≤ D) :
    ∑ q ∈ S, (1:ℝ)/q.totient ≤ D * (1 + Real.log N) := by
  refine le_trans (b := ∑ q ∈ S, D * (q : ℝ)⁻¹) (sum_le_sum ?_) ?_
  · intro q hq
    have hp : 0 < q := (mem_Icc.mp (hs hq)).1
    have ht0 : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    rw [← div_eq_mul_inv,div_le_div_iff₀ ht0 (by exact_mod_cast hp : (0:ℝ)<q),one_mul]
    exact (phi_bound hp).trans (mul_le_mul_of_nonneg_right (ht q hq) ht0.le)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        (harmonic_log N hn)) hd

def thetaError (a : ℤ) (x : ℝ) (q : ℕ) :=
  |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (q : ℤ) ∣ ((n : ℤ) - a)),
    Real.log n) - (1 / (q.totient : ℝ)) *
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ Nat.Coprime n q), Real.log n)|

theorem split_lambda (x : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Icc 1 ⌊x⌋₊).filter P, vonMangoldt n =
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ P n), Real.log n) +
    ∑ n ∈ (rest x).filter P, vonMangoldt n := by
  rw [rest,filter_filter]
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · simp [hp]

theorem psi_theta {x : ℝ} (hx : 1 ≤ x) (a : ℤ) (q : ℕ) :
    psiError a x q ≤ thetaError a x q + restAP x a q +
      (1 / (q.totient : ℝ)) * (2 * √x * Real.log x) := by
  have hl : 0 ≤ restAP x a q := sum_nonneg fun _ _ => vonMangoldt_nonneg
  let R := ∑ n ∈ (rest x).filter (fun n : ℕ => Nat.Coprime n q), vonMangoldt n
  have hr : 0 ≤ R := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hb : R ≤ 2 * √x * Real.log x :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)).trans
      (rest_sum hx)
  have h0 : 0 ≤ 1 / (q.totient : ℝ) := by positivity
  have haux (u v : ℝ) : |u + restAP x a q - 1/(q.totient : ℝ)*(v+R)| ≤
      |u - 1/(q.totient : ℝ)*v| + restAP x a q +
      (1 / (q.totient : ℝ)) * (2 * √x * Real.log x) := by
    rw [mul_add,show u + restAP x a q - (1/(q.totient : ℝ)*v + 1/(q.totient : ℝ)*R) =
      (u - 1/(q.totient : ℝ)*v + restAP x a q) - 1/(q.totient : ℝ)*R by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [abs_of_nonneg hl] using abs_add_le (u - 1/(q.totient : ℝ)*v) (restAP x a q)
    · rw [abs_of_nonneg (mul_nonneg h0 hr)]
      exact mul_le_mul_of_nonneg_left hb h0
  unfold psiError thetaError
  rw [split_lambda,split_lambda]
  exact haux _ _

theorem sum_psi_theta {x D : ℝ} (hx : 1 ≤ x) (a : ℤ)
    {S : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hs : S ⊆ Icc 1 N)
    (hd : 0 ≤ D)
    (ht : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x + a.natAbs → (n.divisors.card : ℝ) ≤ D)
    (hN : (N : ℝ) ≤ x) :
    ∑ q ∈ S, psiError a x q ≤ ∑ q ∈ S, thetaError a x q +
      D * (2 * √x * Real.log x) * (2 + Real.log x) + N * vonMangoldt a.natAbs := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hr := restAP_total hx a S hd (by
    intro n hmem hne
    apply ht
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
    · have hl := (mem_Icc.mp (mem_filter.mp hmem).1).2
      have hle : (n : ℝ) ≤ x := (Nat.cast_le.mpr hl).trans (Nat.floor_le hx0.le)
      have hz : ((n : ℤ)-a).natAbs ≤ n + a.natAbs := by omega
      exact (Nat.cast_le.mpr hz).trans (by push_cast; linarith))
  have hφ := reciprocal_total hn hs hd (by
    intro q hq
    obtain ⟨hp,hu⟩ := mem_Icc.mp (hs hq)
    exact ht q hp ((Nat.cast_le.mpr hu).trans (by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs])))
  have hln : Real.log N ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<N) hN
  have hb := hφ.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hln) hd)
  have hcard : S.card ≤ N := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  have hlast := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ N)
    (vonMangoldt_nonneg (n := a.natAbs))
  have hsum := sum_le_sum (s := S) fun q _ => psi_theta hx a q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at hsum
  have hv := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2 * √x * Real.log x)
  linarith only [hsum,hr,hlast,hv]

def DivisorInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε

theorem absorb_log (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ (3/4 : ℝ) * (Real.log x)^2 ≤ x / (Real.log x)^A := by
  have h := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ)<1/4)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x h1 hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hl _),
    abs_of_pos (rpow_pos_of_pos hx0 _),one_mul] at h1
  apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
  calc
    _ = x ^ (3/4 : ℝ) * (Real.log x)^(A+2) := by
      rw [rpow_add hl,rpow_two]
      ring
    _ ≤ x ^ (3/4 : ℝ) * x ^ (1/4 : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = x := by rw [← rpow_add hx0]; norm_num

theorem subpower_window (hd : DivisorInput) (a : ℤ) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ S ⊆ Icc 1 ⌊x ^ (3/4 : ℝ)⌋₊,
        ∑ q ∈ S, psiError a x q ≤ ∑ q ∈ S, thetaError a x q +
          K*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := hd (1/8) (by norm_num)
  have hv : 0 ≤ vonMangoldt a.natAbs := vonMangoldt_nonneg
  refine ⟨6*C + vonMangoldt a.natAbs, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (a.natAbs : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), absorb_log A] with x hx ha hl hb
  intro S hs
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hn : 1 ≤ ⌊x ^ (3/4 : ℝ)⌋₊ :=
    Nat.le_floor (by simpa using one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 3/4))
  have hN := Nat.floor_le (show 0 ≤ x ^ (3/4 : ℝ) by positivity)
  have ht (n : ℕ) (hp : 0 < n) (hu : (n : ℝ) ≤ x + a.natAbs) :
      (n.divisors.card : ℝ) ≤ C * x ^ (1/4 : ℝ) := by
    refine (h n hp).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hnx : (n : ℝ) ≤ x ^ (2:ℕ) := by nlinarith
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx0.le]
    norm_num
  refine (sum_psi_theta hx1 a hn hs (by positivity) ht
    (hN.trans (rpow_le_self_of_one_le hx1 (by norm_num)))).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  have hroot : x ^ (1/4 : ℝ) * √x = x ^ (3/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hx0]
    norm_num
  have hlog : (2 * Real.log x) * (2+Real.log x) ≤ 6*(Real.log x)^2 := by nlinarith
  have hf := mul_le_mul_of_nonneg_right (hN.trans (le_mul_of_one_le_right
    (by positivity) (show 1 ≤ (Real.log x)^2 by nlinarith))) hv
  calc
    _ = C * x ^ (3/4 : ℝ) * (2 * Real.log x * (2+Real.log x)) +
        (⌊x ^ (3/4 : ℝ)⌋₊ : ℝ) * vonMangoldt a.natAbs := by
          rw [← hroot]
          ring
    _ ≤ C * x ^ (3/4 : ℝ) * (6*(Real.log x)^2) +
        x ^ (3/4 : ℝ) * (Real.log x)^2 * vonMangoldt a.natAbs :=
      add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity)) hf
    _ = (6*C + vonMangoldt a.natAbs) * (x ^ (3/4 : ℝ) * (Real.log x)^2) := by ring
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity)

end
end MaynardReduction
